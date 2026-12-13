import QifProof.Machine.Bits
import Qif.Compiler
import Qif.Circuit.Lower

/-!
# The flat lowering never fails on compiled lists

Every wire of a compiled circuit is a qubit, every gate is applied to exactly its arity, every
block swap and parallel block fits its wires, and every control has a control wire.  Hence
`lower` succeeds on `Circ.toCircuit` and on every `Compiled.circ` (`Compiled.lower_ok`).
-/

namespace Qif

theorem QGate.arity_ofGate (g : Gate) : (QGate.ofGate g).arity = g.arity := by cases g <;> rfl

theorem portBits_allTwo : {xs : Ports} → AllTwo xs → portBits xs = .ok xs.length
  | [], _ => rfl
  | d :: xs, h => by
    have hd : d = 2 := h d (by simp)
    subst hd
    simp only [portBits, portBits_allTwo h.tail, List.length_cons]
    rw [show wireBits 2 = .ok 1 from rfl]
    simp [Nat.add_comm]

theorem portBits_qs (k : Nat) : portBits (qs k) = .ok k := by
  rw [portBits_allTwo (allTwo_qs k)]; simp

theorem lowerAux_recast {xs ys : Ports} (h : xs = ys) (L : List Nat) :
    lowerAux (Circuit.recast h) L = .ok ([], L) := rfl

theorem lowerAux_comp_ok {xs ys zs : Ports} {c₁ : Circuit xs ys} {c₂ : Circuit ys zs}
    {L M O : List Nat} {G₁ G₂ : List FlatGate} (h₁ : lowerAux c₁ L = .ok (G₁, M))
    (h₂ : lowerAux c₂ M = .ok (G₂, O)) : lowerAux (c₁ ⨾ c₂) L = .ok (G₁ ++ G₂, O) := by
  simp [lowerAux, h₁, h₂]

/-- The lowering of a structured list succeeds on every layout of the right length. -/
theorem Circ.lowerAux_ok : {k : Nat} → (c : Circ k) → ∀ L : List Nat, L.length = k →
    ∃ G L', lowerAux c.toCircuit L = .ok (G, L') ∧ L'.length = k
  | _, .id _, L, hL => ⟨[], L, rfl, hL⟩
  | _, .gate g h, L, hL => by
    refine ⟨_, L, lowerAux_comp_ok (lowerAux_recast _ L)
      (lowerAux_comp_ok (G₁ := [⟨QGate.ofGate g, [], L⟩]) (M := L) ?_ (lowerAux_recast _ L)), hL⟩
    simp [lowerAux, QGate.arity_ofGate, hL, h]
  | _, .swap a b h, L, hL => by
    refine ⟨_, L.drop a ++ L.take a, lowerAux_comp_ok (lowerAux_recast _ L)
      (lowerAux_comp_ok (G₁ := []) ?_ (lowerAux_recast _ _)), by simp; omega⟩
    have ha : a ≤ L.length := by omega
    simp [lowerAux, portBits_qs, ha]
  | _, .seq c₁ c₂, L, hL => by
    obtain ⟨G₁, M, h₁, hM⟩ := Circ.lowerAux_ok c₁ L hL
    obtain ⟨G₂, O, h₂, hO⟩ := Circ.lowerAux_ok c₂ M hM
    exact ⟨_, O, lowerAux_comp_ok h₁ h₂, hO⟩
  | _, .par (a := a) (b := b) c₁ c₂ h, L, hL => by
    obtain ⟨G₁, A, h₁, hA⟩ := Circ.lowerAux_ok c₁ (L.take a) (by simp; omega)
    obtain ⟨G₂, B, h₂, hB⟩ := Circ.lowerAux_ok c₂ (L.drop a) (by simp; omega)
    refine ⟨_, A ++ B, lowerAux_comp_ok (lowerAux_recast _ L)
      (lowerAux_comp_ok (G₁ := G₁ ++ G₂) ?_ (lowerAux_recast _ _)), by simp; omega⟩
    have ha : a ≤ L.length := by omega
    simp [lowerAux, portBits_qs, ha, h₁, h₂]
  | _, .ctrl (j := j) c₀ c₁ h, L, hL => by
    obtain ⟨G₀, o₀, h₀, ho₀⟩ := Circ.lowerAux_ok c₀ L.dropLast (by simp; omega)
    obtain ⟨G₁, o₁, h₁, ho₁⟩ := Circ.lowerAux_ok c₁ L.dropLast (by simp; omega)
    have hne : L ≠ [] := by intro e; subst e; simp at hL; omega
    obtain ⟨q, hq⟩ : ∃ q, L.getLast? = some q := ⟨L.getLast hne, List.getLast?_eq_some_getLast hne⟩
    refine ⟨_, o₁ ++ [q], lowerAux_comp_ok (lowerAux_recast _ L)
      (lowerAux_comp_ok (G₁ := (G₀ ++ fixup o₀ o₁).map (FlatGate.addCtrl q false) ++
        G₁.map (FlatGate.addCtrl q true)) ?_ (lowerAux_recast _ _)), by simp; omega⟩
    simp only [lowerAux, hq, h₀, h₁]

/-- **The flat lowering of a compiled pure derivation succeeds.** -/
theorem Compiled.lower_ok {Γ : Ctx} {a : Ty} (c : Compiled Γ a) : ∃ f, lower c.circ = .ok f := by
  have hin : AllTwo (inputs Γ a ++ qs c.z) := by
    rw [c.inputs_eq]; exact allTwo_qs _
  have hout : AllTwo (outputs Γ a) := by
    rw [← c.outputs_eq]; exact allTwo_qs _
  obtain ⟨G, L', h, -⟩ := Circ.lowerAux_ok c.list (List.range (inputs Γ a ++ qs c.z).length)
    (by rw [List.length_range, c.inputs_eq]; simp)
  unfold lower Compiled.circ
  rw [portBits_allTwo hin, portBits_allTwo hout]
  simp only
  rw [lowerAux_comp_ok (lowerAux_recast _ _) (lowerAux_comp_ok h (lowerAux_recast _ _))]
  exact ⟨_, rfl⟩

end Qif
