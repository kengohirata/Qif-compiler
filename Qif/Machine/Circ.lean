import Qif.Circuit.Route

/-!
# The target of the normalising machine: forward instruction lists on `k` qubits

`Circ k` is a first-order, dagger-free instruction list on `k` qubit wires
(`docs/operational-semantics.tex` §4.1: identities, forward names, permutations, composition, tensor
and controlled lists).  All Nat indices carry explicit equality proofs instead of computed
indices, so the machine can build lists at whatever index expression its typing demands.

* `id k`: identity.
* `gate g h`: the named forward gate `g` on all `k = arity g` wires.  The machine never looks
  at a gate's meaning and never inverts it: gates are uninterpreted symbols.
* `swap a b h`: block swap `x ++ y ↦ y ++ x` with `|x| = a`, `|y| = b`.
* `seq c₁ c₂`: `c₁` then `c₂`.
* `par c₁ c₂ h`: `c₁` on the first `a` wires, `c₂` on the last `b`.
* `ctrl c₀ c₁ h`: coherent control on the **last** wire: `c₀` on the others when it is `|0⟩`,
  `c₁` when it is `|1⟩`.

`Circ.toCircuit` translates a list into the structured `Circuit (qs k) (qs k)` of the existing
back end (flat lowering, OpenQASM 3, visualisation, simulation).  Its correctness (the bridge to
`Circuit.denote`) is `Qif.Circ.denote_toCircuit` in `QifProof/Machine/Circ.lean`.
-/

namespace Qif

/-- Forward instruction lists on `k` qubit wires (no adjoint, no inverse). -/
inductive Circ : Nat → Type where
  | id (k : Nat) : Circ k
  | gate (g : Gate) (h : g.arity = k) : Circ k
  | swap (a b : Nat) (h : a + b = k) : Circ k
  | seq (c₁ c₂ : Circ k) : Circ k
  | par (c₁ : Circ a) (c₂ : Circ b) (h : a + b = k) : Circ k
  | ctrl (c₀ c₁ : Circ j) (h : j + 1 = k) : Circ k

namespace Circ

/-- Transport along an equality of widths. -/
def cast {k k' : Nat} (h : k = k') (c : Circ k) : Circ k' := h ▸ c

@[simp] theorem cast_rfl {k : Nat} (c : Circ k) : c.cast rfl = c := rfl

/-- Number of nodes. -/
def size : Circ k → Nat
  | id _ | gate .. | swap .. => 1
  | seq c₁ c₂ | par c₁ c₂ _ | ctrl c₁ c₂ _ => c₁.size + c₂.size + 1

/-- Number of gate occurrences. -/
def gateCount : Circ k → Nat
  | gate .. => 1
  | id _ | swap .. => 0
  | seq c₁ c₂ | par c₁ c₂ _ | ctrl c₁ c₂ _ => c₁.gateCount + c₂.gateCount

/-- Printing (for debugging and tests). -/
def toString : Circ k → String
  | id k => s!"id{k}"
  | gate g _ => g.name
  | swap a b _ => s!"sw({a},{b})"
  | seq c₁ c₂ => s!"({c₁.toString} ; {c₂.toString})"
  | par c₁ c₂ _ => s!"({c₁.toString} ⊗ {c₂.toString})"
  | ctrl c₀ c₁ _ => s!"case[{c₀.toString} | {c₁.toString}]"

instance : ToString (Circ k) := ⟨toString⟩

/-! ## Translation to the structured back end -/

theorem qs_gate {g : Gate} {k : Nat} (h : g.arity = k) : qs k = g.ports := by
  rw [Gate.ports_eq, h]

theorem qs_par {a b k : Nat} (h : a + b = k) : qs k = qs a ++ qs b := by
  rw [← h, qs_add]

theorem qs_ctrl {j k : Nat} (h : j + 1 = k) : qs k = qs j ++ [2] := by
  rw [← h, qs_add]; rfl

/-- The structured circuit of an instruction list.  Width bookkeeping becomes `recast`
(a free relabelling); block swaps become `bswap`; control becomes `mux`. -/
def toCircuit : {k : Nat} → Circ k → Circuit (qs k) (qs k)
  | _, id k => .id (qs k)
  | _, gate g h => .recast (qs_gate h) ⨾ .gate g ⨾ .recast (qs_gate h).symm
  | _, swap a b h =>
    .recast (qs_par h) ⨾ .bswap (qs a) (qs b) ⨾ .recast (qs_par ((Nat.add_comm b a).trans h)).symm
  | _, seq c₁ c₂ => toCircuit c₁ ⨾ toCircuit c₂
  | _, par c₁ c₂ h => .recast (qs_par h) ⨾ .par (toCircuit c₁) (toCircuit c₂) ⨾ .recast (qs_par h).symm
  | _, ctrl c₀ c₁ h =>
    .recast (qs_ctrl h) ⨾ .mux (toCircuit c₀) (toCircuit c₁) ⨾ .recast (qs_ctrl h).symm

end Circ

end Qif
