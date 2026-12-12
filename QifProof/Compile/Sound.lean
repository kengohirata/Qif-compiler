import QifProof.Compile.Leaf
import QifProof.Compile.Cut
import QifProof.Semantics.Simplify

/-!
# Compile soundness

For every Q-mode derivation `t`, the compiled value `compile t` realises the pure semantics
`⟦t⟧_Q` (`QifProof/Semantics/Pure.lean`) with a clean work register (`qif-machine.tex` eq. (1)):

`⟦compile t⟧ (ψ ⊗ |0⟩) = (⟦t⟧_Q ψ) ⊗ |0⟩`.

* `compileM_spec` / `compile_spec_of_legal` (**T6**): under `linksLegal K t`, i.e. every closure
  step of every cut is non-signalling (Lemma 1's hypothesis, eq. (3)).
* `compile_spec_firstOrder` (**T7**): unconditionally for derivations whose cut formulas have no
  negative ports (`firstOrderCuts`); then every `closeAll` is `closeAll []` and there is
  nothing to close.
* `compile_denote_of_legal`, `compile_apply_ket0`: the entrywise and the vector forms of eq. (1).
-/

namespace Qif

open Basis (split append flat)
open scoped Mat
open Circuit

/-- Every closure step of every cut of `t` is non-signalling (over the scalars `K`). -/
def linksLegal (K : Type) [Scalar K] [CliffordT K] :
    {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → m = .q → Prop
  | _, _, _, .var _ _, rfl => True
  | _, _, _, .unit, rfl => True
  | _, _, _, .gate _, rfl => True
  | _, _, _, .inj .., rfl => True
  | _, _, _, .cast .., rfl => True
  | _, _, _, .exch _ t, rfl => linksLegal K t rfl
  | _, _, _, .lam t, rfl => linksLegal K t rfl
  | _, _, _, .awaitQ _ t, rfl => linksLegal K t rfl
  | _, _, _, .expose _ t, rfl => linksLegal K t rfl
  | _, _, _, .assocL t, rfl => linksLegal K t rfl
  | _, _, _, .assocR t, rfl => linksLegal K t rfl
  | _, _, _, .interch t, rfl => linksLegal K t rfl
  | _, _, _, .pair _ t u, rfl => linksLegal K t rfl ∧ linksLegal K u rfl
  | _, _, _, .seq _ t u, rfl => linksLegal K t rfl ∧ linksLegal K u rfl
  | _, _, _, .letUnit _ t u, rfl => linksLegal K t rfl ∧ linksLegal K u rfl
  | _, _, _, .mux _ c t e, rfl => linksLegal K c rfl ∧ linksLegal K t rfl ∧ linksLegal K e rfl
  | _, _, _, .app (a := A) s f x, rfl => linksLegal K f rfl ∧ linksLegal K x rfl ∧
      ClosesLegal K (A.ports false) (Compiled.appU s (compileM f rfl) (compileM x rfl))
  | _, _, _, .letPair (a := A) (b := B) s M N, rfl => linksLegal K M rfl ∧ linksLegal K N rfl ∧
      ClosesLegal K (A.ports false ++ B.ports false)
        (Compiled.letPairU s (compileM M rfl) (compileM N rfl))
  | _, _, _, .letSeq (a := A) (b := B) s s' M N₁ N₂, rfl => linksLegal K M rfl ∧
      linksLegal K N₁ rfl ∧ linksLegal K N₂ rfl ∧
      ClosesLegal K (A.ports false ++ B.ports false)
        (Compiled.letSeqU s s' (compileM M rfl) (compileM N₁ rfl) (compileM N₂ rfl))

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- **T6** (structural form). -/
theorem compileM_spec : {m : Mode} → {Γ : Ctx} → {a : Ty} → (t : Term m Γ a) → (h : m = .q) →
    linksLegal K t h → (compileM t h).Spec (sem (K := K) t)
  | _, _, _, .var a hA, rfl, _ => varV_spec a hA
  | _, _, _, .unit, rfl, _ => unitV_spec
  | _, _, _, .gate g, rfl, _ => gateV_spec g
  | _, _, _, .inj n N hn h, rfl, _ => injV_spec n N hn h
  | _, _, _, .cast a b h ha hb, rfl, _ => castV_spec a b h ha hb
  | _, _, _, .exch e t, rfl, hL => exchV_spec e (compileM_spec t rfl hL)
  | _, _, _, .lam t, rfl, hL => lamV_spec (compileM_spec t rfl hL)
  | _, _, _, .awaitQ _ t, rfl, hL => awaitV_spec (compileM_spec t rfl hL)
  | _, _, _, .expose _ t, rfl, hL => exposeV_spec (compileM_spec t rfl hL)
  | _, _, _, .assocL t, rfl, hL => assocLV_spec (compileM_spec t rfl hL)
  | _, _, _, .assocR t, rfl, hL => assocRV_spec (compileM_spec t rfl hL)
  | _, _, _, .interch t, rfl, hL => interchV_spec (compileM_spec t rfl hL)
  | _, _, _, .pair s t u, rfl, hL => pairV_spec s (compileM_spec t rfl hL.1) (compileM_spec u rfl hL.2)
  | _, _, _, .seq s t u, rfl, hL => seqV_spec s (compileM_spec t rfl hL.1) (compileM_spec u rfl hL.2)
  | _, _, _, .letUnit s t u, rfl, hL =>
    letUnitV_spec s (compileM_spec t rfl hL.1) (compileM_spec u rfl hL.2)
  | _, _, _, .mux s c t e, rfl, hL =>
    muxV_spec s (compileM_spec c rfl hL.1) (compileM_spec t rfl hL.2.1)
      (compileM_spec e rfl hL.2.2)
  | _, _, _, .app s f x, rfl, hL =>
    appV_spec s (compileM_spec f rfl hL.1) (compileM_spec x rfl hL.2.1) hL.2.2
  | _, _, _, .letPair s M N, rfl, hL =>
    letPairV_spec s (compileM_spec M rfl hL.1) (compileM_spec N rfl hL.2.1) hL.2.2
  | _, _, _, .letSeq s s' M N₁ N₂, rfl, hL =>
    letSeqV_spec s s' (compileM_spec M rfl hL.1) (compileM_spec N₁ rfl hL.2.1)
      (compileM_spec N₂ rfl hL.2.2.1) hL.2.2.2

/-- **T6. Compile soundness** under non-signalling closures. -/
theorem compile_spec_of_legal {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (hL : linksLegal K t rfl) :
    (compile t).Spec (sem (K := K) t) :=
  compileM_spec t rfl hL

/-- Eq. (1) entrywise: on a zero work input, `compile t` outputs zero work and acts as `⟦t⟧_Q`. -/
theorem compile_denote_of_legal {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (hL : linksLegal K t rfl)
    (y : Basis (outputs Γ a)) (x : Basis (inputs Γ a)) (w : Fin (compile t).s)
    (z : Fin (compile t).r) (hz : z.val = 0) :
    ((compile t).circ.denote : Mat K (inputs Γ a ++ [(compile t).r]) (outputs Γ a ++ [(compile t).s]))
        (append y (w, ())) (append x (z, ())) =
      if w.val = 0 then (denoteQ t : Mat K _ _) y x else 0 :=
  (compile_spec_of_legal t hL).workSpec y x w z hz

omit [Scalar K] [CliffordT K] in
theorem inputs_prod_pos (Γ : Ctx) (a : Ty) : 0 < (inputs Γ a).prod := by
  apply prod_pos_of_mem
  intro d h
  simp only [inputs, List.mem_append] at h
  rcases h with h | h
  · exact ctxPorts_pos true Γ d h
  · exact Ty.ports_pos a false d h

omit [Scalar K] [CliffordT K] in
/-- A non-empty work input forces a non-empty work output. -/
theorem Compiled.s_pos {Γ : Ctx} {a : Ty} (v : Compiled Γ a) (hr : 0 < v.r) : 0 < v.s := by
  have e := Circuit.prod_eq v.circ
  simp only [List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one] at e
  have h1 := Nat.mul_pos (inputs_prod_pos Γ a) hr
  rw [e] at h1
  rcases Nat.eq_zero_or_pos v.s with h | h
  · rw [h, Nat.mul_zero] at h1; exact absurd h1 (Nat.lt_irrefl 0)
  · exact h

/-- The zero state of a work register. -/
def ket0 (n : Nat) (h : 0 < n) : Vec K [n] := Mat.ket (xs := [n]) (⟨0, h⟩, ())

/-- **Eq. (1)** on vectors: `⟦compile t⟧ (ψ ⊗ |0⟩) = (⟦t⟧_Q ψ) ⊗ |0⟩`. -/
theorem compile_apply_ket0 {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (hL : linksLegal K t rfl)
    (ψ : Vec K (inputs Γ a)) :
    ((compile t).circ.denote ⬝ (ψ ⊗ₖ ket0 (compile t).r (compile_spec_of_legal t hL).1) :
        Mat K ([] ++ []) (outputs Γ a ++ [(compile t).s])) =
      ((denoteQ t ⬝ ψ) ⊗ₖ
        ket0 (compile t).s ((compile t).s_pos (compile_spec_of_legal (K := K) t hL).1)) := by
  funext Y u
  obtain ⟨y, w', rfl⟩ : ∃ y w', Y = append y w' := ⟨_, _, (Basis.append_split Y).symm⟩
  obtain ⟨w, ⟨⟩⟩ := w'
  cases u
  have hk : ∀ {X : Ports} {n : Nat} (M : Vec K X) (N : Vec K [n]) (x : Basis X) (i : Fin n),
      (M ⊗ₖ N : Mat K ([] ++ []) (X ++ [n])) (append x (i, ())) () = M x () * N (i, ()) () :=
    fun M N x i => Mat.kron_apply_append M N x (i, ()) () ()
  rw [Mat.mul_apply, bsum_append]
  simp only [bsum_single]
  have hx : ∀ x : Basis (inputs Γ a),
      fsum (compile t).r (fun i =>
        ((compile t).circ.denote : Mat K _ _) (append y (w, ())) (append x (i, ())) *
          (ψ ⊗ₖ ket0 (compile t).r (compile_spec_of_legal t hL).1 :
            Mat K ([] ++ []) (inputs Γ a ++ [(compile t).r])) (append x (i, ())) ()) =
        (if w.val = 0 then (denoteQ t : Mat K _ _) y x else 0) * ψ x () := by
    intro x
    simp only [hk, ket0, Mat.ket_apply, Prod.mk.injEq, and_true, K_mul_ite, K_mul_one, K_mul_zero,
      fsum_ite_eq]
    rw [compile_denote_of_legal t hL y x w _ rfl]
  rw [bsum_congr hx, hk, Mat.mul_apply]
  simp only [ket0, Mat.ket_apply, Prod.mk.injEq, and_true]
  by_cases hw : w.val = 0
  · have : w = ⟨0, (compile t).s_pos (compile_spec_of_legal (K := K) t hL).1⟩ := Fin.ext hw
    simp only [this, ite_true, K_mul_one]
  · have : ¬ w = ⟨0, (compile t).s_pos (compile_spec_of_legal (K := K) t hL).1⟩ :=
      fun e => hw (by rw [e])
    simp only [hw, this, ite_false, K_zero_mul, K_mul_zero, bsum_zero]

/-! ## First-order cuts (T7) -/

/-- Every cut formula of `t` has no negative ports (first-order cuts). -/
def firstOrderCuts : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → m = .q → Prop
  | _, _, _, .var _ _, rfl => True
  | _, _, _, .unit, rfl => True
  | _, _, _, .gate _, rfl => True
  | _, _, _, .inj .., rfl => True
  | _, _, _, .cast .., rfl => True
  | _, _, _, .exch _ t, rfl => firstOrderCuts t rfl
  | _, _, _, .lam t, rfl => firstOrderCuts t rfl
  | _, _, _, .awaitQ _ t, rfl => firstOrderCuts t rfl
  | _, _, _, .expose _ t, rfl => firstOrderCuts t rfl
  | _, _, _, .assocL t, rfl => firstOrderCuts t rfl
  | _, _, _, .assocR t, rfl => firstOrderCuts t rfl
  | _, _, _, .interch t, rfl => firstOrderCuts t rfl
  | _, _, _, .pair _ t u, rfl => firstOrderCuts t rfl ∧ firstOrderCuts u rfl
  | _, _, _, .seq _ t u, rfl => firstOrderCuts t rfl ∧ firstOrderCuts u rfl
  | _, _, _, .letUnit _ t u, rfl => firstOrderCuts t rfl ∧ firstOrderCuts u rfl
  | _, _, _, .mux _ c t e, rfl => firstOrderCuts c rfl ∧ firstOrderCuts t rfl ∧ firstOrderCuts e rfl
  | _, _, _, .app (a := A) _ f x, rfl =>
    A.ports false = [] ∧ firstOrderCuts f rfl ∧ firstOrderCuts x rfl
  | _, _, _, .letPair (a := A) (b := B) _ M N, rfl =>
    A.ports false ++ B.ports false = [] ∧ firstOrderCuts M rfl ∧ firstOrderCuts N rfl
  | _, _, _, .letSeq (a := A) (b := B) _ _ M N₁ N₂, rfl =>
    A.ports false ++ B.ports false = [] ∧ firstOrderCuts M rfl ∧ firstOrderCuts N₁ rfl ∧
      firstOrderCuts N₂ rfl

theorem closesLegal_of_eq_nil (K : Type) [Scalar K] [CliffordT K] {xs ys : Ports} :
    (ws : Ports) → (U : Circuit (ws ++ xs) (ws ++ ys)) → ws = [] → ClosesLegal K ws U
  | [], _, _ => trivial

/-- First-order cuts have nothing to close: their closures are legal. -/
theorem linksLegal_of_firstOrder (K : Type) [Scalar K] [CliffordT K] :
    {m : Mode} → {Γ : Ctx} → {a : Ty} → (t : Term m Γ a) → (h : m = .q) →
    firstOrderCuts t h → linksLegal K t h
  | _, _, _, .var _ _, rfl, _ => trivial
  | _, _, _, .unit, rfl, _ => trivial
  | _, _, _, .gate _, rfl, _ => trivial
  | _, _, _, .inj .., rfl, _ => trivial
  | _, _, _, .cast .., rfl, _ => trivial
  | _, _, _, .exch _ t, rfl, h => linksLegal_of_firstOrder K t rfl h
  | _, _, _, .lam t, rfl, h => linksLegal_of_firstOrder K t rfl h
  | _, _, _, .awaitQ _ t, rfl, h => linksLegal_of_firstOrder K t rfl h
  | _, _, _, .expose _ t, rfl, h => linksLegal_of_firstOrder K t rfl h
  | _, _, _, .assocL t, rfl, h => linksLegal_of_firstOrder K t rfl h
  | _, _, _, .assocR t, rfl, h => linksLegal_of_firstOrder K t rfl h
  | _, _, _, .interch t, rfl, h => linksLegal_of_firstOrder K t rfl h
  | _, _, _, .pair _ t u, rfl, h =>
    ⟨linksLegal_of_firstOrder K t rfl h.1, linksLegal_of_firstOrder K u rfl h.2⟩
  | _, _, _, .seq _ t u, rfl, h =>
    ⟨linksLegal_of_firstOrder K t rfl h.1, linksLegal_of_firstOrder K u rfl h.2⟩
  | _, _, _, .letUnit _ t u, rfl, h =>
    ⟨linksLegal_of_firstOrder K t rfl h.1, linksLegal_of_firstOrder K u rfl h.2⟩
  | _, _, _, .mux _ c t e, rfl, h =>
    ⟨linksLegal_of_firstOrder K c rfl h.1, linksLegal_of_firstOrder K t rfl h.2.1,
      linksLegal_of_firstOrder K e rfl h.2.2⟩
  | _, _, _, .app _ f x, rfl, h =>
    ⟨linksLegal_of_firstOrder K f rfl h.2.1, linksLegal_of_firstOrder K x rfl h.2.2,
      closesLegal_of_eq_nil K _ _ h.1⟩
  | _, _, _, .letPair _ M N, rfl, h =>
    ⟨linksLegal_of_firstOrder K M rfl h.2.1, linksLegal_of_firstOrder K N rfl h.2.2,
      closesLegal_of_eq_nil K _ _ h.1⟩
  | _, _, _, .letSeq _ _ M N₁ N₂, rfl, h =>
    ⟨linksLegal_of_firstOrder K M rfl h.2.1, linksLegal_of_firstOrder K N₁ rfl h.2.2.1,
      linksLegal_of_firstOrder K N₂ rfl h.2.2.2, closesLegal_of_eq_nil K _ _ h.1⟩

/-- **T7. Compile soundness for first-order cuts** (unconditional). -/
theorem compile_spec_firstOrder {Γ : Ctx} {a : Ty} (t : Term .q Γ a)
    (h : firstOrderCuts t rfl) : (compile t).Spec (sem (K := K) t) :=
  compile_spec_of_legal t (linksLegal_of_firstOrder K t rfl h)

/-- **T7**, eq. (1) on vectors. -/
theorem compile_apply_ket0_firstOrder {Γ : Ctx} {a : Ty} (t : Term .q Γ a)
    (h : firstOrderCuts t rfl) (ψ : Vec K (inputs Γ a)) :
    ((compile t).circ.denote ⬝
        (ψ ⊗ₖ ket0 (compile t).r (compile_spec_of_legal t (linksLegal_of_firstOrder K t rfl h)).1) :
        Mat K ([] ++ []) (outputs Γ a ++ [(compile t).s])) =
      ((denoteQ t ⬝ ψ) ⊗ₖ ket0 (compile t).s ((compile t).s_pos
        (compile_spec_of_legal (K := K) t (linksLegal_of_firstOrder K t rfl h)).1)) :=
  compile_apply_ket0 t (linksLegal_of_firstOrder K t rfl h) ψ

/-! ## The simplifier -/

/-- The simplified program compiles to a circuit realising the **original** semantics. -/
theorem compile_simplify_denote_of_legal {Γ : Ctx} {a : Ty} (budget : Nat) (t : Term .q Γ a)
    (hL : linksLegal K (simplify budget t) rfl) (y : Basis (outputs Γ a)) (x : Basis (inputs Γ a))
    (w : Fin (compile (simplify budget t)).s) (z : Fin (compile (simplify budget t)).r)
    (hz : z.val = 0) :
    ((compile (simplify budget t)).circ.denote : Mat K _ _) (append y (w, ())) (append x (z, ())) =
      if w.val = 0 then (denoteQ t : Mat K _ _) y x else 0 := by
  rw [compile_denote_of_legal _ hL y x w z hz, denoteQ_simplify]

end

end Qif
