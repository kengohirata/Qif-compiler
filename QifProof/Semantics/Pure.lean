import QifProof.Semantics.Asn
import QifProof.Circuit.Gate

/-!
# Pure (Q-mode) denotational semantics `⟦t⟧_Q`

A pure derivation `Γ ⊢ a` denotes a tensor with one index per port of the judgment:

`sem t : CAsn Γ → Asn a → K`,

the amplitude of the basis states chosen on all ports (`Γ⁺`, `Γ⁻`, `a⁺`, `a⁻`).  The clauses are
the value clauses (wires, interpreted gates, zero-extension `inj`, register regroupings) and **ordinary
index contraction** on every cut (`app`, `letPair`, `letSeq`): the cut formula's assignment is
summed over (`asum`).  A coherent `mux` is block diagonal in its control.

`denoteQ t : Mat K (inputs Γ a) (outputs Γ a)` reads the tensor as the linear map
`Γ⁺ a⁻ → Γ⁻ a⁺` (the oriented Hilbert-space interpretation of the tex; `Γ` first).

The C-only constructors never occur in a Q-mode derivation; they are given the value `0`.
-/

namespace Qif

namespace Basis

/-- `(xs ++ ys) ++ zs → xs ++ (ys ++ zs)`. -/
def assoc {xs ys zs : Ports} (x : Basis ((xs ++ ys) ++ zs)) : Basis (xs ++ (ys ++ zs)) :=
  append (split (split x).1).1 (append (split (split x).1).2 (split x).2)

/-- `xs ++ (ys ++ zs) → (xs ++ ys) ++ zs`. -/
def unassoc {xs ys zs : Ports} (x : Basis (xs ++ (ys ++ zs))) : Basis ((xs ++ ys) ++ zs) :=
  append (append (split x).1 (split (split x).2).1) (split (split x).2).2

/-- `(ws ++ xs) ++ (ys ++ zs) → (ws ++ ys) ++ (xs ++ zs)`. -/
def mid {ws xs ys zs : Ports} (x : Basis ((ws ++ xs) ++ (ys ++ zs))) :
    Basis ((ws ++ ys) ++ (xs ++ zs)) :=
  append (append (split (split x).1).1 (split (split x).2).1)
    (append (split (split x).1).2 (split (split x).2).2)

@[simp] theorem assoc_append {xs ys zs : Ports} (a : Basis xs) (b : Basis ys) (c : Basis zs) :
    assoc (append (append a b) c) = append a (append b c) := by simp [assoc]

@[simp] theorem unassoc_append {xs ys zs : Ports} (a : Basis xs) (b : Basis ys) (c : Basis zs) :
    unassoc (append a (append b c)) = append (append a b) c := by simp [unassoc]

@[simp] theorem mid_append {ws xs ys zs : Ports} (a : Basis ws) (b : Basis xs) (c : Basis ys)
    (d : Basis zs) : mid (append (append a b) (append c d)) = append (append a c) (append b d) := by
  simp [mid]

end Basis

section
variable {K : Type} [Scalar K] [GateInterp K]

open Basis (split append)

/-- The interpreted matrix of a gate, on the positive ports of its type. -/
def Gate.tyMat : (g : Gate) → Mat K (g.ty.ports true) (g.ty.ports true)
  | .x => GateInterp.gmat .x
  | .y => GateInterp.gmat .y
  | .z => GateInterp.gmat .z
  | .h => GateInterp.gmat .h
  | .s => GateInterp.gmat .s
  | .sdg => GateInterp.gmat .sdg
  | .t => GateInterp.gmat .t
  | .tdg => GateInterp.gmat .tdg
  | .cx => GateInterp.gmat .cx
  | .cz => GateInterp.gmat .cz
  | .swap => GateInterp.gmat .swap
  | .ccx => GateInterp.gmat .ccx
  | .call i k => GateInterp.gmat (.call i k)

/-- The tensor denoted by a derivation (`qif-machine.tex` p. 6, the ideal tensor `C_D`). -/
def sem : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → CAsn Γ → Asn a → K
  | _, _, _, .var _ _, ρ, β => if β = ρ.1 then 1 else 0
  | _, _, _, .unit, _, _ => 1
  | _, _, _, .exch e t, ρ, β => sem t (e.act ρ) β
  | _, _, _, .lam t, ρ, β =>
    sem t (((split β.2).1, (split β.1).1), ρ) ((split β.1).2, (split β.2).2)
  | _, _, _, .app (a := A) s f x, ρ, β =>
    asum A (fun α => sem f (s.pl ρ) (append α.2 β.1, append α.1 β.2) * sem x (s.pr ρ) α)
  | _, _, _, .pair s t u, ρ, β =>
    sem t (s.pl ρ) ((split β.1).1, (split β.2).1) * sem u (s.pr ρ) ((split β.1).2, (split β.2).2)
  | _, _, _, .letUnit s t u, ρ, β => sem t (s.pl ρ) ((), ()) * sem u (s.pr ρ) β
  | _, _, _, .letPair (a := A) (b := B) s M N, ρ, β =>
    asum (.tensor A B) (fun α => sem M (s.pl ρ) α *
      sem N (((split α.1).1, (split α.2).1), (((split α.1).2, (split α.2).2), s.pr ρ)) β)
  | _, _, _, .gate g, _, β => Gate.tyMat g (split β.1).2 (split β.2).1
  | _, _, _, .inj .., _, β => if Basis.flat (split β.1).2 = Basis.flat (split β.2).1 then 1 else 0
  | _, _, _, .cast .., _, β =>
    if Basis.flat (split β.1).2 = Basis.flat (split β.2).1 ∧
        Basis.flat (split β.1).1 = Basis.flat (split β.2).2 then 1 else 0
  | _, _, _, .seq s t u, ρ, β =>
    sem t (s.pl ρ) ((split β.1).1, (split β.2).1) * sem u (s.pr ρ) ((split β.1).2, (split β.2).2)
  | _, _, _, .letSeq (a := A) (b := B) s s' M N₁ N₂, ρ, β =>
    asum (.seq A B) (fun α => sem M (s.pl ρ) α *
      (sem N₁ (((split α.1).1, (split α.2).1), s'.pl (s.pr ρ)) ((split β.1).1, (split β.2).1) *
        sem N₂ (((split α.1).2, (split α.2).2), s'.pr (s.pr ρ)) ((split β.1).2, (split β.2).2)))
  | _, _, _, .awaitQ _ t, ρ, β => sem t ρ β
  | _, _, _, .expose _ t, ρ, β => sem t ρ (Basis.assoc β.1, Basis.assoc β.2)
  | _, _, _, .assocL t, ρ, β => sem t ρ (Basis.unassoc β.1, Basis.unassoc β.2)
  | _, _, _, .assocR t, ρ, β => sem t ρ (Basis.assoc β.1, Basis.assoc β.2)
  | _, _, _, .interch t, ρ, β => sem t ρ (Basis.mid β.1, Basis.mid β.2)
  | _, _, _, .mux s c t e, ρ, β =>
    sem c (s.pl ρ) ((split β.1).2, ()) *
      (if (split β.1).2.1 = 0 then sem t (s.pr ρ) ((split β.1).1, (split β.2).1)
        else sem e (s.pr ρ) ((split β.1).1, (split β.2).1))
  | _, _, _, .embed .., _, _ => 0
  | _, _, _, .meas, _, _ => 0
  | _, _, _, .bconst _, _, _ => 0
  | _, _, _, .ket _, _, _ => 0
  | _, _, _, .cif .., _, _ => 0
  | _, _, _, .glob .., _, _ => 0
  | _, _, _, .cwhile .., _, _ => 0

/-- Context assignment from the basis states of the context's inputs and outputs. -/
def CAsn.ofB : (Γ : Ctx) → Basis (ctxPorts true Γ) → Basis (ctxPorts false Γ) → CAsn Γ
  | [], _, _ => ()
  | _ :: Γ, p, n => (((split p).1, (split n).1), ofB Γ (split p).2 (split n).2)

/-- The inputs of a context assignment. -/
def CAsn.inB : (Γ : Ctx) → CAsn Γ → Basis (ctxPorts true Γ)
  | [], _ => ()
  | _ :: Γ, ρ => append ρ.1.1 (inB Γ ρ.2)

/-- The outputs of a context assignment. -/
def CAsn.outB : (Γ : Ctx) → CAsn Γ → Basis (ctxPorts false Γ)
  | [], _ => ()
  | _ :: Γ, ρ => append ρ.1.2 (outB Γ ρ.2)

@[simp] theorem CAsn.ofB_inB_outB : (Γ : Ctx) → (ρ : CAsn Γ) → ofB Γ (inB Γ ρ) (outB Γ ρ) = ρ
  | [], () => rfl
  | _ :: Γ, ((p, n), ρ) => by simp [ofB, inB, outB, ofB_inB_outB Γ ρ]

@[simp] theorem CAsn.inB_ofB : (Γ : Ctx) → (p : Basis (ctxPorts true Γ)) →
    (n : Basis (ctxPorts false Γ)) → inB Γ (ofB Γ p n) = p
  | [], (), _ => rfl
  | a :: Γ, p, n => by
    simp only [ofB, inB, inB_ofB Γ]
    exact Basis.append_split (xs := a.ports true) p

@[simp] theorem CAsn.outB_ofB : (Γ : Ctx) → (p : Basis (ctxPorts true Γ)) →
    (n : Basis (ctxPorts false Γ)) → outB Γ (ofB Γ p n) = n
  | [], _, () => rfl
  | a :: Γ, p, n => by
    simp only [ofB, outB, outB_ofB Γ]
    exact Basis.append_split (xs := a.ports false) n

/-- **The pure denotational semantics** `⟦t⟧_Q : Γ⁺ a⁻ → Γ⁻ a⁺`. -/
def denoteQ {Γ : Ctx} {a : Ty} (t : Term .q Γ a) : Mat K (inputs Γ a) (outputs Γ a) :=
  fun y x => sem t (CAsn.ofB Γ (split x).1 (split y).1) ((split y).2, (split x).2)

theorem denoteQ_apply {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (ρ : CAsn Γ) (β : Asn a) :
    (denoteQ t : Mat K _ _) (append (CAsn.outB Γ ρ) β.1) (append (CAsn.inB Γ ρ) β.2) =
      sem t ρ β := by
  simp [denoteQ]

/-- Two derivations with the same tensor have the same denotation. -/
theorem denoteQ_congr {Γ : Ctx} {a : Ty} {t u : Term .q Γ a}
    (h : ∀ ρ β, (sem t ρ β : K) = sem u ρ β) : (denoteQ t : Mat K _ _) = denoteQ u := by
  funext y x; exact h _ _

/-! ### Basic equations -/

theorem sem_castCtx {m : Mode} {Γ Γ' : Ctx} {a : Ty} (h : Γ = Γ') (t : Term m Γ a) (ρ : CAsn Γ')
    (β : Asn a) : (sem (t.castCtx h) ρ β : K) = sem t (CAsn.cast h.symm ρ) β := by
  subst h; rfl

theorem sem_castTy {m : Mode} {Γ : Ctx} {a a' : Ty} (h : a = a') (t : Term m Γ a) (ρ : CAsn Γ)
    (β : Asn a') : (sem (h ▸ t) ρ β : K) = sem t ρ (h ▸ β) := by
  subst h; rfl

end

end Qif
