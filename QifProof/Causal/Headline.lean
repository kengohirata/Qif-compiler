import QifProof.Causal.Fundamental
import QifProof.Compile.Adequacy

/-!
# Unconditional soundness and adequacy (T6, T14)

With `linksLegal_all` (every cut of every pure derivation closes legally, T9–T11) the
link-legality hypothesis of compile soundness and of adequacy is discharged:

* `compile_spec`, `compile_denote`, `compile_apply_ket0`: eq. (1) for **every** pure derivation;
* `compile_simplify_denote`: the simplified program compiles to the original semantics;
* `adequacy`, `adequacy_simplify`: `⟦M⟧_CPM` is the traced circuit of the compiled dilation, for
  **every** C-mode program `M` (no restriction on its cuts).
-/

namespace Qif

open Basis (split append flat)
open scoped Mat

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- **T6** (unconditional). -/
theorem compile_spec {Γ : Ctx} {a : Ty} (t : Term .q Γ a) :
    (compile t).Spec (sem (K := K) t) :=
  compile_spec_of_legal t (linksLegal_all t)

/-- **T6, eq. (1) entrywise** (unconditional): on a zero work input, `compile t` outputs zero
work and acts as `⟦t⟧_Q`. -/
theorem compile_denote {Γ : Ctx} {a : Ty} (t : Term .q Γ a)
    (y : Basis (outputs Γ a)) (x : Basis (inputs Γ a)) (w : Fin (compile t).s)
    (z : Fin (compile t).r) (hz : z.val = 0) :
    ((compile t).circ.denote : Mat K (inputs Γ a ++ [(compile t).r]) (outputs Γ a ++ [(compile t).s]))
        (append y (w, ())) (append x (z, ())) =
      if w.val = 0 then (denoteQ t : Mat K _ _) y x else 0 :=
  compile_denote_of_legal t (linksLegal_all t) y x w z hz

/-- **T6, eq. (1) on vectors** (unconditional). -/
theorem compile_apply_ket0' {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (ψ : Vec K (inputs Γ a)) :
    ((compile t).circ.denote ⬝ (ψ ⊗ₖ ket0 (compile t).r (compile_spec (K := K) t).1) :
        Mat K ([] ++ []) (outputs Γ a ++ [(compile t).s])) =
      ((denoteQ t ⬝ ψ) ⊗ₖ
        ket0 (compile t).s ((compile t).s_pos (compile_spec (K := K) t).1)) :=
  compile_apply_ket0 t (linksLegal_all t) ψ

/-- **The simplified program compiles to the original semantics** (unconditional). -/
theorem compile_simplify_denote {Γ : Ctx} {a : Ty} (budget : Nat) (t : Term .q Γ a)
    (y : Basis (outputs Γ a)) (x : Basis (inputs Γ a))
    (w : Fin (compile (simplify budget t)).s) (z : Fin (compile (simplify budget t)).r)
    (hz : z.val = 0) :
    ((compile (simplify budget t)).circ.denote : Mat K _ _) (append y (w, ())) (append x (z, ())) =
      if w.val = 0 then (denoteQ t : Mat K _ _) y x else 0 :=
  compile_simplify_denote_of_legal budget t (linksLegal_all _) y x w z hz

/-- **T14, adequacy** (unsimplified pipeline, unconditional): `⟦M⟧_CPM` is the traced circuit of
`compile (dilate M)`. -/
theorem adequacy {Γ : Ctx} {a : Ty} (M : Term .c Γ a)
    (w : Fin (compile (dilate M).body).s) (z : Fin (compile (dilate M).body).r)
    (hw : w.val = 0) (hz : z.val = 0)
    (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) :
    (cpm M ρ ρ' β β' : K) = tracedCircuit (compile (dilate M).body) w z ρ ρ' β β' :=
  adequacy_of_legal M (linksLegal_all _) w z hw hz ρ ρ' β β'

/-- **T14, adequacy** (simplified pipeline, unconditional). -/
theorem adequacy_simplify {Γ : Ctx} {a : Ty} (budget : Nat) (M : Term .c Γ a)
    (w : Fin (compile (simplify budget (dilate M).body)).s)
    (z : Fin (compile (simplify budget (dilate M).body)).r) (hw : w.val = 0) (hz : z.val = 0)
    (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) :
    (cpm M ρ ρ' β β' : K) =
      tracedCircuit (compile (simplify budget (dilate M).body)) w z ρ ρ' β β' :=
  adequacy_simplify_of_legal budget M (linksLegal_all _) w z hw hz ρ ρ' β β'

end

end Qif
