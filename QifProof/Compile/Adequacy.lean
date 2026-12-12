import QifProof.Compile.Sound
import QifProof.Semantics.Adequacy

/-!
# Adequacy of the whole pipeline (T14)

The CPM semantics of a C-mode program is read off the circuit that the pipeline
`dilate → (simplify →) compile` produces:

`⟦M⟧_CPM(ρ) = Tr_ζ [ V (ρ ⊗ |1…1⟩⟨1…1|_α ⊗ |0⟩⟨0|_work) V† ]`, with the work output `|0⟩`.

In entry form, with `V = ⟦compile M♯⟧`:

`cpm M ρ ρ' β β' = Σ_{α, ζ} w(α) · ⟨ρ⁻ β⁺ ζ, 0| V |ρ⁺ β⁻ α, 0⟩ · conj ⟨ρ'⁻ β'⁺ ζ, 0| V |ρ'⁺ β'⁻ α, 0⟩`.

Here `w(α) = 1` iff every environment input is `|1⟩`.  The environment sinks `ζ` are traced,
and the work register enters and leaves in `|0⟩`.  For first-order `Γ` and `a` (no negative
ports) the left-hand side is `⟨β| ⟦M⟧(|ρ⟩⟨ρ'|) |β'⟩`.  The `Bool` encoding `s_Δ` is the
diagonal embedding `|b⟩⟨b|`, and the readout `r_A` dephases `Bool` outputs; both are the
identity on the basis states used here.

The statements are stated under the link-legality hypothesis of T6 (`linksLegal`).  They are
unconditional (T7) when the cuts of the compiled derivation are first-order
(`firstOrderCuts`).
-/

namespace Qif

open Basis (split append)

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- The traced, `|1⟩`-prepared reading of a compiled circuit with clean work registers. -/
def tracedCircuit {Γ : Ctx} {n m : Nat} {a : Ty} (v : Compiled (Γ.map Ty.eraseBit ++ env n m) a.eraseBit)
    (w : Fin v.s) (z : Fin v.r) (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) : K :=
  csum (env n m) (fun σ => cwt _ σ *
    ((v.circ.denote : Mat K _ _)
        (append (outState _ _ (Split.cjoin _ _ ρ σ) β) (w, ()))
        (append (inState _ _ (Split.cjoin _ _ ρ σ) β) (z, ())) *
      star ((v.circ.denote : Mat K _ _)
        (append (outState _ _ (Split.cjoin _ _ ρ' σ) β') (w, ()))
        (append (inState _ _ (Split.cjoin _ _ ρ' σ) β') (z, ())))))

/-- A compiled circuit meeting its specification realises the traced tensor. -/
theorem tracedCircuit_eq {Γ : Ctx} {n m : Nat} {a : Ty}
    (t : Term .q (Γ.map Ty.eraseBit ++ env n m) a.eraseBit) {v : Compiled _ a.eraseBit}
    (hv : v.Spec (sem (K := K) t)) (w : Fin v.s) (z : Fin v.r) (hw : w.val = 0) (hz : z.val = 0)
    (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) :
    tracedCircuit (K := K) v w z ρ ρ' β β' =
      csum (env n m) (fun σ => cwt _ σ *
        (sem t (Split.cjoin _ _ ρ σ) β * star (sem t (Split.cjoin _ _ ρ' σ) β'))) := by
  unfold tracedCircuit
  refine csum_congr fun σ => ?_
  rw [hv.2 _ _ w z hz, hv.2 _ _ w z hz, ite_true_of hw, ite_true_of hw]

/-- **T14 (unsimplified pipeline)**: `⟦M⟧_CPM` is the traced circuit of `compile (dilate M)`,
under the link-legality hypothesis of T6. -/
theorem adequacy_of_legal {Γ : Ctx} {a : Ty} (M : Term .c Γ a)
    (hL : linksLegal K (dilate M).body rfl) (w : Fin (compile (dilate M).body).s)
    (z : Fin (compile (dilate M).body).r) (hw : w.val = 0) (hz : z.val = 0)
    (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) :
    (cpm M ρ ρ' β β' : K) = tracedCircuit (compile (dilate M).body) w z ρ ρ' β β' := by
  rw [cpm_eq_dilate, tracedCircuit_eq _ (compile_spec_of_legal _ hL) w z hw hz]
  rfl

/-- **T14 (simplified pipeline)**: `⟦M⟧_CPM` is the traced circuit of
`compile (simplify (dilate M))`, under the link-legality hypothesis of T6. -/
theorem adequacy_simplify_of_legal {Γ : Ctx} {a : Ty} (budget : Nat) (M : Term .c Γ a)
    (hL : linksLegal K (simplify budget (dilate M).body) rfl)
    (w : Fin (compile (simplify budget (dilate M).body)).s)
    (z : Fin (compile (simplify budget (dilate M).body)).r) (hw : w.val = 0) (hz : z.val = 0)
    (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) :
    (cpm M ρ ρ' β β' : K) =
      tracedCircuit (compile (simplify budget (dilate M).body)) w z ρ ρ' β β' := by
  rw [cpm_eq_dilate, tracedCircuit_eq _ (compile_spec_of_legal _ hL) w z hw hz]
  unfold Dilated.tensor
  refine csum_congr fun σ => ?_
  rw [sem_simplify, sem_simplify]

/-- **T14, unconditional for first-order cuts** (unsimplified pipeline). -/
theorem adequacy_firstOrder {Γ : Ctx} {a : Ty} (M : Term .c Γ a)
    (h : firstOrderCuts (dilate M).body rfl) (w : Fin (compile (dilate M).body).s)
    (z : Fin (compile (dilate M).body).r) (hw : w.val = 0) (hz : z.val = 0)
    (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) :
    (cpm M ρ ρ' β β' : K) = tracedCircuit (compile (dilate M).body) w z ρ ρ' β β' :=
  adequacy_of_legal M (linksLegal_of_firstOrder K _ rfl h) w z hw hz ρ ρ' β β'

/-- **T14, unconditional for first-order cuts** (simplified pipeline). -/
theorem adequacy_simplify_firstOrder {Γ : Ctx} {a : Ty} (budget : Nat) (M : Term .c Γ a)
    (h : firstOrderCuts (simplify budget (dilate M).body) rfl)
    (w : Fin (compile (simplify budget (dilate M).body)).s)
    (z : Fin (compile (simplify budget (dilate M).body)).r) (hw : w.val = 0) (hz : z.val = 0)
    (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) :
    (cpm M ρ ρ' β β' : K) =
      tracedCircuit (compile (simplify budget (dilate M).body)) w z ρ ρ' β β' :=
  adequacy_simplify_of_legal budget M (linksLegal_of_firstOrder K _ rfl h) w z hw hz ρ ρ' β β'

/-! ## Deciding first-order cuts on concrete programs -/

/-- Decision procedure for `firstOrderCuts` (kernel-evaluable). -/
def firstOrderCutsB : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → Bool
  | _, _, _, .var _ _ => true
  | _, _, _, .unit => true
  | _, _, _, .gate _ => true
  | _, _, _, .inj .. => true
  | _, _, _, .cast .. => true
  | _, _, _, .exch _ t => firstOrderCutsB t
  | _, _, _, .lam t => firstOrderCutsB t
  | _, _, _, .awaitQ _ t => firstOrderCutsB t
  | _, _, _, .expose _ t => firstOrderCutsB t
  | _, _, _, .assocL t => firstOrderCutsB t
  | _, _, _, .assocR t => firstOrderCutsB t
  | _, _, _, .interch t => firstOrderCutsB t
  | _, _, _, .pair _ t u => firstOrderCutsB t && firstOrderCutsB u
  | _, _, _, .seq _ t u => firstOrderCutsB t && firstOrderCutsB u
  | _, _, _, .letUnit _ t u => firstOrderCutsB t && firstOrderCutsB u
  | _, _, _, .mux _ c t e => firstOrderCutsB c && firstOrderCutsB t && firstOrderCutsB e
  | _, _, _, .app (a := A) _ f x =>
    (A.ports false).isEmpty && firstOrderCutsB f && firstOrderCutsB x
  | _, _, _, .letPair (a := A) (b := B) _ M N =>
    (A.ports false ++ B.ports false).isEmpty && firstOrderCutsB M && firstOrderCutsB N
  | _, _, _, .letSeq (a := A) (b := B) _ _ M N₁ N₂ =>
    (A.ports false ++ B.ports false).isEmpty && firstOrderCutsB M && firstOrderCutsB N₁ &&
      firstOrderCutsB N₂
  | _, _, _, .embed .. => false
  | _, _, _, .meas => false
  | _, _, _, .bconst _ => false
  | _, _, _, .ket _ => false
  | _, _, _, .cif .. => false
  | _, _, _, .glob .. => false

theorem firstOrderCuts_of_B : {m : Mode} → {Γ : Ctx} → {a : Ty} → (t : Term m Γ a) →
    (h : m = .q) → firstOrderCutsB t = true → firstOrderCuts t h
  | _, _, _, .var _ _, rfl, _ => trivial
  | _, _, _, .unit, rfl, _ => trivial
  | _, _, _, .gate _, rfl, _ => trivial
  | _, _, _, .inj .., rfl, _ => trivial
  | _, _, _, .cast .., rfl, _ => trivial
  | _, _, _, .exch _ t, rfl, hb => firstOrderCuts_of_B t rfl hb
  | _, _, _, .lam t, rfl, hb => firstOrderCuts_of_B t rfl hb
  | _, _, _, .awaitQ _ t, rfl, hb => firstOrderCuts_of_B t rfl hb
  | _, _, _, .expose _ t, rfl, hb => firstOrderCuts_of_B t rfl hb
  | _, _, _, .assocL t, rfl, hb => firstOrderCuts_of_B t rfl hb
  | _, _, _, .assocR t, rfl, hb => firstOrderCuts_of_B t rfl hb
  | _, _, _, .interch t, rfl, hb => firstOrderCuts_of_B t rfl hb
  | _, _, _, .pair _ t u, rfl, hb => by
    simp only [firstOrderCutsB, Bool.and_eq_true] at hb
    exact ⟨firstOrderCuts_of_B t rfl hb.1, firstOrderCuts_of_B u rfl hb.2⟩
  | _, _, _, .seq _ t u, rfl, hb => by
    simp only [firstOrderCutsB, Bool.and_eq_true] at hb
    exact ⟨firstOrderCuts_of_B t rfl hb.1, firstOrderCuts_of_B u rfl hb.2⟩
  | _, _, _, .letUnit _ t u, rfl, hb => by
    simp only [firstOrderCutsB, Bool.and_eq_true] at hb
    exact ⟨firstOrderCuts_of_B t rfl hb.1, firstOrderCuts_of_B u rfl hb.2⟩
  | _, _, _, .mux _ c t e, rfl, hb => by
    simp only [firstOrderCutsB, Bool.and_eq_true] at hb
    exact ⟨firstOrderCuts_of_B c rfl hb.1.1, firstOrderCuts_of_B t rfl hb.1.2,
      firstOrderCuts_of_B e rfl hb.2⟩
  | _, _, _, .app _ f x, rfl, hb => by
    simp only [firstOrderCutsB, Bool.and_eq_true, List.isEmpty_iff] at hb
    exact ⟨hb.1.1, firstOrderCuts_of_B f rfl hb.1.2, firstOrderCuts_of_B x rfl hb.2⟩
  | _, _, _, .letPair _ M N, rfl, hb => by
    simp only [firstOrderCutsB, Bool.and_eq_true, List.isEmpty_iff] at hb
    exact ⟨hb.1.1, firstOrderCuts_of_B M rfl hb.1.2, firstOrderCuts_of_B N rfl hb.2⟩
  | _, _, _, .letSeq _ _ M N₁ N₂, rfl, hb => by
    simp only [firstOrderCutsB, Bool.and_eq_true, List.isEmpty_iff] at hb
    exact ⟨hb.1.1.1, firstOrderCuts_of_B M rfl hb.1.1.2, firstOrderCuts_of_B N₁ rfl hb.1.2,
      firstOrderCuts_of_B N₂ rfl hb.2⟩

end

end Qif
