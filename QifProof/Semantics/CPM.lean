import QifProof.Semantics.Pure
import Qif.Dilate

/-!
# CPM semantics of C-mode derivations `⟦M⟧_CPM`

A C-mode derivation `Γ ⊢_C a` denotes a **doubled** tensor, with one index per port of the
judgment on the ket side and one on the bra side:

`cpm t : CAsn Γ♯ → CAsn Γ♯ → Asn a♯ → Asn a♯ → K`.

Here `♯` (`Ty.eraseBit`) only renames the basis of `Bool` to that of a qubit (`false ↦ |0⟩`,
`true ↦ |1⟩`).  This is the compact-closed CPM construction, in which seq is tensor.  For
first-order `Γ` and `a` (no negative ports):

`cpm t ρ ρ' β β' = ⟨β| ⟦t⟧(|ρ⟩⟨ρ'|) |β'⟩`.

`cpm` is an independent specification: it never mentions the environment `α`/`ζ` of the
dilation.

* Structural rules and cuts: the doubled clauses of `sem`.  A cut contracts ket with ket and
  bra with bra.
* `embed t`: `⟦t⟧_Q ⊗ conj ⟦t⟧_Q`, i.e. `ρ ↦ U ρ U†`.
* `meas`: the dephasing `ρ ↦ Σ_b ⟨b|ρ|b⟩ |b⟩⟨b|`.
* `bconst b`, `ket b`: the basis state `|b⟩⟨b|`.
* `cif`: `Σ_b ⟨b|⟦c⟧|b⟩ · ⟦arm_b⟧`, the classical mixture.  Arm `0` (`false`) is the first.
* `glob _ body`: `⟦body⟧`.

`Dilated.tensor d` reads a dilation the same way.  It prepares every environment input `α` in
`|1⟩` (the weight `cwt`) and traces every environment sink `ζ` (the shared sum over `σ`).
-/

namespace Qif

open Basis (split append)

section
variable {K : Type} [Scalar K]

/-! ## The environment weight and the dilated tensor -/

/-- Weight of one environment variable: an input qubit is prepared in `|1⟩`. -/
def Ty.envW : (a : Ty) → Asn a → K
  | .qreg (_ + 1), x => if x.1.1.val = 1 then 1 else 0
  | _, _ => 1

/-- Weight of an assignment of a context (the product of the variables' weights). -/
def cwt : (Γ : Ctx) → CAsn Γ → K
  | [], _ => 1
  | a :: Γ, ρ => Ty.envW a ρ.1 * cwt Γ ρ.2

theorem cwt_join : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (ρ₁ : CAsn Γ₁) → (ρ₂ : CAsn Γ₂) →
    (cwt Γ (s.join ρ₁ ρ₂) : K) = cwt Γ₁ ρ₁ * cwt Γ₂ ρ₂
  | _, _, _, .nil, _, _ => by simp [cwt]
  | _, _, _, .left (a := a) s, ρ₁, ρ₂ => by
    simp only [Split.join_left, cwt, cwt_join s]; grind
  | _, _, _, .right (a := a) s, ρ₁, ρ₂ => by
    simp only [Split.join_right, cwt, cwt_join s]; grind

theorem cwt_cast {Γ Γ' : Ctx} (h : Γ = Γ') (ρ : CAsn Γ) : (cwt Γ' (CAsn.cast h ρ) : K) = cwt Γ ρ := by
  subst h; rfl

/-! ## Algebra of doubled sums -/

theorem star_asum (a : Ty) (f : Asn a → K) : star (asum a f) = asum a (fun x => star (f x)) := by
  simp only [asum, bsum_star]

theorem star_ite01 (p : Prop) [Decidable p] : star (if p then (1 : K) else 0) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem ite01_mul (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : K) else 0) * (if q then 1 else 0)) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem asum_mul_asum (a b : Ty) (f : Asn a → K) (g : Asn b → K) :
    asum a f * asum b g = asum a (fun x => asum b (fun y => f x * g y)) := by
  rw [asum_mul_right]
  exact asum_congr fun x => by rw [asum_mul_left]

theorem csum_mul_csum (Γ Δ : Ctx) (f : CAsn Γ → K) (g : CAsn Δ → K) :
    csum Γ f * csum Δ g = csum Γ (fun ρ => csum Δ (fun σ => f ρ * g σ)) := by
  rw [csum_mul_right]
  exact csum_congr fun x => by rw [csum_mul_left]

/-- Factorisation of a doubled cut over two disjoint environments. -/
theorem csum_cut {Γ₁ Γ₂ : Ctx} (T : Ty) (A A' : CAsn Γ₁ → Asn T → K) (B B' : CAsn Γ₂ → Asn T → K) :
    csum Γ₁ (fun σ₁ => csum Γ₂ (fun σ₂ => cwt Γ₁ σ₁ * cwt Γ₂ σ₂ *
      (asum T (fun α => A σ₁ α * B σ₂ α) * star (asum T (fun α' => A' σ₁ α' * B' σ₂ α'))))) =
    asum T (fun α => asum T (fun α' =>
      csum Γ₁ (fun σ₁ => cwt Γ₁ σ₁ * (A σ₁ α * star (A' σ₁ α'))) *
        csum Γ₂ (fun σ₂ => cwt Γ₂ σ₂ * (B σ₂ α * star (B' σ₂ α'))))) := by
  have lhs : ∀ σ₁ σ₂, cwt Γ₁ σ₁ * cwt Γ₂ σ₂ *
      (asum T (fun α => A σ₁ α * B σ₂ α) * star (asum T (fun α' => A' σ₁ α' * B' σ₂ α'))) =
      asum T (fun α => asum T (fun α' => (cwt Γ₁ σ₁ * (A σ₁ α * star (A' σ₁ α'))) *
        (cwt Γ₂ σ₂ * (B σ₂ α * star (B' σ₂ α'))))) := by
    intro σ₁ σ₂
    rw [star_asum, asum_mul_asum, asum_mul_left]
    refine asum_congr fun α => ?_
    rw [asum_mul_left]
    refine asum_congr fun α' => ?_
    rw [star_mul']
    grind
  rw [csum_congr fun σ₁ => csum_congr fun σ₂ => lhs σ₁ σ₂]
  rw [csum_congr fun σ₁ => csum_asum_comm T Γ₂ _]
  rw [csum_asum_comm]
  refine asum_congr fun α => ?_
  rw [csum_congr fun σ₁ => csum_asum_comm T Γ₂ _]
  rw [csum_asum_comm]
  refine asum_congr fun α' => ?_
  rw [csum_mul_csum]

/-- Factorisation of a doubled tensor product over two disjoint environments. -/
theorem csum_prod {Γ₁ Γ₂ : Ctx} (A A' : CAsn Γ₁ → K) (B B' : CAsn Γ₂ → K) :
    csum Γ₁ (fun σ₁ => csum Γ₂ (fun σ₂ => cwt Γ₁ σ₁ * cwt Γ₂ σ₂ *
      (A σ₁ * B σ₂ * star (A' σ₁ * B' σ₂)))) =
    csum Γ₁ (fun σ₁ => cwt Γ₁ σ₁ * (A σ₁ * star (A' σ₁))) *
      csum Γ₂ (fun σ₂ => cwt Γ₂ σ₂ * (B σ₂ * star (B' σ₂))) := by
  rw [csum_mul_csum]
  refine csum_congr fun σ₁ => csum_congr fun σ₂ => ?_
  rw [star_mul']
  grind

end

section
variable {K : Type} [Scalar K] [GateInterp K]

/-- The pure body of `embed`, transported to the erased context and type (both no-ops). -/
def embedSharp {Γ : Ctx} {a : Ty} (hΓ : Γ.all Ty.quantum = true) (ha : a.quantum = true)
    (t : Term .q Γ a) : Term .q (Γ.map Ty.eraseBit) a.eraseBit :=
  (Ty.eraseBit_of_quantum a ha).symm ▸ t.castCtx (Ctx.map_eraseBit_of_all Γ hΓ).symm

/-- The value of a qubit assignment. -/
def qval (x : Asn Q) : Fin 2 := x.1.1

/-- The input value of an assignment of `2 ⊸ 2`. -/
def measIn (β : Asn (.arr Q Q)) : Fin 2 :=
  (split (xs := Q.ports true) (ys := Q.ports false) β.2).1.1

/-- The output value of an assignment of `2 ⊸ 2`. -/
def measOut (β : Asn (.arr Q Q)) : Fin 2 :=
  (split (xs := Q.ports false) (ys := Q.ports true) β.1).2.1

/-- **The CPM semantics** `⟦t⟧_CPM` of a C-mode derivation (doubled tensor: ket, then bra). -/
def cpm : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a →
    CAsn (Γ.map Ty.eraseBit) → CAsn (Γ.map Ty.eraseBit) → Asn a.eraseBit → Asn a.eraseBit → K
  | _, _, _, .var _ _, ρ, ρ', β, β' => if β = ρ.1 ∧ β' = ρ'.1 then 1 else 0
  | _, _, _, .unit, _, _, _, _ => 1
  | _, _, _, .exch e t, ρ, ρ', β, β' =>
    cpm t ((e.map Ty.eraseBit).act ρ) ((e.map Ty.eraseBit).act ρ') β β'
  | _, _, _, .lam t, ρ, ρ', β, β' =>
    cpm t (((split β.2).1, (split β.1).1), ρ) (((split β'.2).1, (split β'.1).1), ρ')
      ((split β.1).2, (split β.2).2) ((split β'.1).2, (split β'.2).2)
  | _, _, _, .app (a := A) s f x, ρ, ρ', β, β' =>
    asum A.eraseBit (fun α => asum A.eraseBit (fun α' =>
      cpm f ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ')
          (append α.2 β.1, append α.1 β.2) (append α'.2 β'.1, append α'.1 β'.2) *
        cpm x ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ') α α'))
  | _, _, _, .pair s t u, ρ, ρ', β, β' =>
    cpm t ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ')
        ((split β.1).1, (split β.2).1) ((split β'.1).1, (split β'.2).1) *
      cpm u ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ')
        ((split β.1).2, (split β.2).2) ((split β'.1).2, (split β'.2).2)
  | _, _, _, .letUnit s t u, ρ, ρ', β, β' =>
    cpm t ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ') ((), ()) ((), ()) *
      cpm u ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ') β β'
  | _, _, _, .letPair (a := A) (b := B) s M N, ρ, ρ', β, β' =>
    asum (.tensor A.eraseBit B.eraseBit) (fun α => asum (.tensor A.eraseBit B.eraseBit) (fun α' =>
      cpm M ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ') α α' *
        cpm N (((split α.1).1, (split α.2).1), (((split α.1).2, (split α.2).2),
            (s.map Ty.eraseBit).pr ρ))
          (((split α'.1).1, (split α'.2).1), (((split α'.1).2, (split α'.2).2),
            (s.map Ty.eraseBit).pr ρ')) β β'))
  | _, _, _, .gate _, _, _, _, _ => 0
  | _, _, _, .inj .., _, _, _, _ => 0
  | _, _, _, .cast .., _, _, _, _ => 0
  | _, _, _, .seq .., _, _, _, _ => 0
  | _, _, _, .letSeq .., _, _, _, _ => 0
  | _, _, _, .awaitQ .., _, _, _, _ => 0
  | _, _, _, .expose .., _, _, _, _ => 0
  | _, _, _, .assocL _, _, _, _, _ => 0
  | _, _, _, .assocR _, _, _, _, _ => 0
  | _, _, _, .interch _, _, _, _, _ => 0
  | _, _, _, .mux .., _, _, _, _ => 0
  | _, _, _, .embed hΓ ha t, ρ, ρ', β, β' =>
    sem (embedSharp hΓ ha t) ρ β * star (sem (embedSharp hΓ ha t) ρ' β')
  | _, _, _, .meas, _, _, β, β' =>
    if measOut β = measIn β ∧ measOut β' = measIn β' ∧ measIn β = measIn β' then 1 else 0
  | _, _, _, .bconst b, _, _, β, β' =>
    if (qval β).val = b.toNat ∧ (qval β').val = b.toNat then 1 else 0
  | _, _, _, .ket b, _, _, β, β' =>
    if (qval β).val = b.toNat ∧ (qval β').val = b.toNat then 1 else 0
  | _, _, _, .cif _ s c t e, ρ, ρ', β, β' =>
    bsum [2] (fun b => cpm c ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ') (b, ()) (b, ()) *
      (if b.1 = 0 then cpm t ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ') β β'
        else cpm e ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ') β β'))
  | _, _, _, .glob _ body, ρ, ρ', β, β' => cpm body ρ ρ' β β'
  -- the one-layer (finite) view of a loop: conjugation by its opaque slot.  The loop's actual
  -- CP semantics, the least fixed point `Σ_r B ∘ D^r`, is `QifProof/While/GradedLoop.lean`.
  | _, _, _, .cwhile (X := X) i _ _, ρ, ρ', β, β' =>
    sem (Dilate.slotQ i X) ρ β * star (sem (Dilate.slotQ i X) ρ' β')

/-- The tensor of a dilation: environment inputs in `|1⟩`, environment sinks traced. -/
def Dilated.tensor {Γ : Ctx} {a : Ty} (d : Dilated Γ a) (ρ ρ' : CAsn (Γ.map Ty.eraseBit))
    (β β' : Asn a.eraseBit) : K :=
  csum (env d.nIn d.nOut) (fun σ => cwt _ σ *
    (sem d.body (Split.cjoin _ _ ρ σ) β * star (sem d.body (Split.cjoin _ _ ρ' σ) β')))

end

end Qif
