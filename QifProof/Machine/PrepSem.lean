import QifProof.Semantics.Pure
import Qif.Machine.Prep

/-!
# Semantics of the preparation pass (`docs/manual.md` §4, `Term.prep`)

`Term.prep` threads fresh qubit variables `t.zctx` after the context and replaces every
injection `inj k K` by the closure `λx. cast(z₁ ⊗ ⋯ ⊗ z_{K-k} ⊗ x)` over its assigned
variables.  With those variables initialised to `|0⟩` (`zeroAsn`), the prepared derivation has
the tensor of the source derivation (`sem_prep`): the zeros are adjoined in front, so the
big-endian flat index of the regrouped register is that of `x`.
-/

namespace Qif

namespace PrepSem

/-- The basis state `|0…0⟩` of wires of positive dimension. -/
def zeroB : (xs : Ports) → (∀ d ∈ xs, 0 < d) → Basis xs
  | [], _ => ()
  | d :: xs, h => (⟨0, h d (by simp)⟩, zeroB xs (fun d' hd' => h d' (by simp [hd'])))

theorem flat_zeroB : (xs : Ports) → (h : ∀ d ∈ xs, 0 < d) → Basis.flat (zeroB xs h) = 0
  | [], _ => rfl
  | d :: xs, h => by simp [zeroB, Basis.flat, flat_zeroB xs]

theorem flat_append : {xs ys : Ports} → (a : Basis xs) → (b : Basis ys) →
    Basis.flat (Basis.append a b) = Basis.flat a * ys.prod + Basis.flat b
  | [], _, (), b => by simp [Basis.flat]
  | d :: ds, ys, (i, a), b => by
    show (ds ++ ys).prod * i.val + Basis.flat (Basis.append a b) = _
    rw [flat_append a b, List.prod_append]
    simp only [Basis.flat]
    grind

end PrepSem

/-- The all-zero assignment of a context: every input port in `|0⟩` (only used for the fresh
qubit variables of the preparation pass, which are all of type `Q`). -/
def zeroAsn : (Γ : Ctx) → CAsn Γ
  | [] => ()
  | a :: Γ => ((PrepSem.zeroB _ (Ty.ports_pos a true), PrepSem.zeroB _ (Ty.ports_pos a false)),
      zeroAsn Γ)

theorem zeroAsn_append : (Γ₁ Γ₂ : Ctx) →
    zeroAsn (Γ₁ ++ Γ₂) = Split.join (Split.cat Γ₁ Γ₂) (zeroAsn Γ₁) (zeroAsn Γ₂)
  | [], Γ₂ => (Split.cat_nil_join Γ₂ () _).symm
  | a :: Γ₁, Γ₂ => by
    rw [Split.cat_cons_join]; exact Prod.ext rfl (zeroAsn_append Γ₁ Γ₂)

namespace PrepSem

/-- The zero assignment of one fresh qubit. -/
abbrev zQ : Asn Q := (zeroAsn [Q]).1

theorem flat_zQ_fst : Basis.flat zQ.1 = 0 := flat_zeroB _ (Ty.ports_pos Q true)
theorem flat_zQ_snd : Basis.flat zQ.2 = 0 := flat_zeroB _ (Ty.ports_pos Q false)

/-- The assignment of `z₁ ⊗ ⋯ ⊗ z_r ⊗ x` with every `zᵢ = |0⟩`. -/
def tupZ (k : Nat) : (r : Nat) → Asn (.qreg k) → Asn (tupTy r k)
  | 0, x => x
  | r + 1, x => (Basis.append zQ.1 (tupZ k r x).1, Basis.append zQ.2 (tupZ k r x).2)

theorem flat_tupZ_fst (k : Nat) : (r : Nat) → (x : Asn (.qreg k)) →
    Basis.flat (tupZ k r x).1 = Basis.flat x.1
  | 0, _ => rfl
  | r + 1, x => by
    show Basis.flat (Basis.append zQ.1 (tupZ k r x).1) = _
    rw [flat_append, flat_tupZ_fst k r x, flat_zQ_fst]; simp

theorem flat_tupZ_snd (k : Nat) : (r : Nat) → (x : Asn (.qreg k)) →
    Basis.flat (tupZ k r x).2 = 0
  | 0, _ => rfl
  | r + 1, x => by
    show Basis.flat (Basis.append zQ.2 (tupZ k r x).2) = _
    rw [flat_append, flat_tupZ_snd k r x, flat_zQ_snd]; simp

section
variable {K : Type} [Scalar K] [GateInterp K]

theorem sem_injTup (k : Nat) : (r : Nat) → (x : Asn (.qreg k)) → (α : Asn (tupTy r k)) →
    (sem (K := K) (injTup k r) (x, zeroAsn (List.replicate r Q)) α) =
      if α = tupZ k r x then 1 else 0
  | 0, x, α => rfl
  | r + 1, x, α => by
    show (sem (K := K) (Term.pair (Split.right (Split.left (Split.allRight (List.replicate r Q))))
      (.var Q rfl) (injTup k r)) (x, (zQ, zeroAsn (List.replicate r Q))) α) = _
    simp only [sem, Split.pl_right, Split.pl_left, Split.pr_right, Split.pr_left,
      Split.pr_allRight]
    rw [sem_injTup k r]
    have e : α = tupZ k (r + 1) x ↔
        (((Basis.split (xs := Q.ports true) α.1).1, (Basis.split (xs := Q.ports false) α.2).1) = zQ ∧
          ((Basis.split (xs := Q.ports true) α.1).2, (Basis.split (xs := Q.ports false) α.2).2) =
            tupZ k r x) := by
      constructor
      · rintro rfl; simp [tupZ]
      · rintro ⟨h1, h2⟩
        simp only [Prod.ext_iff] at h1 h2
        refine Prod.ext ?_ ?_
        · rw [← Basis.append_split (xs := Q.ports true) α.1, h1.1, h2.1]; rfl
        · rw [← Basis.append_split (xs := Q.ports false) α.2, h1.2, h2.2]; rfl
    by_cases h1 : ((Basis.split (xs := Q.ports true) α.1).1,
        (Basis.split (xs := Q.ports false) α.2).1) = zQ <;>
      by_cases h2 : ((Basis.split (xs := Q.ports true) α.1).2,
        (Basis.split (xs := Q.ports false) α.2).2) = tupZ k r x <;>
      simp [h1, h2, e]

omit [GateInterp K] in
theorem mul_ite_one (a : K) (p : Prop) [Decidable p] :
    a * (if p then 1 else 0) = if p then a else 0 := by
  by_cases hp : p <;> simp [hp]

theorem sem_injClosure (k N : Nat) (h : k ≤ N) (β : Asn (.arr (.qreg k) (.qreg N))) :
    (sem (K := K) (injClosure k N h) (zeroAsn (List.replicate (N - k) Q)) β) =
      sem (Term.inj k N h) () β := by
  have hpr : ∀ ρ : CAsn (Ty.qreg k :: List.replicate (N - k) Q),
      Split.pr (Split.cat [] (Ty.qreg k :: List.replicate (N - k) Q)) ρ = ρ :=
    fun ρ => Split.pr_allRight _ ρ
  have hz : Basis.flat (Basis.split (xs := (Ty.qreg k).ports true) β.2).2 = 0 := rfl
  simp only [injClosure, sem, hpr, sem_injTup, Basis.split_append, mul_ite_one, asum_ite_eq,
    flat_tupZ_fst, flat_tupZ_snd, hz, and_true]

end

/-- Transport of the zero block along an equality of preparation contexts. -/
theorem cast_join_zero {Δ Z Z' : Ctx} (hZ : Z' = Z) (h : Δ ++ Z' = Δ ++ Z) (δ : CAsn Δ) :
    CAsn.cast h.symm (Split.join (Split.cat Δ Z) δ (zeroAsn Z)) =
      Split.join (Split.cat Δ Z') δ (zeroAsn Z') := by
  subst hZ; rfl

end PrepSem

section
variable {K : Type} [Scalar K] [GateInterp K]

open PrepSem in
/-- **Semantics of the preparation pass.**  With its fresh variables initialised to `|0⟩`, the
prepared (injection-free) derivation has the tensor of the source derivation. -/
theorem sem_prep {Γ : Ctx} {A : Ty} (t : Term .q Γ A) (γ : CAsn Γ) (β : Asn A) :
    (sem (K := K) t.prep (Split.join (Split.cat Γ t.zctx) γ (zeroAsn t.zctx)) β) = sem t γ β := by
  suffices H : ∀ {m : Mode} {Γ : Ctx} {A : Ty} (t : Term m Γ A), m = .q →
      ∀ (γ : CAsn Γ) (β : Asn A),
        (sem (K := K) t.prep (Split.join (Split.cat Γ t.zctx) γ (zeroAsn t.zctx)) β) = sem t γ β
    from H t rfl γ β
  intro m Γ A t hm
  induction t with
  | var _ _ => intro γ β; rfl
  | unit => intro γ β; rfl
  | gate _ => intro γ β; rfl
  | cast _ _ _ _ _ => intro γ β; rfl
  | inj k N h =>
    intro γ β
    show sem (K := K) (injClosure k N h)
      (Split.join (Split.cat [] (List.replicate (N - k) Q)) γ (zeroAsn _)) β = _
    rw [Split.cat_nil_join]
    exact sem_injClosure k N h β
  | exch e t ih =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem, Exchange.appendRight_act]
    exact ih hm _ _
  | lam t ih =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    exact ih hm (_, γ) _
  | app s f x ihf ihx =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    rw [zeroAsn_append]
    simp only [Split.pl_append, Split.pr_append, Split.pl_join, Split.pr_join, ihf hm, ihx hm]
  | pair s t u iht ihu =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    rw [zeroAsn_append]
    simp only [Split.pl_append, Split.pr_append, Split.pl_join, Split.pr_join, iht hm, ihu hm]
  | letUnit s t u iht ihu =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    rw [zeroAsn_append]
    simp only [Split.pl_append, Split.pr_append, Split.pl_join, Split.pr_join, iht hm, ihu hm]
  | letPair s M N ihM ihN =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    rw [zeroAsn_append]
    simp only [Split.pl_append, Split.pr_append, Split.pl_join, Split.pr_join, ihM hm]
    refine asum_congr (fun α => ?_)
    congr 1
    exact ihN hm (_, (_, s.pr γ)) β
  | seq s t u iht ihu =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    rw [zeroAsn_append]
    simp only [Split.pl_append, Split.pr_append, Split.pl_join, Split.pr_join, iht rfl, ihu rfl]
  | letSeq s s' M N₁ N₂ ihM ih₁ ih₂ =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    rw [zeroAsn_append, zeroAsn_append]
    simp only [Split.pl_append, Split.pr_append, Split.pl_join, Split.pr_join, ihM rfl]
    refine asum_congr (fun α => ?_)
    congr 2
    · exact ih₁ rfl (_, s'.pl (s.pr γ)) _
    · exact ih₂ rfl (_, s'.pr (s.pr γ)) _
  | awaitQ _ t ih =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    exact ih rfl _ _
  | expose _ t ih =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    exact ih rfl _ _
  | assocL t ih =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    exact ih rfl _ _
  | assocR t ih =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    exact ih rfl _ _
  | interch t ih =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    exact ih rfl _ _
  | mux s c t e ihc iht ihe =>
    intro γ β
    dsimp only [Term.prep, Term.zctx]
    simp only [sem]
    rw [zeroAsn_append]
    simp only [Split.pl_append, Split.pr_append, Split.pl_join, Split.pr_join, ihc rfl, iht rfl,
      sem_castCtx]
    rw [cast_join_zero (Term.zctx_eq t e) (congrArg _ (Term.zctx_eq t e)), ihe rfl]
  | embed _ _ _ _ => cases hm
  | meas => cases hm
  | bconst _ => cases hm
  | ket _ => cases hm
  | cif _ _ _ _ _ _ _ _ => cases hm
  | glob _ _ _ => cases hm
  | cwhile _ _ _ _ => cases hm

end

end Qif
