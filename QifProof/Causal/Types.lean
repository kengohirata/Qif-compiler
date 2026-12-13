import QifProof.Causal.Algebra
import QifProof.Semantics.Simplify

/-!
# The causal objects of types (T9)

Every type `a` denotes a tight object `TObj a` on its port assignments `Asn a`: atoms are
first-order (trace-one states, the single test `δ`), and `⊗`, `◁`, `⊸` are `tensorObj`,
`seqObj`, `arrObj` transported along the assignment bijections
`Asn (a ⊗ b) ≅ Asn a × Asn b` and `Asn (a ⊸ b) ≅ Asn a × Asn b`.

* `AF a`, `CF Γ`: the finite index types of assignments of a type and of a context.
* `TObj_isFO`: first-order types are first-order objects (`δ` is their only test).
-/

namespace Qif
namespace Caus

open Basis (split append)

/-! ## Index types of assignments -/

theorem lsum_delta_flatMap {K : Type} [Lean.Grind.CommRing K] {α β : Type} {da : DecidableEq α}
    {db : DecidableEq β} {d : DecidableEq (α × β)} (la : List α) (lb : List β)
    (ha : ∀ (x₀ : α) (f : α → K), lsum la (fun x => @ite K (x = x₀) (da x x₀) (f x) 0) = f x₀)
    (hb : ∀ (x₀ : β) (f : β → K), lsum lb (fun x => @ite K (x = x₀) (db x x₀) (f x) 0) = f x₀)
    (x₀ : α × β) (f : α × β → K) :
    lsum (la.flatMap (fun a => lb.map (fun b => (a, b))))
      (fun x => @ite K (x = x₀) (d x x₀) (f x) 0) = f x₀ := by
  obtain ⟨a₀, b₀⟩ := x₀
  rw [lsum_flatMap]
  simp only [lsum_map]
  have h : ∀ a, lsum lb (fun b => @ite K ((a, b) = (a₀, b₀)) (d (a, b) (a₀, b₀)) (f (a, b)) 0) =
      @ite K (a = a₀) (da a a₀) (f (a, b₀)) 0 := by
    intro a
    by_cases ha' : a = a₀
    · subst ha'
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ← hb b₀ (fun b => f (a, b))]
      exact lsum_congr fun b _ => by
        by_cases hb' : b = b₀
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hb'])), ite_eq_left_of_eq_true _ _ (eq_true hb')]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun e => hb' (congrArg Prod.snd e)),
            ite_eq_right_of_eq_false _ _ (eq_false hb')]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha')]
      exact (lsum_congr fun b _ => ite_eq_right_of_eq_false _ _
        (eq_false fun e => ha' (congrArg Prod.fst e))).trans (lsum_zero _)
  exact (lsum_congr fun a _ => h a).trans (ha a₀ (fun a => f (a, b₀)))

/-- Assignments of a type. -/
@[reducible] def AF (a : Ty) : FT :=(FT.basis (a.ports true)).prod (FT.basis (a.ports false))

/-- All assignments of a context. -/
def cElems : (Γ : Ctx) → List (CAsn Γ)
  | [] => [()]
  | a :: Γ => (AF a).elems.flatMap (fun x => (cElems Γ).map (fun ρ => (x, ρ)))

theorem cDelta : (Γ : Ctx) → ∀ {K : Type} [Lean.Grind.CommRing K] (ρ₀ : CAsn Γ)
    (f : CAsn Γ → K), lsum (cElems Γ) (fun ρ => if ρ = ρ₀ then f ρ else 0) = f ρ₀
  | [], K, _, (), f => by
    show f () + 0 = f ()
    exact K_add_zero _
  | a :: Γ, _, _, ρ₀, f =>
    lsum_delta_flatMap (AF a).elems (cElems Γ) (fun x₀ g => (AF a).delta x₀ g)
      (fun x₀ g => cDelta Γ x₀ g) ρ₀ f

/-- Assignments of a context. -/
@[reducible] def CF (Γ : Ctx) : FT where
  T := CAsn Γ
  elems := cElems Γ
  deq := inferInstance
  delta := cDelta Γ

section
variable {K : Type} [Lean.Grind.CommRing K]

theorem AF_sum (a : Ty) (f : (AF a).T → K) : (AF a).sum f = asum a f := FT.sum_prod _ _ f

theorem CF_sum : (Γ : Ctx) → (f : (CF Γ).T → K) → (CF Γ).sum f = csum Γ f
  | [], f => K_add_zero (f ())
  | a :: Γ, f => by
    refine (lsum_flatMap (K := K) (AF a).elems
      (fun x => (cElems Γ).map (fun ρ => ((x, ρ) : CAsn (a :: Γ)))) f).trans ?_
    refine (lsum_congr fun x _ => lsum_map (cElems Γ) _ f).trans ?_
    show (AF a).sum (fun x => (CF Γ).sum (fun ρ => f (x, ρ))) =
      asum a (fun x => csum Γ (fun ρ => f (x, ρ)))
    rw [AF_sum]
    exact asum_congr fun x => CF_sum Γ _

end

/-! ## Assignment bijections of the connectives -/

/-- `Asn (a ⊗ b) → Asn a × Asn b` (also for `◁`). -/
def tsplit (a b : Ty) : Asn (.tensor a b) → Asn a × Asn b :=
  fun β => (((split β.1).1, (split β.2).1), ((split β.1).2, (split β.2).2))

def tjoin (a b : Ty) : Asn a × Asn b → Asn (.tensor a b) :=
  fun q => (append q.1.1 q.2.1, append q.1.2 q.2.2)

theorem tjoin_tsplit (a b : Ty) (β : Asn (.tensor a b)) : tjoin a b (tsplit a b β) = β :=
  Prod.ext (Basis.append_split (xs := a.ports true) (ys := b.ports true) β.1)
    (Basis.append_split (xs := a.ports false) (ys := b.ports false) β.2)

theorem tsplit_tjoin (a b : Ty) (q : Asn a × Asn b) : tsplit a b (tjoin a b q) = q := by
  obtain ⟨⟨p₁, n₁⟩, ⟨p₂, n₂⟩⟩ := q
  have h1 := Basis.split_append (xs := a.ports true) (ys := b.ports true) p₁ p₂
  have h2 := Basis.split_append (xs := a.ports false) (ys := b.ports false) n₁ n₂
  show (((split (append p₁ p₂)).1, (split (append n₁ n₂)).1),
    ((split (append p₁ p₂)).2, (split (append n₁ n₂)).2)) = _
  rw [h1, h2]

/-- `Asn (a ⊸ b) → Asn a × Asn b` (the domain's polarity flips). -/
def asplit (a b : Ty) : Asn (.arr a b) → Asn a × Asn b :=
  fun β => (((split β.2).1, (split β.1).1), ((split β.1).2, (split β.2).2))

def ajoin (a b : Ty) : Asn a × Asn b → Asn (.arr a b) :=
  fun q => (append q.1.2 q.2.1, append q.1.1 q.2.2)

theorem ajoin_asplit (a b : Ty) (β : Asn (.arr a b)) : ajoin a b (asplit a b β) = β :=
  Prod.ext (Basis.append_split (xs := a.ports false) (ys := b.ports true) β.1)
    (Basis.append_split (xs := a.ports true) (ys := b.ports false) β.2)

theorem asplit_ajoin (a b : Ty) (q : Asn a × Asn b) : asplit a b (ajoin a b q) = q := by
  obtain ⟨⟨p₁, n₁⟩, ⟨p₂, n₂⟩⟩ := q
  have h1 := Basis.split_append (xs := a.ports false) (ys := b.ports true) n₁ p₂
  have h2 := Basis.split_append (xs := a.ports true) (ys := b.ports false) p₁ n₂
  show (((split (append p₁ n₂)).1, (split (append n₁ p₂)).1),
    ((split (append n₁ p₂)).2, (split (append p₁ n₂)).2)) = _
  rw [h1, h2]

/-! ## The objects of types -/

section
variable {K : Type} [Lean.Grind.CommRing K]

/-- **The causal object of a type.** -/
def TObj : (a : Ty) → Obj K (AF a)
  | .one => atomObj (AF .one) ((), ())
  | .bit => atomObj (AF .bit) (((0 : Fin 2), ()), ())
  | .qudit _ h => atomObj (AF (.qudit _ h)) ((⟨0, h⟩, ()), ())
  | .tensor a b => (tensorObj (TObj a) (TObj b)).pull (tsplit a b) (tjoin a b)
      (tjoin_tsplit a b) (tsplit_tjoin a b)
  | .seq a b => (seqObj (TObj a) (TObj b)).pull (tsplit a b) (tjoin a b)
      (tjoin_tsplit a b) (tsplit_tjoin a b)
  | .arr a b => (arrObj (TObj a) (TObj b)).pull (asplit a b) (ajoin a b)
      (ajoin_asplit a b) (asplit_ajoin a b)

/-- States of a type. -/
abbrev St (a : Ty) (X : DT K (AF a)) : Prop := (TObj a).st X
/-- Tests of a type. -/
abbrev Te (a : Ty) (E : DT K (AF a)) : Prop := (TObj a).te E

theorem St_tensor (a b : Ty) (X : DT K (AF (.tensor a b))) :
    St (.tensor a b) X ↔
      (tensorObj (TObj a) (TObj b)).st (pullDT (A := AF (.tensor a b))
        (B := (AF a).prod (AF b)) (tjoin a b) X) := Iff.rfl
theorem Te_tensor (a b : Ty) (E : DT K (AF (.tensor a b))) :
    Te (.tensor a b) E ↔
      (tensorObj (TObj a) (TObj b)).te (pullDT (A := AF (.tensor a b))
        (B := (AF a).prod (AF b)) (tjoin a b) E) := Iff.rfl
theorem St_seq (a b : Ty) (X : DT K (AF (.seq a b))) :
    St (.seq a b) X ↔
      (seqObj (TObj a) (TObj b)).st (pullDT (A := AF (.seq a b))
        (B := (AF a).prod (AF b)) (tjoin a b) X) := Iff.rfl
theorem Te_seq (a b : Ty) (E : DT K (AF (.seq a b))) :
    Te (.seq a b) E ↔
      (seqObj (TObj a) (TObj b)).te (pullDT (A := AF (.seq a b))
        (B := (AF a).prod (AF b)) (tjoin a b) E) := Iff.rfl
theorem St_arr (a b : Ty) (X : DT K (AF (.arr a b))) :
    St (.arr a b) X ↔
      (arrObj (TObj a) (TObj b)).st (pullDT (A := AF (.arr a b))
        (B := (AF a).prod (AF b)) (ajoin a b) X) := Iff.rfl
theorem Te_arr (a b : Ty) (E : DT K (AF (.arr a b))) :
    Te (.arr a b) E ↔
      (arrObj (TObj a) (TObj b)).te (pullDT (A := AF (.arr a b))
        (B := (AF a).prod (AF b)) (ajoin a b) E) := Iff.rfl

/-- First-order types are first-order objects. -/
theorem TObj_isFO : (a : Ty) → a.fo = true → (TObj (K := K) a).IsFO
  | .one, _ => atomObj_isFO _ _
  | .bit, _ => atomObj_isFO _ _
  | .qudit _ _, _ => atomObj_isFO _ _
  | .tensor a b, h => by
    simp only [Ty.fo, Bool.and_eq_true] at h
    exact Obj.pull_isFO _ _ _ _ (tensorObj_isFO (TObj_isFO a h.1) (TObj_isFO b h.2))
  | .seq a b, h => by
    simp only [Ty.fo, Bool.and_eq_true] at h
    exact Obj.pull_isFO _ _ _ _ (seqObj_isFO (TObj_isFO a h.1) (TObj_isFO b h.2))
  | .arr _ _, h => by simp [Ty.fo] at h

end

end Caus
end Qif
