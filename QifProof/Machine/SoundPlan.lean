import QifProof.Machine.Spec

/-!
# Soundness of the plan rules: split, bind, read (`docs/seq-progress.tex` pp. 5–6, 9, 11)

Each rule body establishes the specification of its command (`Cmd.Spec`), assuming that the
replies of its subcalls meet theirs (`Prog.WP`):

* `splitRule_wp` — splitting (5) is semantically the identity: `W(T) = Σ_j W(L)(j) · W(R)(j)`;
  it commutes with `pre`, `post`, `keep` and `case` (the bypassed wires and the control pass
  through the middle list);
* `bindRule_wp` — binding (4) contracts the client kernel with the plan; the instruction lists
  of `pre`/`post` and the fixed relabellings of `keepBind`/`caseBind` are carried along;
* `readRule_wp` — readback (11) of every plan and every return leaf: wires are identities,
  pairs and sequence values are read componentwise, and every function value is read through
  `ap(f, quote_A)` and the boundary permutation (`SoundPlan.read_arrow`, using that the quote
  witness is the identity).

No gate is ever inspected or inverted: every amplitude is carried symbolically.
-/

namespace Qif
open Basis Circ

variable {K : Type} [Scalar K] [GateInterp K]

namespace SoundPlan

omit [GateInterp K] in
/-- Transport a bit-list sum along an equality of lengths. -/
theorem bitsum_len {m m' : Nat} (h : m = m') (F : List Bool → K) : bitsum m F = bitsum m' F := by
  subst h; rfl

omit [GateInterp K] in
/-- Split a bit-list sum along `a + b = m`. -/
theorem bitsum_app {a b m : Nat} (h : a + b = m) (F : List Bool → K) :
    bitsum m F = bitsum a (fun x => bitsum b (fun y => F (x ++ y))) := by
  subst h; exact bitsum_append a b F

end SoundPlan

open SoundPlan

/-- **Splitting is sound** (5). -/
theorem splitRule_wp {A B : Ty} {n e : Nat} (T : Plan (.seq A B) n e) :
    (splitRule T).WP (K := K) (Cmd.Spec (K := K) (.split T)) := by
  cases T with
  | ret v =>
    cases v with
    | seqv L R =>
      simp only [splitRule, Prog.WP, Cmd.Spec]
      intro i o αA αB hi ho
      simp only [Plan.W_cast]
      show bitsum _ (fun j => L.W i (Asn.fst (Asn.mk2 αA αB)) j * R.W j (Asn.snd (Asn.mk2 αA αB)) o) = _
      simp only [Asn.fst, Asn.snd, split_append]
      exact bitsum_len (mid_eq L R) _
  | pre P T =>
    simp only [splitRule, Prog.WP, Cmd.Spec]
    intro LR hLR i o αA αB hi ho
    show bitsum n (fun j' => Plan.W (K := K) T j' (Asn.mk2 αA αB) o * P.amp j' i) =
      bitsum (mid A n) (fun j => bitsum n (fun j' => LR.1.W j' αA j * P.amp j' i) * LR.2.W j αB o)
    rw [bitsum_congr (fun j' hj' => by rw [hLR j' o αA αB hj' ho, bitsum_mul_right])]
    rw [bitsum_comm]
    refine bitsum_congr (fun j _ => ?_)
    rw [bitsum_mul_right]
    exact bitsum_congr (fun j' _ => by grind)
  | post T P =>
    simp only [splitRule, Prog.WP, Cmd.Spec]
    intro LR hLR i o αA αB hi ho
    show bitsum e (fun j' => P.amp o j' * Plan.W (K := K) T i (Asn.mk2 αA αB) j') =
      bitsum (mid A n) (fun j => LR.1.W i αA j * bitsum e (fun j' => P.amp o j' * LR.2.W j αB j'))
    rw [bitsum_congr (fun j' hj' => by rw [hLR i j' αA αB hi hj', bitsum_mul_left])]
    rw [bitsum_comm]
    refine bitsum_congr (fun j _ => ?_)
    rw [bitsum_mul_left]
    exact bitsum_congr (fun j' _ => by grind)
  | @keep A₀ n₀ e₀ n' e' k T hn he =>
    simp only [splitRule, Prog.WP, Cmd.Spec]
    intro LR hLR i o αA αB hi ho
    have hs := T.seqOk rfl
    have hm : mid A n₀ + k = mid A n := by simp only [mid] at *; omega
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_split i (a := n₀) (b := k) (by omega)
    obtain ⟨c, b', rfl, hc, hb'⟩ := exists_split o (a := e₀) (b := k) (by omega)
    rw [Plan.W_keep T hn he ha hc (Asn.mk2 αA αB), bitsum_app hm]
    have key : ∀ x, x.length = mid A n₀ →
        bitsum k (fun y => (Plan.keep k LR.1 hn (by simp only [mid] at *; omega)).W (a ++ b) αA (x ++ y) *
          (Plan.keep k LR.2 (by simp only [mid] at *; omega) he).W (x ++ y) αB (c ++ b')) =
        (LR.1.W a αA x * if b = b' then LR.2.W x αB c else (0 : K)) := by
      intro x hx
      refine bitsum_delta (K := K) b hb (fun _ => LR.1.W a αA x * if b = b' then LR.2.W x αB c else (0 : K))
        _ (fun y hy => ?_)
      rw [Plan.W_keep _ _ _ ha hx, Plan.W_keep _ _ _ hx hc]
      by_cases e₁ : y = b
      · subst e₁; by_cases e₂ : y = b' <;> simp [e₂]
      · simp [e₁, Ne.symm e₁]
    refine Eq.trans ?_ (bitsum_congr key).symm
    by_cases e₂ : b = b'
    · simp only [e₂, ↓reduceIte]; rw [hLR a c αA αB ha hc]
    · simp [e₂]
  | @case A₀ n₀ e₀ n' e' T₀ T₁ hn he =>
    simp only [splitRule, Prog.WP, Cmd.Spec]
    intro LR₀ hLR₀ LR₁ hLR₁ i o αA αB hi ho
    have hs := T₀.seqOk rfl
    have hm : mid A n₀ + 1 = mid A n := by simp only [mid] at *; omega
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_split i (a := n₀) (b := 1) (by omega)
    obtain ⟨c, b', rfl, hc, hb'⟩ := exists_split o (a := e₀) (b := 1) (by omega)
    rw [Plan.W_case T₀ T₁ hn he ha hc (Asn.mk2 αA αB), bitsum_app hm]
    have key : ∀ x, x.length = mid A n₀ →
        bitsum 1 (fun y =>
          (Plan.case LR₀.1 LR₁.1 hn (by simp only [mid] at *; omega)).W (a ++ b) αA (x ++ y) *
          (Plan.case LR₀.2 LR₁.2 (by simp only [mid] at *; omega) he).W (x ++ y) αB (c ++ b')) =
        ((if b = [true] then LR₁.1.W a αA x else LR₀.1.W a αA x) *
          if b = b' then (if b = [true] then LR₁.2.W x αB c else LR₀.2.W x αB c) else (0 : K)) := by
      intro x hx
      refine bitsum_delta (K := K) b hb (fun _ =>
        (if b = [true] then LR₁.1.W a αA x else LR₀.1.W a αA x) *
          if b = b' then (if b = [true] then LR₁.2.W x αB c else LR₀.2.W x αB c) else (0 : K))
        _ (fun y hy => ?_)
      rw [Plan.W_case _ _ _ _ ha hx, Plan.W_case _ _ _ _ hx hc]
      by_cases e₁ : y = b
      · subst e₁; by_cases e₂ : y = b' <;> simp [e₂]
      · simp [e₁, Ne.symm e₁]
    refine Eq.trans ?_ (bitsum_congr key).symm
    by_cases e₂ : b = b'
    · subst e₂
      by_cases e₃ : b = [true]
      · simp only [e₃, ↓reduceIte]; rw [hLR₁ a c αA αB ha hc]
      · simp only [e₃, ↓reduceIte]; rw [hLR₀ a c αA αB ha hc]
    · simp [e₂]

/-- **Binding is sound** (4). -/
theorem bindRule_wp {A B : Ty} {n e d f : Nat} (T : Plan A n e) (κ : Client A B d f) :
    (bindRule T κ).WP (K := K) (Cmd.Spec (K := K) (.bind T κ)) := by
  cases T with
  | ret v =>
    simp only [bindRule, Prog.WP, Cmd.Spec]
    intro T' hT' i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
    rw [hT' i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄]; rfl
  | pre P T =>
    simp only [bindRule, Prog.WP, Cmd.Spec]
    intro T' hT' i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
    rw [W_pre_par P T' h₁ h₂]
    rw [bitsum_congr (fun j hj => by rw [hT' j i₂ o₁ o₂ β hj h₂ h₃ h₄, asum_mul_right])]
    rw [bitsum_asum_comm]
    refine asum_congr (fun α => ?_)
    show _ = bitsum n (fun j => Plan.W (K := K) T j α o₁ * P.amp j i₁) * κ.ker i₂ α β o₂
    rw [bitsum_mul_right]
    exact bitsum_congr (fun j _ => by grind)
  | post T P =>
    simp only [bindRule, Prog.WP, Cmd.Spec]
    intro T' hT' i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
    rw [W_post_par P T' _ β h₃ h₄]
    rw [bitsum_congr (fun j hj => by rw [hT' i₁ i₂ j o₂ β h₁ h₂ hj h₄, asum_mul_left])]
    rw [bitsum_asum_comm]
    refine asum_congr (fun α => ?_)
    show _ = bitsum e (fun j => Circ.amp (K := K) P o₁ j * T.W i₁ α j) * κ.ker i₂ α β o₂
    rw [bitsum_mul_right]
    exact bitsum_congr (fun j _ => by grind)
  | @keep A₀ n₀ e₀ n' e' k T hn he =>
    simp only [bindRule, Prog.WP, Cmd.Spec]
    intro T' hT' i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_split i₁ (a := n₀) (b := k) (by omega)
    obtain ⟨c, b', rfl, hc, hb'⟩ := exists_split o₁ (a := e₀) (b := k) (by omega)
    simp only [keepBind]
    rw [List.append_assoc a b i₂, W_pre_idswap _ _ ha hb h₂, List.append_assoc c b' o₂,
      W_post_idswap _ _ hc h₄ hb', ← List.append_assoc a i₂ b, ← List.append_assoc c o₂ b',
      Plan.W_keep T' _ _ (by simp; omega) (by simp; omega)]
    rw [asum_congr (fun α => by rw [Plan.W_keep T hn he ha hc])]
    by_cases e₂ : b = b'
    · simp only [e₂, ↓reduceIte]; exact hT' a i₂ c o₂ β ha h₂ hc h₄
    · simp [e₂]
  | @case A₀ n₀ e₀ n' e' T₀ T₁ hn he =>
    simp only [bindRule, Prog.WP, Cmd.Spec]
    intro T₀' hT₀ T₁' hT₁ i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_split i₁ (a := n₀) (b := 1) (by omega)
    obtain ⟨c, b', rfl, hc, hb'⟩ := exists_split o₁ (a := e₀) (b := 1) (by omega)
    simp only [caseBind]
    rw [List.append_assoc a b i₂, W_pre_idswap _ _ ha hb h₂, List.append_assoc c b' o₂,
      W_post_idswap _ _ hc h₄ hb', ← List.append_assoc a i₂ b, ← List.append_assoc c o₂ b',
      Plan.W_case T₀' T₁' _ _ (by simp; omega) (by simp; omega)]
    rw [asum_congr (fun α => by rw [Plan.W_case T₀ T₁ hn he ha hc])]
    by_cases e₂ : b = b'
    · subst e₂
      by_cases e₃ : b = [true]
      · simp only [e₃, ↓reduceIte]; exact hT₁ a i₂ c o₂ β ha h₂ hc h₄
      · simp only [e₃, ↓reduceIte]; exact hT₀ a i₂ c o₂ β ha h₂ hc h₄
    · simp [e₂]

namespace SoundPlan

/-- A list of length one is a singleton. -/
theorem len_one {l : List Bool} (h : l.length = 1) : ∃ x, l = [x] := by
  match l, h with
  | [x], _ => exact ⟨x, rfl⟩

/-- An assignment of `A ⊸ B` is recovered from its argument and result parts. -/
theorem arrMk_arg_res {A B : Ty} (φ : Asn (.arr A B)) : Asn.arrMk (Asn.arg φ) (Asn.res φ) = φ :=
  Prod.ext (append_split (xs := A.ports false) (ys := B.ports true) φ.1)
    (append_split (xs := A.ports true) (ys := B.ports false) φ.2)

/-- Reading a function value through `ap(f, quote_A)` (p. 9). -/
theorem read_arrow {A B : Ty} {n e : Nat} (f : Val (.arr A B) n e)
    (P : Plan B (A.pos + n) (A.neg + e)) (D : Circ (A.pos + n + B.neg))
    (hP : Cmd.Spec (K := K) (.ap f (Val.quote A)) P) (hD : Cmd.Spec (K := K) (.read P) D) :
    Cmd.Spec (K := K) (.read (.ret f)) (arrowRead f D) := by
  simp only [Cmd.Spec] at hP hD ⊢
  intro i o φ hi ho
  have hf : n + (A.pos + B.neg) = (A.neg + B.pos) + e := f.inv
  have e1 : bits φ.1 = bits (split (xs := A.ports false) (ys := B.ports true) φ.1).1 ++
      bits (split (xs := A.ports false) (ys := B.ports true) φ.1).2 := bits_split _
  have e2 : bits φ.2 = bits (split (xs := A.ports true) (ys := B.ports false) φ.2).1 ++
      bits (split (xs := A.ports true) (ys := B.ports false) φ.2).2 := bits_split _
  have hqA : (bits (split (xs := A.ports false) (ys := B.ports true) φ.1).1).length = A.neg :=
    bits_neg_length _
  have hpB : (bits (split (xs := A.ports false) (ys := B.ports true) φ.1).2).length = B.pos :=
    bits_pos_length _
  have hpA : (bits (split (xs := A.ports true) (ys := B.ports false) φ.2).1).length = A.pos :=
    bits_pos_length _
  have hqB : (bits (split (xs := A.ports true) (ys := B.ports false) φ.2).2).length = B.neg :=
    bits_neg_length _
  show Circ.amp (K := K) (k := n + (A.pos + B.neg)) (arrowRead f D) (bits φ.1 ++ o)
    (i ++ bits φ.2) = Val.W f i φ o
  rw [e1, e2, ← List.append_assoc i]
  simp only [arrowRead]
  rw [amp_seq]
  refine (IsPerm.sum_out' (IsPerm.par _ (IsPerm.swap n A.pos _ rfl) (IsPerm.id B.neg))
    (by simp only [List.length_append]; omega) _).trans ?_
  have hipA : (i ++ bits (split (xs := A.ports true) (ys := B.ports false) φ.2).1).length =
      n + A.pos := by simp only [List.length_append]; omega
  have hqp : (bits (split (xs := A.ports false) (ys := B.ports true) φ.1).1 ++
      bits (split (xs := A.ports false) (ys := B.ports true) φ.1).2).length = B.pos + A.neg := by
    simp only [List.length_append, hqA, hpB]; omega
  simp only [List.take_left' hipA, List.drop_left' hipA, List.drop_left' hi, List.take_left' hi]
  rw [amp_seq]
  refine (IsPerm.sum_in (IsPerm.par _ (IsPerm.swap B.pos A.neg _ rfl) (IsPerm.id e))
    (by simp only [List.length_append]; omega) _).trans ?_
  simp only [List.take_left' hqp, List.drop_left' hqp, List.drop_left' hqA, List.take_left' hqA,
    amp_cast]
  rw [List.append_assoc, hD _ _ (Asn.res φ) (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega),
    hP _ _ _ _ _ hpA hi hqA ho]
  rw [asum_congr (g := fun α => if bits α.1 = bits (Asn.arg φ).1 ∧ bits α.2 = bits (Asn.arg φ).2
      then f.W i (Asn.arrMk α (Asn.res φ)) o else 0) (fun α => ?_)]
  · rw [asum_bits_ite (Asn.arg φ), arrMk_arg_res]
  · rw [Val.W_quote A hpA hqA]
    by_cases hc : bits α.1 = bits (split (xs := A.ports true) (ys := B.ports false) φ.2).1 ∧
        bits α.2 = bits (split (xs := A.ports false) (ys := B.ports true) φ.1).1
    · simp only [hc, and_self, ↓reduceIte]; simp
    · simp only [hc, ↓reduceIte]; simp

/-- Reading a pair. -/
theorem read_pair {A B : Ty} {n₁ e₁ n₂ e₂ n e : Nat} (v₁ : Val A n₁ e₁) (v₂ : Val B n₂ e₂)
    (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e) (D₁ : Circ (n₁ + A.neg)) (D₂ : Circ (n₂ + B.neg))
    (h₁ : Cmd.Spec (K := K) (.read (.ret v₁)) D₁) (h₂ : Cmd.Spec (K := K) (.read (.ret v₂)) D₂) :
    Cmd.Spec (K := K) (.read (.ret (.pair v₁ v₂ hn he))) (pairRead v₁ v₂ hn D₁ D₂) := by
  simp only [Cmd.Spec] at h₁ h₂ ⊢
  intro i o α hi ho
  have hv₁ := v₁.inv
  have hv₂ := v₂.inv
  obtain ⟨i₁, i₂, rfl, hi₁, hi₂⟩ := exists_split i (a := n₁) (b := n₂) (by omega)
  obtain ⟨o₁, o₂, rfl, ho₁, ho₂⟩ := exists_split o (a := e₁) (b := e₂) (by omega)
  have e1 : bits α.1 = bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 ++
      bits (split (xs := A.ports true) (ys := B.ports true) α.1).2 := bits_split _
  have e2 : bits α.2 = bits (split (xs := A.ports false) (ys := B.ports false) α.2).1 ++
      bits (split (xs := A.ports false) (ys := B.ports false) α.2).2 := bits_split _
  have hp₁ : (bits (split (xs := A.ports true) (ys := B.ports true) α.1).1).length = A.pos :=
    bits_pos_length _
  have hp₂ : (bits (split (xs := A.ports true) (ys := B.ports true) α.1).2).length = B.pos :=
    bits_pos_length _
  have hq₁ : (bits (split (xs := A.ports false) (ys := B.ports false) α.2).1).length = A.neg :=
    bits_neg_length _
  have hq₂ : (bits (split (xs := A.ports false) (ys := B.ports false) α.2).2).length = B.neg :=
    bits_neg_length _
  show Circ.amp (K := K) (k := n + (A.neg + B.neg)) (pairRead v₁ v₂ hn D₁ D₂) (bits α.1 ++ (o₁ ++ o₂))
    ((i₁ ++ i₂) ++ bits α.2) = Val.W (.pair v₁ v₂ hn he) (i₁ ++ i₂) α (o₁ ++ o₂)
  rw [e1, e2]
  simp only [pairRead]
  rw [amp_seq]
  rw [show (i₁ ++ i₂) ++ (bits (split (xs := A.ports false) (ys := B.ports false) α.2).1 ++
      bits (split (xs := A.ports false) (ys := B.ports false) α.2).2) =
      i₁ ++ ((i₂ ++ bits (split (xs := A.ports false) (ys := B.ports false) α.2).1) ++
      bits (split (xs := A.ports false) (ys := B.ports false) α.2).2) by simp]
  refine (IsPerm.sum_out' (IsPerm.par _ (IsPerm.id n₁)
    (IsPerm.par rfl (IsPerm.swap n₂ A.neg _ rfl) (IsPerm.id B.neg)))
    (by simp only [List.length_append]; omega) _).trans ?_
  have hiq : (i₂ ++ bits (split (xs := A.ports false) (ys := B.ports false) α.2).1).length =
      n₂ + A.neg := by simp only [List.length_append]; omega
  simp only [List.take_left' hi₁, List.drop_left' hi₁, List.take_left' hiq, List.drop_left' hiq,
    List.take_left' hi₂, List.drop_left' hi₂]
  rw [amp_seq]
  rw [show bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 ++
      bits (split (xs := A.ports true) (ys := B.ports true) α.1).2 ++ (o₁ ++ o₂) =
      bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 ++
      ((bits (split (xs := A.ports true) (ys := B.ports true) α.1).2 ++ o₁) ++ o₂) by simp]
  refine (IsPerm.sum_in (IsPerm.par _ (IsPerm.id A.pos)
    (IsPerm.par rfl (IsPerm.swap e₁ B.pos _ rfl) (IsPerm.id e₂)))
    (by simp only [List.length_append]; omega) _).trans ?_
  have hpo : (bits (split (xs := A.ports true) (ys := B.ports true) α.1).2 ++ o₁).length =
      e₁ + B.pos := by simp only [List.length_append]; omega
  simp only [List.take_left' hp₁, List.drop_left' hp₁, List.take_left' hpo, List.drop_left' hpo,
    List.take_left' hp₂, List.drop_left' hp₂]
  rw [show bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 ++
      (o₁ ++ bits (split (xs := A.ports true) (ys := B.ports true) α.1).2 ++ o₂) =
      (bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 ++ o₁) ++
      (bits (split (xs := A.ports true) (ys := B.ports true) α.1).2 ++ o₂) by simp,
    show i₁ ++ (bits (split (xs := A.ports false) (ys := B.ports false) α.2).1 ++ i₂ ++
      bits (split (xs := A.ports false) (ys := B.ports false) α.2).2) =
      (i₁ ++ bits (split (xs := A.ports false) (ys := B.ports false) α.2).1) ++
      (i₂ ++ bits (split (xs := A.ports false) (ys := B.ports false) α.2).2) by simp]
  rw [amp_par_append _ _ _ (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)]
  rw [h₁ i₁ o₁ (Asn.fst α) hi₁ ho₁, h₂ i₂ o₂ (Asn.snd α) hi₂ ho₂]
  show _ = Val.W v₁ ((i₁ ++ i₂).take n₁) (Asn.fst α) ((o₁ ++ o₂).take e₁) *
    Val.W v₂ ((i₁ ++ i₂).drop n₁) (Asn.snd α) ((o₁ ++ o₂).drop e₁)
  rw [List.take_left' hi₁, List.take_left' ho₁, List.drop_left' hi₁, List.drop_left' ho₁]
  rfl


/-- Reading a sequence value: `read_A(L)` then `read_B(R)`. -/
theorem read_seq {A B : Ty} {n m e : Nat} (L : Plan A n m) (R : Plan B m e)
    (DL : Circ (n + A.neg)) (DR : Circ (m + B.neg))
    (hL : Cmd.Spec (K := K) (.read L) DL) (hR : Cmd.Spec (K := K) (.read R) DR) :
    Cmd.Spec (K := K) (.read (.ret (.seqv L R))) (seqRead L DL DR) := by
  simp only [Cmd.Spec] at hL hR ⊢
  intro i o α hi ho
  have hl := L.inv
  have e1 : bits α.1 = bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 ++
      bits (split (xs := A.ports true) (ys := B.ports true) α.1).2 := bits_split _
  have e2 : bits α.2 = bits (split (xs := A.ports false) (ys := B.ports false) α.2).1 ++
      bits (split (xs := A.ports false) (ys := B.ports false) α.2).2 := bits_split _
  have hp₁ : (bits (split (xs := A.ports true) (ys := B.ports true) α.1).1).length = A.pos :=
    bits_pos_length _
  have hq₁ : (bits (split (xs := A.ports false) (ys := B.ports false) α.2).1).length = A.neg :=
    bits_neg_length _
  have hq₂ : (bits (split (xs := A.ports false) (ys := B.ports false) α.2).2).length = B.neg :=
    bits_neg_length _
  show Circ.amp (K := K) (k := n + (A.neg + B.neg)) (seqRead L DL DR) (bits α.1 ++ o)
    (i ++ bits α.2) = bitsum m (fun j => L.W i (Asn.fst α) j * R.W j (Asn.snd α) o)
  rw [e1, e2]
  simp only [seqRead]
  rw [amp_seq, bitsum_app (a := A.pos + m) (b := B.neg) (by omega), bitsum_append, bitsum_comm]
  refine bitsum_congr (fun j hj => ?_)
  refine bitsum_delta (K := K) (bits (split (xs := A.ports true) (ys := B.ports true) α.1).1) hp₁
    (fun _ => L.W i (Asn.fst α) j * R.W j (Asn.snd α) o) _ (fun w hw => ?_)
  refine bitsum_delta (K := K) (bits (split (xs := A.ports false) (ys := B.ports false) α.2).2) hq₂
    (fun _ => if w = bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 then
      L.W i (Asn.fst α) j * R.W j (Asn.snd α) o else 0) _ (fun q hq => ?_)
  have f1 : ∀ h : A.pos + (m + B.neg) = n + (A.neg + B.neg), (Circ.par (.id A.pos) DR h).amp
      ((bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 ++
        bits (split (xs := A.ports true) (ys := B.ports true) α.1).2) ++ o) ((w ++ j) ++ q) =
      (if bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 = w then 1 else 0) *
        (DR.amp (bits (split (xs := A.ports true) (ys := B.ports true) α.1).2 ++ o) (j ++ q) : K) := by
    intro h
    rw [List.append_assoc (bits _), List.append_assoc w, amp_par_append _ _ _ hp₁ hw, amp_id]
  have f2 : ∀ h : (n + A.neg) + B.neg = n + (A.neg + B.neg), (Circ.par DL (.id B.neg) h).amp ((w ++ j) ++ q)
      (i ++ (bits (split (xs := A.ports false) (ys := B.ports false) α.2).1 ++
        bits (split (xs := A.ports false) (ys := B.ports false) α.2).2)) =
      (DL.amp (w ++ j) (i ++ bits (split (xs := A.ports false) (ys := B.ports false) α.2).1) : K) *
        (if q = bits (split (xs := A.ports false) (ys := B.ports false) α.2).2 then 1 else 0) := by
    intro h
    rw [← List.append_assoc i, amp_par_append _ _ _ (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega), amp_id]
  rw [f1, f2]
  by_cases h₁ : q = bits (split (xs := A.ports false) (ys := B.ports false) α.2).2
  · by_cases h₂ : w = bits (split (xs := A.ports true) (ys := B.ports true) α.1).1
    · subst h₁ h₂
      have hL' : (DL.amp (bits (split (xs := A.ports true) (ys := B.ports true) α.1).1 ++ j)
          (i ++ bits (split (xs := A.ports false) (ys := B.ports false) α.2).1) : K) =
          L.W i (Asn.fst α) j := hL i j (Asn.fst α) hi hj
      have hR' : (DR.amp (bits (split (xs := A.ports true) (ys := B.ports true) α.1).2 ++ o)
          (j ++ bits (split (xs := A.ports false) (ys := B.ports false) α.2).2) : K) =
          R.W j (Asn.snd α) o := hR j o (Asn.snd α) hj ho
      rw [hL', hR']; simp; grind
    · simp [h₂, Ne.symm h₂]
  · simp [h₁]

/-- Reading a return leaf. -/
theorem readRet_wp {A : Ty} {n e : Nat} (v : Val A n e) :
    (readRet v).WP (K := K) (Cmd.Spec (K := K) (.read (.ret v))) := by
  cases v with
  | unit =>
    simp only [readRet, Prog.WP, Cmd.Spec]
    intro i o α hi ho
    rw [eq_nil_of_len hi, eq_nil_of_len ho, bits_nil_of α.1 rfl, bits_nil_of α.2 rfl]
    simp [amp_id, Plan.W_ret, Val.W]
  | bitw =>
    simp only [readRet, Prog.WP, Cmd.Spec]
    intro i o α hi ho
    rw [eq_nil_of_len ho, bits_nil_of α.2 rfl]
    simp [amp_id, Plan.W_ret, Val.W]
  | wire k =>
    simp only [readRet, Prog.WP, Cmd.Spec]
    intro i o α hi ho
    rw [eq_nil_of_len ho, bits_nil_of α.2 (by simp [Ty.ports])]
    simp [amp_id, Plan.W_ret, Val.W]
  | pair v₁ v₂ hn he =>
    simp only [readRet, Prog.WP]
    intro D₁ h₁ D₂ h₂
    exact read_pair v₁ v₂ hn he D₁ D₂ h₁ h₂
  | seqv L R =>
    simp only [readRet, Prog.WP]
    intro DL hL DR hR
    exact read_seq L R DL DR hL hR
  | lam t h ρ =>
    simp only [readRet, Prog.WP]
    intro P hP D hD
    exact read_arrow _ P D hP hD
  | prim g =>
    simp only [readRet, Prog.WP]
    intro P hP D hD
    exact read_arrow _ P D hP hD
  | castv a b h ha hb =>
    simp only [readRet, Prog.WP]
    intro P hP D hD
    exact read_arrow _ P D hP hD
  | exposed hF f he =>
    simp only [readRet, Prog.WP]
    intro P hP D hD
    exact read_arrow _ P D hP hD
  | formal A B =>
    simp only [readRet, Prog.WP]
    intro P hP D hD
    exact read_arrow _ P D hP hD

end SoundPlan

/-- **Readback is sound** (11): the list read from a plan is its witness, read as a map. -/
theorem readRule_wp {A : Ty} {n e : Nat} (T : Plan A n e) :
    (readRule T).WP (K := K) (Cmd.Spec (K := K) (.read T)) := by
  cases T with
  | ret v => exact SoundPlan.readRet_wp v
  | pre P T =>
    simp only [readRule, Prog.WP, Cmd.Spec]
    intro D hD i o α hi ho
    change Circ (n + A.neg) at D
    rw [amp_seq, bitsum_append]
    show _ = bitsum n (fun j => Plan.W (K := K) T j α o * P.amp j i)
    refine bitsum_congr (fun z hz => ?_)
    refine bitsum_delta (K := K) (bits α.2) (bits_neg_length _) (fun _ => T.W z α o * P.amp z i) _
      (fun q hq => ?_)
    rw [amp_par_append _ _ _ hz hi, amp_id]
    by_cases h : q = bits α.2
    · subst h; rw [hD z o α hz ho]; simp
    · simp [h]
  | post T P =>
    simp only [readRule, Prog.WP, Cmd.Spec]
    intro D hD i o α hi ho
    change Circ (n + A.neg) at D
    have hT := T.inv
    rw [amp_seq, SoundPlan.bitsum_app (a := A.pos) (b := e) (by omega), bitsum_comm]
    show _ = bitsum e (fun j => Circ.amp (K := K) P o j * T.W i α j)
    refine bitsum_congr (fun z hz => ?_)
    refine bitsum_delta (K := K) (bits α.1) (bits_pos_length _) (fun _ => P.amp o z * T.W i α z) _
      (fun w hw => ?_)
    rw [amp_par_append _ _ _ (bits_pos_length _) hw, amp_id]
    by_cases h : w = bits α.1
    · subst h; rw [hD i z α hi hz]; simp
    · simp [h, Ne.symm h]
  | @keep A₀ n₀ e₀ n' e' k T hn he =>
    simp only [readRule, Prog.WP, Cmd.Spec]
    intro D hD i o α hi ho
    change Circ (n₀ + A.neg) at D
    have hT := T.inv
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_split i (a := n₀) (b := k) (by omega)
    obtain ⟨c, b', rfl, hc, hb'⟩ := exists_split o (a := e₀) (b := k) (by omega)
    rw [Plan.W_keep T hn he ha hc, amp_seq, List.append_assoc a b]
    refine (IsPerm.sum_out' (IsPerm.par _ (IsPerm.id n₀) (IsPerm.swap k A.neg _ rfl))
      (by simp only [List.length_append, bits_neg_length]; omega) _).trans ?_
    simp only [List.take_left' ha, List.drop_left' ha, List.drop_left' hb, List.take_left' hb]
    rw [← List.append_assoc a, ← List.append_assoc (bits α.1)]
    rw [amp_par_append _ _ _ (by simp only [List.length_append, bits_pos_length]; omega)
      (by simp only [List.length_append, bits_neg_length]; omega), hD a c α ha hc, amp_id]
    by_cases h : b = b'
    · subst h; simp
    · simp [h, Ne.symm h]
  | @case A₀ n₀ e₀ n' e' T₀ T₁ hn he =>
    simp only [readRule, Prog.WP, Cmd.Spec]
    intro D₀ hD₀ D₁ hD₁ i o α hi ho
    change Circ (n₀ + A.neg) at D₀ D₁
    have hT := T₀.inv
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_split i (a := n₀) (b := 1) (by omega)
    obtain ⟨c, b', rfl, hc, hb'⟩ := exists_split o (a := e₀) (b := 1) (by omega)
    obtain ⟨x, rfl⟩ := SoundPlan.len_one hb
    obtain ⟨x', rfl⟩ := SoundPlan.len_one hb'
    rw [Plan.W_case T₀ T₁ hn he ha hc, amp_seq, List.append_assoc a [x]]
    refine (IsPerm.sum_out' (IsPerm.par _ (IsPerm.id n₀) (IsPerm.swap 1 A.neg _ rfl))
      (by simp only [List.length_append, bits_neg_length, List.length_singleton]; omega) _).trans ?_
    simp only [List.take_left' ha, List.drop_left' ha, List.drop_left' hb, List.take_left' hb]
    rw [← List.append_assoc a, ← List.append_assoc (bits α.1)]
    rw [amp_ctrl_append _ _ _ (by simp only [List.length_append, bits_pos_length]; omega)
      (by simp only [List.length_append, bits_neg_length]; omega), hD₀ a c α ha hc,
      hD₁ a c α ha hc]
    cases x <;> cases x' <;> simp

end Qif
