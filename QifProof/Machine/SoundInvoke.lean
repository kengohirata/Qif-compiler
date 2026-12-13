import QifProof.Machine.Spec

/-!
# Soundness of the invoke rule (`docs/operational-semantics.tex` §4)

`invokeRule κ v` hands a received value `v : V_A(n, e)` to a client `κ : Client A B d f`.
The main result `invokeRule_wp` states that, as soon as every subcall reply meets its
specification (`Prog.WP`), the final plan has the witness

  `T'.W (i₁ ++ i₂) β (o₁ ++ o₂) = Σ_α v.W i₁ α o₁ · κ.ker i₂ α β o₂`,

i.e. the client kernel contracted with the witness of `v`.  The proof is one lemma per client
(`Qif.SoundInvoke.invoke_*`): application (argument/function), pairing (left/right), the three
let-forms, `await`, `expose`, the two reassociations, the interchange law and the choice `mux`.

Assignments of `A ◁ B` / `A ⊗ B` live on `Basis (Ty.ports …)`, which only unfolds to an
appended port list at default transparency; the component equations are therefore stated with
`Prod.ext` on the clean `Basis` lemmas (`split_assoc_fst`, `split_mid_ff`, …) and then rewritten.
-/

namespace Qif
open Basis Circ

namespace SoundInvoke
section
variable {K : Type} [Scalar K]

theorem mul_ite0 (a b : K) (p : Prop) [Decidable p] :
    a * (if p then b else 0) = if p then a * b else 0 := by
  by_cases h : p <;> simp [h]

theorem ite0_mul (a b : K) (p : Prop) [Decidable p] :
    (if p then b else 0) * a = if p then b * a else 0 := by
  by_cases h : p <;> simp [h]

theorem split_unassoc_fst {xs ys zs : Ports} (x : Basis (xs ++ (ys ++ zs))) :
    (split (unassoc x)).1 = append (split x).1 (split (split x).2).1 := by simp [Basis.unassoc]

theorem split_unassoc_snd {xs ys zs : Ports} (x : Basis (xs ++ (ys ++ zs))) :
    (split (unassoc x)).2 = (split (split x).2).2 := by simp [Basis.unassoc]

theorem split_assoc_fst {xs ys zs : Ports} (x : Basis ((xs ++ ys) ++ zs)) :
    (split (assoc x)).1 = (split (split x).1).1 := by simp [Basis.assoc]

theorem split_assoc_snd {xs ys zs : Ports} (x : Basis ((xs ++ ys) ++ zs)) :
    (split (assoc x)).2 = append (split (split x).1).2 (split x).2 := by simp [Basis.assoc]

theorem split_mid_fst {ws xs ys zs : Ports} (x : Basis ((ws ++ xs) ++ (ys ++ zs))) :
    (split (Basis.mid x)).1 = append (split (split x).1).1 (split (split x).2).1 := by
  simp [Basis.mid]

theorem split_mid_snd {ws xs ys zs : Ports} (x : Basis ((ws ++ xs) ++ (ys ++ zs))) :
    (split (Basis.mid x)).2 = append (split (split x).1).2 (split (split x).2).2 := by
  simp [Basis.mid]

theorem split_mid_ff {ws xs ys zs : Ports} (x : Basis ((ws ++ xs) ++ (ys ++ zs))) :
    (split (split (Basis.mid x)).1).1 = (split (split x).1).1 := by simp [Basis.mid]

theorem split_mid_fs {ws xs ys zs : Ports} (x : Basis ((ws ++ xs) ++ (ys ++ zs))) :
    (split (split (Basis.mid x)).1).2 = (split (split x).2).1 := by simp [Basis.mid]

theorem split_mid_sf {ws xs ys zs : Ports} (x : Basis ((ws ++ xs) ++ (ys ++ zs))) :
    (split (split (Basis.mid x)).2).1 = (split (split x).1).2 := by simp [Basis.mid]

theorem split_mid_ss {ws xs ys zs : Ports} (x : Basis ((ws ++ xs) ++ (ys ++ zs))) :
    (split (split (Basis.mid x)).2).2 = (split (split x).2).2 := by simp [Basis.mid]

theorem bitsum_cast {a b : Nat} (h : a = b) (F : List Bool → K) : bitsum a F = bitsum b F := by
  subst h; rfl

/-- Reindexing a sum over the assignments of `A ⊗ B` / `A ◁ B`. -/
theorem asum_pair (A B : Ty)
    (F : Basis (A.ports true ++ B.ports true) × Basis (A.ports false ++ B.ports false) → K) :
    bsum (A.ports true ++ B.ports true) (fun p => bsum (A.ports false ++ B.ports false)
      (fun q => F (p, q))) = asum A (fun a => asum B (fun b => F (Asn.mk2 a b))) := by
  rw [bsum_append]
  unfold asum
  apply bsum_congr; intro p₁
  simp only [bsum_append (A.ports false)]
  rw [bsum_comm]

theorem asum_tensor (A B : Ty) (F : Asn (.tensor A B) → K) :
    asum (.tensor A B) F = asum A (fun a => asum B (fun b => F (Asn.mk2 a b))) :=
  asum_pair A B F

theorem asum_seq (A B : Ty) (F : Asn (.seq A B) → K) :
    asum (.seq A B) F = asum A (fun a => asum B (fun b => F (Asn.mk2 a b))) :=
  asum_pair A B F

theorem asum_arr (A B : Ty) (F : Asn (.arr A B) → K) :
    asum (.arr A B) F = asum A (fun α => asum B (fun β => F (Asn.arrMk α β))) := by
  show bsum (A.ports false ++ B.ports true) (fun p => bsum (A.ports true ++ B.ports false)
    (fun q => F (p, q))) = _
  rw [bsum_append]
  unfold asum
  simp only [bsum_append (A.ports true)]
  refine (bsum_congr fun a => bsum_comm _ _ _).trans ?_
  exact bsum_comm _ _ _

end

section
variable {K : Type} [Scalar K] [GateInterp K]

theorem W_swapIO {B : Ty} {n d e f : Nat} (T : Plan B (d + n) (f + e)) {i₁ i₂ o₁ o₂ : List Bool}
    (h₁ : i₁.length = n) (h₂ : i₂.length = d) (h₃ : o₁.length = e) (h₄ : o₂.length = f)
    (β : Asn B) : ((T.swapIO).W (i₁ ++ i₂) β (o₁ ++ o₂) : K) = T.W (i₂ ++ i₁) β (o₂ ++ o₁) := by
  unfold Plan.swapIO
  rw [W_pre_swap _ _ h₁ h₂, W_post_swap _ _ h₄ h₃, Plan.W_cast]

theorem invoke_appArg {A B : Ty} {n e d f : Nat} (g : Val (.arr A B) d f) (v : Val A n e) :
    (invokeRule (.appArg g) v).WP (K := K) (Cmd.Spec (K := K) (.invoke (.appArg g) v)) := by
  intro T hT
  simp only [Prog.WP, Cmd.Spec] at hT ⊢
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  exact hT i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄

theorem invoke_appFun {A B : Ty} {n e d f : Nat} (Tx : Plan A d f) (v : Val (.arr A B) n e) :
    (invokeRule (.appFun Tx) v).WP (K := K) (Cmd.Spec (K := K) (.invoke (.appFun Tx) v)) := by
  intro T hT
  simp only [Prog.WP, Cmd.Spec] at hT ⊢
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  rw [W_swapIO T h₁ h₂ h₃ h₄, hT _ _ _ _ β h₂ h₁ h₄ h₃, asum_arr]
  apply asum_congr; intro α
  simp only [Client.ker, Asn.res, Asn.arg, Asn.arrMk, split_append, mul_ite0, asum_ite_eq]
  grind

theorem invoke_pairL {A B : Ty} {n e d f : Nat} (U : Plan B d f) (v : Val A n e) :
    (invokeRule (.pairL U) v).WP (K := K) (Cmd.Spec (K := K) (.invoke (.pairL U) v)) := by
  intro T hT
  simp only [Prog.WP, Cmd.Spec] at hT ⊢
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  rw [W_swapIO T h₁ h₂ h₃ h₄, hT _ _ _ _ β h₂ h₁ h₄ h₃]
  simp only [Client.ker, mul_ite0, asum_ite_eq']
  grind

theorem invoke_pairR {A B : Ty} {n e d f : Nat} (v₁ : Val A d f) (v : Val B n e) :
    (invokeRule (.pairR v₁) v).WP (K := K) (Cmd.Spec (K := K) (.invoke (.pairR v₁) v)) := by
  simp only [invokeRule, Prog.WP, Cmd.Spec]
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  rw [W_swapIO _ h₁ h₂ h₃ h₄, Plan.W_ret]
  simp only [Val.W, List.take_left' h₂, List.drop_left' h₂, List.take_left' h₄,
    List.drop_left' h₄, Client.ker, mul_ite0, asum_ite_eq']
  grind

theorem invoke_letUnit {Γ : Ctx} {C : Ty} {n e d f : Nat} (N : Term .q Γ C) (hN : N.injFree = true)
    (ρ : Env Γ d f) (v : Val .one n e) :
    (invokeRule (.letUnit N hN ρ) v).WP (K := K) (Cmd.Spec (K := K) (.invoke (.letUnit N hN ρ) v)) := by
  cases v
  intro T hT
  change Plan C d f at T
  simp only [Prog.WP, Cmd.Spec] at hT ⊢
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  rw [eq_nil_of_len h₁, eq_nil_of_len h₃, Plan.W_cast]
  simp only [List.nil_append, hT i₂ o₂ β h₂ h₄, asum, Ty.ports, bsum_nil, Val.W, Client.ker]
  simp

theorem invoke_letPair {Γ : Ctx} {A B C : Ty} {n e d f : Nat} (N : Term .q (A :: B :: Γ) C)
    (hN : N.injFree = true) (ρ : Env Γ d f) (v : Val (.tensor A B) n e) :
    (invokeRule (.letPair N hN ρ) v).WP (K := K)
      (Cmd.Spec (K := K) (.invoke (.letPair N hN ρ) v)) := by
  cases v with
  | pair v₁ v₂ hn he =>
  rename_i n₁ e₁ n₂ e₂
  intro T hT
  change Plan C (n + d) (e + f) at T
  simp only [Prog.WP, Cmd.Spec] at hT ⊢
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  obtain ⟨x₁, x₂, rfl, hx₁, hx₂⟩ := exists_split i₁ (a := n₁) (b := n₂) (by omega)
  obtain ⟨y₁, y₂, rfl, hy₁, hy₂⟩ := exists_split o₁ (a := e₁) (b := e₂) (by omega)
  rw [hT _ _ β (by simp; omega) (by simp; omega), asum_tensor]
  simp only [csum]
  apply asum_congr; intro a; apply asum_congr; intro b
  simp only [Env.W, Val.W, Client.ker, List.append_assoc, List.take_left' hx₁, List.drop_left' hx₁,
    List.take_left' hy₁, List.drop_left' hy₁, List.take_left' hx₂, List.drop_left' hx₂,
    List.take_left' hy₂, List.drop_left' hy₂, csum_mul_left]
  simp only [Asn.fst, Asn.snd, Basis.split_append]
  apply csum_congr; intro δ
  grind

theorem invoke_letSeq {A B C D : Ty} {n e d₁ f₁ d₂ f₂ : Nat} (κ : Client A C d₁ f₁)
    (η : Client B D d₂ f₂) (v : Val (.seq A B) n e) :
    (invokeRule (.letSeq κ η) v).WP (K := K) (Cmd.Spec (K := K) (.invoke (.letSeq κ η) v)) := by
  cases v with
  | seqv L R =>
  rename_i m
  intro TL hTL TR hTR
  change Plan C (n + d₁) (m + f₁) at TL
  change Plan D (m + d₂) (e + f₂) at TR
  simp only [Prog.WP, Cmd.Spec] at hTL hTR ⊢
  intro i₁ i₂ o₁ o₂ γ h₁ h₂ h₃ h₄
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split i₂ (a := d₁) (b := d₂) (by omega)
  obtain ⟨c, c', rfl, hc, hc'⟩ := exists_split o₂ (a := f₁) (b := f₂) (by omega)
  rw [Plan.W_ret]
  unfold letSeqVal
  simp only [Val.W]
  rw [bitsum_cast (show m + f₁ + d₂ = m + (d₂ + f₁) by omega)]
  simp only [bitsum_append]
  refine Eq.trans (b := bitsum m (fun x =>
    TL.W (i₁ ++ a) (Asn.fst γ) (x ++ c) * TR.W (x ++ b) (Asn.snd γ) (o₁ ++ c'))) ?_ ?_
  · refine bitsum_congr (fun x hx => ?_)
    refine bitsum_delta (K := K) b hb
      (fun y => TL.W (i₁ ++ a) (Asn.fst γ) (x ++ c) * TR.W (x ++ y) (Asn.snd γ) (o₁ ++ c')) _
      (fun y hy => ?_)
    by_cases ey : y = b
    · subst ey
      simp only [ite_true]
      refine bitsum_delta (K := K) c hc
        (fun z => TL.W (i₁ ++ a) (Asn.fst γ) (x ++ z) * TR.W (x ++ y) (Asn.snd γ) (o₁ ++ c')) _
        (fun z hz => ?_)
      rw [W_post_idswap _ _ hx hz hy, W_post_idswap _ _ h₃ hc' hc]
      rw [← List.append_assoc i₁, ← List.append_assoc x z, ← List.append_assoc x y,
        ← List.append_assoc o₁ c',
        Plan.W_keep TL _ _ (by simp; omega) (by simp; omega),
        Plan.W_keep TR _ _ (by simp; omega) (by simp; omega)]
      by_cases ez : z = c
      · subst ez; simp
      · simp [ez]
    · simp only [ey, ite_false]
      refine bitsum_eq_zero (fun z hz => ?_)
      rw [W_post_idswap _ _ hx hz hy, W_post_idswap _ _ h₃ hc' hc]
      rw [← List.append_assoc i₁, ← List.append_assoc x z, Plan.W_keep TL _ _ (by simp; omega)
        (by simp; omega)]
      simp [Ne.symm ey]
  refine (bitsum_congr (fun x hx => by
    rw [hTL _ _ _ _ _ h₁ ha hx hc, hTR _ _ _ _ _ hx hb h₃ hc'])).trans ?_
  rw [asum_seq]
  simp only [Client.ker, List.take_left' ha, List.drop_left' ha, List.take_left' hc,
    List.drop_left' hc, Asn.fst, Asn.snd, Basis.split_append, Prod.eta]
  simp only [asum_mul_right, asum_mul_left, bitsum_mul_right, bitsum_asum_comm]
  rw [asum_comm]
  apply asum_congr; intro αA; apply asum_congr; intro αB; apply bitsum_congr; intro x _
  grind

theorem W_pre_seq {B : Ty} {k e : Nat} (D P : Circ k) {f g : List Bool → List Bool}
    (hP : IsPerm (K := K) P f g) (T : Plan B k e) (i : List Bool) (β : Asn B) (o : List Bool) :
    ((Plan.pre (.seq D P) T).W i β o : K) = bitsum k (fun w => T.W (f w) β o * D.amp w i) := by
  show bitsum k (fun z => Plan.W (K := K) T z β o * (Circ.seq D P).amp z i) = _
  simp only [amp_seq, bitsum_mul_left]
  rw [bitsum_comm]
  apply bitsum_congr; intro w hw
  rw [show (bitsum k fun z => Plan.W (K := K) T z β o * (P.amp z w * D.amp w i)) =
      bitsum k (fun z => (T.W z β o * D.amp w i) * P.amp z w) from
    bitsum_congr (fun _ _ => by grind)]
  exact hP.sum_out' hw (fun z => T.W z β o * D.amp w i)

omit [GateInterp K] in
theorem bitsum_pos (A : Ty) (h0 : A.neg = 0) (G : List Bool → K) :
    bitsum A.pos G = asum A (fun α => G (bits α.1)) := by
  rw [asum_bits A (fun p _ => G p)]
  exact bitsum_congr (fun p _ => by rw [bitsum_cast h0]; rfl)

theorem invoke_await {A B : Ty} {n e : Nat} (hA : A.fo = true) (v : Val (.seq A B) n e) :
    (invokeRule (.await hA) v).WP (K := K) (Cmd.Spec (K := K) (.invoke (.await hA) v)) := by
  cases v with
  | seqv L R =>
  rename_i m
  intro D hD T hT
  change Circ (n + A.neg) at D
  change Plan (.tensor A B) (m + A.pos) (e + A.neg) at T
  simp only [Prog.WP, Cmd.Spec] at hD hT ⊢
  intro i₁ i₂ o₁ o₂ γ h₁ h₂ h₃ h₄
  rw [eq_nil_of_len h₂, eq_nil_of_len h₄]
  have h₀ := Ty.neg_of_fo A hA
  have hL := L.inv
  have hb2 : ∀ α : Asn A, bits α.2 = [] := fun α => bits_nil_of α.2 (by rw [len_ports]; exact h₀)
  unfold awaitPlan
  rw [W_pre_seq _ _ (IsPerm.swap A.pos m _ _), bitsum_cast (show n + 0 = A.pos + m by omega),
    bitsum_append, bitsum_pos A h₀]
  simp only [Plan.W_cast, amp_cast, Client.ker, mul_ite0, Lean.Grind.Semiring.mul_one, asum_ite_eq,
    Val.W]
  refine Eq.trans (asum_congr (fun α => ?_))
    (asum_bits_ite (Asn.fst γ) (fun α => bitsum m (fun y => L.W i₁ α y * R.W y (Asn.snd γ) o₁)))
  refine (bitsum_congr (g := fun y => if bits α.1 = bits (Asn.fst γ).1 ∧ bits α.2 = bits (Asn.fst γ).2
    then L.W i₁ α y * R.W y (Asn.snd γ) o₁ else 0) (fun y hy => ?_)).trans ?_
  · have hp : (bits α.1).length = A.pos := bits_pos_length _
    rw [List.drop_left' hp, List.take_left' hp,
      hT y (bits α.1) o₁ [] γ hy hp h₃ (by simp [h₀])]
    have hq : ([] : List Bool) = bits α.2 := (hb2 α).symm
    conv => lhs; rw [List.append_nil i₁, ← List.append_nil i₁, hq, hD i₁ y α h₁ hy]
    simp only [Client.ker, mul_ite0, asum_ite_eq']
    rw [Val.W_quote A hp (bits_neg_length _)]
    rw [hb2 α, hb2 (Asn.fst γ)]
    by_cases hc : bits (Asn.fst γ).1 = bits α.1
    · simp [hc]; grind
    · simp [hc, Ne.symm hc]
  · by_cases hc : bits α.1 = bits (Asn.fst γ).1 ∧ bits α.2 = bits (Asn.fst γ).2
    · simp only [hc]; simp
    · simp only [hc]; simp

theorem invoke_expose {X A F : Ty} {n e : Nat} (hF : F.fo = true) (v : Val (.arr X (.seq A F)) n e) :
    (invokeRule (.expose hF) v).WP (K := K) (Cmd.Spec (K := K) (.invoke (.expose hF) v)) := by
  simp only [invokeRule, Prog.WP, Cmd.Spec]
  intro i₁ i₂ o₁ o₂ γ h₁ h₂ h₃ h₄
  rw [eq_nil_of_len h₂, eq_nil_of_len h₄, List.append_nil, List.append_nil, Plan.W_ret]
  have h₀ := Ty.neg_of_fo F hF
  have hb2 : ∀ b : Basis (F.ports false), bits b = [] := fun b => bits_nil_of b (by rw [len_ports]; exact h₀)
  have hd : o₁.drop F.neg = o₁ := by rw [h₀]; rfl
  have ht : o₁.take F.neg = [] := by rw [h₀]; rfl
  simp only [Client.ker, mul_ite0, Lean.Grind.Semiring.mul_one, asum_ite_eq]
  unfold exposeVal
  simp only [Val.W]
  rw [bitsum_append]
  refine bitsum_delta (K := K) o₁ h₃ (fun x => v.W i₁ (assoc γ.1, assoc γ.2) x) _ (fun x hx => ?_)
  refine (bitsum_congr (g := fun y => if x = o₁ then (if y = bits (Asn.snd γ).1 then
      v.W i₁ (assoc γ.1, assoc γ.2) x else 0) else 0) (fun y hy => ?_)).trans ?_
  · rw [W_pre_swap _ _ (show x.length = e + 0 from hx) hy]
    simp only [Plan.W, List.drop_left' hy, List.take_left' hy, hd, ht]
    rw [Val.W_quote F hy (by rw [h₀]; rfl)]
    by_cases ex : x = o₁
    · subst ex
      by_cases ey : y = bits (Asn.snd γ).1
      · subst ey
        have hx' : x.length = e + 0 := hx
        simp only [hb2, and_self, ite_true, Lean.Grind.Semiring.mul_one, Val.W, List.drop_left' hx',
          List.take_left' hx']
        refine (asum_congr (fun φ => ?_)).trans ((asum_bits_ite (Asn.snd γ)
          (fun φ => v.W i₁ (assoc (append (Asn.fst γ).1 φ.1), assoc (append (Asn.fst γ).2 φ.2)) x)).trans
          ?_)
        · simp only [hb2, and_true]
        · have e1 : append (split γ.1).1 (split γ.1).2 = γ.1 := Basis.append_split _
          have e2 : append (split γ.2).1 (split γ.2).2 = γ.2 := Basis.append_split _
          exact congrArg (fun p => v.W i₁ p x) (Prod.ext (congrArg assoc e1) (congrArg assoc e2))
      · simp [Ne.symm ey, ey]
    · simp [ex]
  · by_cases ex : x = o₁
    · subst ex; simp only [ite_true]
      exact bitsum_ite_eq _ (bits_pos_length (A := F) _) _
    · simp [ex]

theorem invoke_assocL {A B C : Ty} {n e : Nat} (v : Val (.seq (.seq A B) C) n e) :
    (invokeRule .assocL v).WP (K := K) (Cmd.Spec (K := K) (.invoke .assocL v)) := by
  cases v with
  | seqv P T =>
  rename_i m
  intro LR hLR
  change Plan A n (mid A n) × Plan B (mid A n) m at LR
  simp only [Prog.WP, Cmd.Spec] at hLR ⊢
  intro i₁ i₂ o₁ o₂ γ h₁ h₂ h₃ h₄
  rw [eq_nil_of_len h₂, eq_nil_of_len h₄, List.append_nil, List.append_nil, Plan.W_ret]
  simp only [Client.ker, mul_ite0, Lean.Grind.Semiring.mul_one, asum_ite_eq, Val.W, Plan.W]
  have eA : (Asn.fst ((unassoc γ.1, unassoc γ.2) : Asn (.seq (.seq A B) C)) : Asn (.seq A B)) =
      Asn.mk2 ((split γ.1).1, (split γ.2).1) ((split (split γ.1).2).1, (split (split γ.2).2).1) := by
    exact Prod.ext (split_unassoc_fst γ.1) (split_unassoc_fst γ.2)
  have eC : (Asn.snd ((unassoc γ.1, unassoc γ.2) : Asn (.seq (.seq A B) C)) : Asn C) =
      ((split (split γ.1).2).2, (split (split γ.2).2).2) := by
    exact Prod.ext (split_unassoc_snd γ.1) (split_unassoc_snd γ.2)
  rw [eA, eC]
  refine Eq.trans ?_ (bitsum_congr (fun k hk => by
    rw [hLR i₁ k ((split γ.1).1, (split γ.2).1) ((split (split γ.1).2).1, (split (split γ.2).2).1)
      h₁ hk])).symm
  simp only [bitsum_mul_left, bitsum_mul_right]
  rw [bitsum_comm]
  refine bitsum_congr (fun k _ => bitsum_congr (fun j _ => ?_))
  simp only [Asn.fst, Asn.snd]
  grind

theorem invoke_assocR {A B C : Ty} {n e : Nat} (v : Val (.seq A (.seq B C)) n e) :
    (invokeRule .assocR v).WP (K := K) (Cmd.Spec (K := K) (.invoke .assocR v)) := by
  cases v with
  | seqv L P =>
  rename_i m
  intro RT hRT
  change Plan B m (mid B m) × Plan C (mid B m) e at RT
  simp only [Prog.WP, Cmd.Spec] at hRT ⊢
  intro i₁ i₂ o₁ o₂ γ h₁ h₂ h₃ h₄
  rw [eq_nil_of_len h₂, eq_nil_of_len h₄, List.append_nil, List.append_nil, Plan.W_ret]
  simp only [Client.ker, mul_ite0, Lean.Grind.Semiring.mul_one, asum_ite_eq, Val.W, Plan.W]
  have eA : (Asn.fst ((assoc γ.1, assoc γ.2) : Asn (.seq A (.seq B C))) : Asn A) =
      ((split (split γ.1).1).1, (split (split γ.2).1).1) :=
    Prod.ext (split_assoc_fst γ.1) (split_assoc_fst γ.2)
  have eB : (Asn.snd ((assoc γ.1, assoc γ.2) : Asn (.seq A (.seq B C))) : Asn (.seq B C)) =
      Asn.mk2 ((split (split γ.1).1).2, (split (split γ.2).1).2) ((split γ.1).2, (split γ.2).2) :=
    Prod.ext (split_assoc_snd γ.1) (split_assoc_snd γ.2)
  rw [eA, eB]
  refine Eq.trans ?_ (bitsum_congr (fun j hj => by
    rw [hRT j o₁ ((split (split γ.1).1).2, (split (split γ.2).1).2) ((split γ.1).2, (split γ.2).2)
      hj h₃])).symm
  simp only [bitsum_mul_left, bitsum_mul_right]
  rw [bitsum_comm]
  refine bitsum_congr (fun k _ => bitsum_congr (fun j _ => ?_))
  simp only [Asn.fst, Asn.snd]
  grind

theorem invoke_interch {A B C D : Ty} {n e : Nat} (v : Val (.tensor (.seq A C) (.seq B D)) n e) :
    (invokeRule .interch v).WP (K := K) (Cmd.Spec (K := K) (.invoke .interch v)) := by
  cases v with
  | pair v₁ v₂ hn he =>
  cases v₁ with
  | seqv L R =>
  cases v₂ with
  | seqv M N =>
  rename_i n₁ e₁ n₂ e₂ m₁ m₂
  intro LM hLM RN hRN
  change Plan (.tensor A B) (n₁ + n₂) (m₁ + m₂) at LM
  change Plan (.tensor C D) (m₁ + m₂) (e₁ + e₂) at RN
  simp only [Prog.WP, Cmd.Spec] at hLM hRN ⊢
  intro i₁ i₂ o₁ o₂ γ h₁ h₂ h₃ h₄
  rw [eq_nil_of_len h₂, eq_nil_of_len h₄, List.append_nil, List.append_nil, Plan.W_ret]
  simp only [Client.ker, mul_ite0, Lean.Grind.Semiring.mul_one, asum_ite_eq, Val.W, Plan.W_cast]
  have e1 : (Asn.fst (Asn.fst ((Basis.mid γ.1, Basis.mid γ.2) :
      Asn (.tensor (.seq A C) (.seq B D)))) : Asn A) =
      ((split (split γ.1).1).1, (split (split γ.2).1).1) :=
    Prod.ext (split_mid_ff γ.1) (split_mid_ff γ.2)
  have e2 : (Asn.snd (Asn.fst ((Basis.mid γ.1, Basis.mid γ.2) :
      Asn (.tensor (.seq A C) (.seq B D)))) : Asn C) =
      ((split (split γ.1).2).1, (split (split γ.2).2).1) :=
    Prod.ext (split_mid_fs γ.1) (split_mid_fs γ.2)
  have e3 : (Asn.fst (Asn.snd ((Basis.mid γ.1, Basis.mid γ.2) :
      Asn (.tensor (.seq A C) (.seq B D)))) : Asn B) =
      ((split (split γ.1).1).2, (split (split γ.2).1).2) :=
    Prod.ext (split_mid_sf γ.1) (split_mid_sf γ.2)
  have e4 : (Asn.snd (Asn.snd ((Basis.mid γ.1, Basis.mid γ.2) :
      Asn (.tensor (.seq A C) (.seq B D)))) : Asn D) =
      ((split (split γ.1).2).2, (split (split γ.2).2).2) :=
    Prod.ext (split_mid_ss γ.1) (split_mid_ss γ.2)
  rw [e1, e2, e3, e4]
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split i₁ (a := n₁) (b := n₂) (by omega)
  obtain ⟨c, c', rfl, hc, hc'⟩ := exists_split o₁ (a := e₁) (b := e₂) (by omega)
  rw [List.take_left' ha, List.drop_left' ha, List.take_left' hc, List.drop_left' hc, bitsum_append]
  refine (bitsum_congr (K := K) (fun j₁ hj₁ => bitsum_congr (K := K) (fun j₂ hj₂ => by
    rw [hLM a b j₁ j₂ _ ha hb hj₁ hj₂, hRN j₁ j₂ c c' _ hj₁ hj₂ hc hc']))).trans ?_
  simp only [Client.ker, mul_ite0, asum_ite_eq', bitsum_mul_left, bitsum_mul_right]
  rw [bitsum_comm m₂ m₁]
  refine bitsum_congr (K := K) (fun j₁ _ => bitsum_congr (K := K) (fun j₂ _ => ?_))
  simp only [Asn.fst, Asn.snd]
  grind


theorem invoke_mux {A : Ty} {n e d f : Nat} (T₀ T₁ : Plan A d f) (v : Val Q n e) :
    (invokeRule (.mux T₀ T₁) v).WP (K := K) (Cmd.Spec (K := K) (.invoke (.mux T₀ T₁) v)) := by
  cases v with
  | wire k =>
  simp only [invokeRule, Prog.WP, Cmd.Spec]
  intro i₁ i₂ o₁ o₂ γ h₁ h₂ h₃ h₄
  rw [eq_nil_of_len h₃, List.nil_append]
  have hb2 : ∀ b : Basis (Q.ports false), bits b = [] := fun b => bits_nil_of b (by rw [len_ports]; rfl)
  unfold muxPlan
  rw [W_pre_swap _ _ h₁ h₂, Plan.W_ret]
  simp only [Val.W, Client.ker]
  refine Eq.trans (b := (if bits (Asn.snd γ : Asn Q).1 = i₁ then
      (if bits (Asn.snd γ : Asn Q).1 = [true] then T₁.W i₂ (Asn.fst γ) o₂
        else T₀.W i₂ (Asn.fst γ) o₂) else 0 : K)) ?_ ?_
  · rw [bitsum_append]
    refine bitsum_delta (K := K) o₂ h₄ (fun _ => (if bits (Asn.snd γ : Asn Q).1 = i₁ then
        (if bits (Asn.snd γ : Asn Q).1 = [true] then T₁.W i₂ (Asn.fst γ) o₂
          else T₀.W i₂ (Asn.fst γ) o₂) else 0 : K)) _ (fun x hx => ?_)
    refine (bitsum_congr (K := K) (g := fun y => if x = o₂ then (if y = i₁ then
        (if bits (Asn.snd γ : Asn Q).1 = i₁ then
          (if bits (Asn.snd γ : Asn Q).1 = [true] then T₁.W i₂ (Asn.fst γ) o₂
            else T₀.W i₂ (Asn.fst γ) o₂) else 0) else 0) else 0)
        (fun y hy => ?_)).trans ?_
    · rw [Plan.W_case T₀ T₁ _ _ h₂ hx, W_pre_swap _ _ hx hy]
      have hk := Plan.W_keep (K := K) (Plan.ret (Val.quote Q)) (Nat.add_comm 1 f)
        (rfl : 0 + f = 0 + f) (i₁ := y) (i₂ := x) (o₁ := []) (o₂ := o₂) hy rfl (Asn.snd γ)
      rw [List.nil_append] at hk
      rw [hk, Plan.W_ret, Val.W_quote Q hy rfl]
      by_cases ex : x = o₂
      · subst ex
        by_cases ey : y = i₁
        · subst ey
          by_cases hq : bits (Asn.snd γ : Asn Q).1 = y
          · simp [hq, hb2]
          · simp [hq]
        · simp [ey, Ne.symm ey]
      · simp [ex]
    · by_cases ex : x = o₂
      · subst ex; simp only [ite_true]; exact bitsum_ite_eq _ h₁ _
      · simp [ex]
  · symm
    refine (asum_congr (g := fun α => if bits α.1 = bits (Asn.snd γ : Asn Q).1 ∧
        bits α.2 = bits (Asn.snd γ : Asn Q).2 then (if bits α.1 = i₁ then
          (if bits α.1 = [true] then T₁.W i₂ (Asn.fst γ) o₂ else T₀.W i₂ (Asn.fst γ) o₂) else 0)
        else 0) (fun α => ?_)).trans (asum_bits_ite (Asn.snd γ : Asn Q) (fun α => if bits α.1 = i₁ then
          (if bits α.1 = [true] then T₁.W i₂ (Asn.fst γ) o₂ else T₀.W i₂ (Asn.fst γ) o₂) else 0))
    have hq : bits α.1 = bits (Asn.snd γ : Asn Q).1 ↔ α.1 = (Asn.snd γ : Asn Q).1 :=
      bits_eq_iff (Ty.allTwo Q true)
    by_cases h1 : α.1 = (Asn.snd γ : Asn Q).1
    · have h1' : bits α.1 = bits (Asn.snd γ : Asn Q).1 := hq.2 h1
      simp only [hb2, and_true, h1']
      by_cases h2 : bits (Asn.snd γ : Asn Q).1 = i₁
      · simp [h1, h2]
      · simp [h1, h2]
    · have h1' : ¬ bits α.1 = bits (Asn.snd γ : Asn Q).1 := fun h => h1 (hq.1 h)
      simp [h1, h1']

end
end SoundInvoke

section
variable {K : Type} [Scalar K] [GateInterp K]

/-- **Soundness of the invoke rule**: every reply of `invokeRule κ v` (given that its subcall
replies meet their specifications) is the client kernel `κ.ker` contracted with the witness of
the received value `v`. -/
theorem invokeRule_wp {A B : Ty} {n e d f : Nat} (κ : Client A B d f) (v : Val A n e) :
    (invokeRule κ v).WP (K := K) (Cmd.Spec (K := K) (.invoke κ v)) := by
  cases κ with
  | appArg g => exact SoundInvoke.invoke_appArg g v
  | appFun Tx => exact SoundInvoke.invoke_appFun Tx v
  | pairL U => exact SoundInvoke.invoke_pairL U v
  | pairR w => exact SoundInvoke.invoke_pairR w v
  | letUnit N hN ρ => exact SoundInvoke.invoke_letUnit N hN ρ v
  | letPair N hN ρ => exact SoundInvoke.invoke_letPair N hN ρ v
  | letSeq κ₁ κ₂ => exact SoundInvoke.invoke_letSeq κ₁ κ₂ v
  | await hA => exact SoundInvoke.invoke_await hA v
  | expose hF => exact SoundInvoke.invoke_expose hF v
  | assocL => exact SoundInvoke.invoke_assocL v
  | assocR => exact SoundInvoke.invoke_assocR v
  | interch => exact SoundInvoke.invoke_interch v
  | mux T₀ T₁ => exact SoundInvoke.invoke_mux T₀ T₁ v

end

end Qif
