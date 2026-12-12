import QifProof.Compile.Mux
import QifProof.Circuit.Close

/-!
# Compile specification: cuts and their closure

* `ClosesLegal K ws U`: each `closeFirst` step of `closeAll ws U` is applied to a circuit whose
  closed wire cannot signal (`Mat.NonSignal`, `qif-machine.tex` eq. (3)).  For `ws = []`
  (a cut formula without negative ports) it is `True`.
* `closeAll_apply`: under `ClosesLegal`, `closeAll ws U` is the partial trace of `U` over the
  pending block `ws`, tensored with the identity on the borrowed wires (Lemma 1, iterated).
* `cutOpen_apply`: the open cut composes the producer and the consumer along the positive
  ports of the cut formula (an internal sum) and leaves the negative ports pending.
-/

namespace Qif

open Basis (split append flat)
open scoped Mat
open Sim (flat_append flat_regroup)
open Circuit

/-- Every closure step of `closeAll ws U` is non-signalling (over the scalars `K`). -/
def ClosesLegal (K : Type) [Scalar K] [CliffordT K] :
    (ws : Ports) → {xs ys : Ports} → Circuit (ws ++ xs) (ws ++ ys) → Prop
  | [], _, _, _ => True
  | w :: ws, xs, ys, U =>
    Mat.NonSignal (U.denote : Mat K (w :: (ws ++ xs)) (w :: (ws ++ ys))) ∧
      ClosesLegal K ws (recast (List.append_assoc ws xs [w, w]).symm ⨾ closeFirst U ⨾
        recast (List.append_assoc ws ys [w, w]))

theorem closesLegal_nil (K : Type) [Scalar K] [CliffordT K] {xs ys : Ports}
    (U : Circuit ([] ++ xs) ([] ++ ys)) : ClosesLegal K [] U := trivial

section
variable {K : Type} [Scalar K] [CliffordT K]

theorem regroup_append_nil {xs : Ports} (h : (xs ++ []).prod = xs.prod) (x : Basis xs)
    (u : Basis []) : Basis.regroup h (append x u) = x := by
  rw [Basis.regroup_eq_iff, flat_append]
  simp

theorem recast_sandwich_apply {xs xs' ys ys' : Ports} (h₁ : xs' = xs) (h₂ : ys = ys')
    (U : Circuit xs ys) (y : Basis ys') (x : Basis xs') :
    ((recast h₁ ⨾ U ⨾ recast h₂).denote : Mat K _ _) y x =
      (U.denote : Mat K _ _) (Basis.regroup (congrArg List.prod h₂).symm y)
        (Basis.regroup (congrArg List.prod h₁) x) := by
  simp only [denote_comp]
  rw [(Routes.recast _).mul_pre, Circuit.Routes.mul_post' (Routes.recast _)]

/-- **Iterated Lemma 1.** -/
theorem closeAll_apply : (ws : Ports) → {xs ys : Ports} → (U : Circuit (ws ++ xs) (ws ++ ys)) →
    ClosesLegal K ws U → ∀ (y : Basis ys) (x : Basis xs) (yb xb : Basis (borrow ws)),
    ((closeAll ws U).denote : Mat K _ _) (append y yb) (append x xb) =
      if yb = xb then bsum ws (fun t => (U.denote : Mat K _ _) (append t y) (append t x)) else 0
  | [], xs, ys, U, _, y, x, yb, xb => by
    refine ((recast_sandwich_apply (xs := xs) (ys := ys) _ _ U _ _).trans
      (mat_congr _ (regroup_append_nil _ y yb) (regroup_append_nil _ x xb))).trans ?_
    cases yb; cases xb
    simp only [bsum_nil]
    rfl
  | w :: ws, xs, ys, U, hL, y, x, yb, xb => by
    obtain ⟨hN, hL'⟩ := hL
    have ih := closeAll_apply ws _ hL'
    have eU : ∀ {as bs cs : Ports} (h : (as ++ (bs ++ cs)).prod = ((as ++ bs) ++ cs).prod)
        (a : Basis as) (b : Basis (bs ++ cs)),
        Basis.regroup h (append a b) = append (append a (split b).1) (split b).2 := by
      intro as bs cs h a b
      rw [Basis.regroup_unassoc]
      simp only [Basis.unassoc, Basis.split_append]
    have eV : ∀ {as bs cs : Ports} (h : (as ++ (bs ++ cs)).prod = ((as ++ bs) ++ cs).prod)
        (a : Basis as) (b : Basis bs) (c : Basis cs),
        Basis.regroup h (append a (append b c)) = append (append a b) c := by
      intro as bs cs h a b c
      rw [Basis.regroup_unassoc, Basis.unassoc_append]
    have hU' : ∀ (t : Basis ws) (yw xw : Basis [w, w]),
        ((recast (List.append_assoc ws xs [w, w]).symm ⨾ closeFirst U ⨾
          recast (List.append_assoc ws ys [w, w])).denote : Mat K _ _)
          (append t (append y yw)) (append t (append x xw)) =
        fsum w (fun i => (U.denote : Mat K _ _) (i, append t y) (i, append t x)) *
          (if yw = xw then 1 else 0) := by
      intro t yw xw
      refine ((recast_sandwich_apply _ _ (closeFirst U) _ _).trans
        (mat_congr _ (eV _ t y yw) (eV _ t x xw))).trans ?_
      rw [closeFirst_denote U hN, Mat.kron_apply_append, Mat.id_apply]
      simp only [Mat.ptrace1, Mat.msum_apply, Mat.blk_apply]
      rfl
    refine ((recast_sandwich_apply (xs := (xs ++ [w, w]) ++ borrow ws)
      (ys := (ys ++ [w, w]) ++ borrow ws) _ _ _ _ _).trans
      (mat_congr _ (eU _ y yb) (eU _ x xb))).trans ?_
    refine (ih _ _ _ _).trans ?_
    simp only [hU']
    have key : yb = xb ↔ (split yb).1 = (split xb).1 ∧ (split yb).2 = (split xb).2 :=
      ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by
        rw [← Basis.append_split (xs := [w, w]) (ys := borrow ws) yb,
          ← Basis.append_split (xs := [w, w]) (ys := borrow ws) xb, h1, h2]⟩
    simp only [key]
    by_cases h1 : (split yb).1 = (split xb).1 <;> by_cases h2 : (split yb).2 = (split xb).2 <;>
      simp only [h1, h2, ite_true, ite_false, and_true, and_false, K_mul_one,
        K_mul_zero, bsum_zero]
    rw [bsum_cons, bsum_fsum_comm]
    rfl

omit [Scalar K] [CliffordT K] in
theorem ite_and_zero' {α : Type} [Zero α] (p q : Prop) [Decidable p] [Decidable q] (x : α) :
    (if p ∧ q then x else 0) = if q then (if p then x else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- **The open cut**: producer `P` and consumer `Qc` composed along the positive ports `Tp`
of the cut formula (internal sum); the negative ports `Tn` stay pending. -/
theorem cutOpen_apply {Γ Γq Γp : Ctx} (s : Split Γ Γq Γp) {Tn Tp Zn Zp : Ports}
    {rp sp rq sq : Nat}
    (P : Circuit ((ctxPorts true Γp ++ Tn) ++ [rp]) ((ctxPorts false Γp ++ Tp) ++ [sp]))
    (Qc : Circuit ((ctxPorts true Γq ++ (Tp ++ Zn)) ++ [rq])
      ((ctxPorts false Γq ++ (Tn ++ Zp)) ++ [sq]))
    (ρ : CAsn Γ) (tn tn' : Basis Tn) (zn : Basis Zn) (zp : Basis Zp)
    (wp : Fin sp) (wq : Fin sq) (zp₀ : Fin rp) (zq : Fin rq) :
    ((cutOpen s P Qc).denote : Mat K _ _)
        (append tn' (append (append (CAsn.outB Γ ρ) zp) ((wp, (wq, ())) : Basis [sp, sq])))
        (append tn (append (append (CAsn.inB Γ ρ) zn) ((zp₀, (zq, ())) : Basis [rp, rq]))) =
      bsum Tp (fun tp =>
        (Qc.denote : Mat K _ _)
            (append (append (CAsn.outB Γq (s.pl ρ)) (append tn' zp)) (wq, ()))
            (append (append (CAsn.inB Γq (s.pl ρ)) (append tp zn)) (zq, ())) *
          (P.denote : Mat K _ _) (append (append (CAsn.outB Γp (s.pr ρ)) tp) (wp, ()))
            (append (append (CAsn.inB Γp (s.pr ρ)) tn) (zp₀, ()))) := by
  obtain ⟨τ₁, hR₁⟩ := routeSplit_routes true s
  obtain ⟨τ₂, hR₂⟩ := routeSplitInv_routes false s
  have hpre := (Routes.id (xs := Tn)).par
    ((hR₁.par (Routes.id (xs := Zn))).par (Routes.id (xs := [rp, rq])))
  have hpost := (Routes.id (xs := Tn)).par
    ((hR₂.par (Routes.id (xs := Zp))).par (Routes.id (xs := [sp, sq])))
  unfold cutOpen
  simp only [denote_comp]
  rw [hpre.mul_pre, shuffle_mul_pre]
  simp only [Mat.mul_assoc]
  rw [hpost.mul_post (y' := append tn' (append (append (append (CAsn.outB Γq (s.pl ρ))
    (CAsn.outB Γp (s.pr ρ))) zp) ((wp, (wq, ())) : Basis [sp, sq]))) _ (by
      simp only [Basis.split_append]
      rw [show append (CAsn.outB Γq (s.pl ρ)) (CAsn.outB Γp (s.pr ρ)) =
        append (CAsn.pB false Γq (s.pl ρ)) (CAsn.pB false Γp (s.pr ρ)) from rfl,
        ← routeSplit_pB, hR₂.inv_r]
      rfl)]
  rw [shuffle_mul_post (y' := append (append (append (CAsn.outB Γq (s.pl ρ)) (append tn' zp))
    ((wq, ()) : Basis [sq])) (append (CAsn.outB Γp (s.pr ρ)) ((wp, ()) : Basis [sp]))) _ _ _ _ _
    (shuffleFn_eq (CAsn.outB Γq (s.pl ρ), tn', zp, ((wq, ()) : Basis [sq]), CAsn.outB Γp (s.pr ρ),
      ((wp, ()) : Basis [sp]), ()) (by flat_arith) (by flat_arith))]
  rw [← Mat.mul_assoc]
  simp only [Basis.split_append]
  rw [show (s.route true (CAsn.inB Γ ρ)) =
      append (CAsn.inB Γq (s.pl ρ)) (CAsn.inB Γp (s.pr ρ)) from routeSplit_pB true s ρ]
  rw [shuffleFn_eq (y := append (append (append (CAsn.inB Γp (s.pr ρ)) tn) ((zp₀, ()) : Basis [rp]))
    (append (append (CAsn.inB Γq (s.pl ρ)) zn) ((zq, ()) : Basis [rq])))
    (tn, CAsn.inB Γq (s.pl ρ), CAsn.inB Γp (s.pr ρ), zn, ((zp₀, ()) : Basis [rp]),
      ((zq, ()) : Basis [rq]), ())
    (by flat_arith) (by flat_arith)]
  rw [Mat.mul_apply, bsum_append]
  simp only [shuffle_mul_pre, denote_par, denote_id, Mat.kron_apply_append, Mat.id_apply, K_mul_ite,
    K_mul_one, K_mul_zero, bsum_ite_eq]
  rw [bsum_append, bsum_append]
  simp only [bsum_single]
  have hσ : ∀ h₁ h₂ (g : Basis (ctxPorts false Γp)) (tp : Basis Tp) (j : Fin sp),
      shuffleFn [ctxPorts false Γp, Tp, [sp], ctxPorts true Γq, Zn, [rq]] [3, 1, 2, 2]
        (xs := ((ctxPorts false Γp ++ Tp) ++ [sp]) ++ ((ctxPorts true Γq ++ Zn) ++ [rq]))
        (ys := ((ctxPorts true Γq ++ (Tp ++ Zn)) ++ [rq]) ++ (ctxPorts false Γp ++ [sp])) h₁ h₂
        (append (append (append g tp) (j, ()))
          (append (append (CAsn.inB Γq (s.pl ρ)) zn) ((zq, ()) : Basis [rq]))) =
      append (append (append (CAsn.inB Γq (s.pl ρ)) (append tp zn)) ((zq, ()) : Basis [rq]))
        (append g (j, ())) :=
    fun _ _ g tp j => shuffleFn_eq (g, tp, ((j, ()) : Basis [sp]), CAsn.inB Γq (s.pl ρ), zn,
      ((zq, ()) : Basis [rq]), ()) (by flat_arith) (by flat_arith)
  simp only [hσ, Mat.kron_apply_append, Mat.id_apply, Basis.append_inj, Prod.mk.injEq, and_true,
    ite_and_zero', K_mul_ite, K_mul_one, K_mul_zero, K_ite_mul, K_zero_mul, fsum_ite_eq',
    bsum_ite_const, bsum_ite_eq']

/-! ## Packing the work of a closed cut -/

/-- Decode a packed work register `[a·b·Π Bs] → [a, b] ++ Bs`. -/
def dec3 {a b : Nat} {Bs : Ports} (z : Fin (a * b * Bs.prod)) : Basis (a :: b :: Bs) :=
  Basis.regroup (xs := [a * b * Bs.prod]) (ys := a :: b :: Bs)
    (by simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc]) (z, ())

omit [Scalar K] [CliffordT K] in
theorem flat_dec3 {a b : Nat} {Bs : Ports} (z : Fin (a * b * Bs.prod)) :
    (dec3 z).1.val * (b * Bs.prod) + ((dec3 z).2.1.val * Bs.prod + flat (dec3 z).2.2) = z.val := by
  have := flat_regroup (xs := [a * b * Bs.prod]) (ys := a :: b :: Bs)
    (by simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc]) (z, ())
  unfold dec3
  simp only [Basis.flat, List.prod_cons, List.prod_nil, Nat.add_zero] at this
  grind

omit [Scalar K] [CliffordT K] in
theorem dec3_zero_iff {a b : Nat} {Bs : Ports} (z : Fin (a * b * Bs.prod)) :
    z.val = 0 ↔ ((dec3 z).1.val = 0 ∧ (dec3 z).2.1.val = 0 ∧ flat (dec3 z).2.2 = 0) := by
  have h := flat_dec3 z
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (dec3 z).2.1.isLt
  have hB : 0 < Bs.prod := Nat.lt_of_le_of_lt (Nat.zero_le _) (Basis.flat_lt (dec3 z).2.2)
  constructor
  · intro hz
    rw [hz] at h
    have h1 : (dec3 z).1.val * (b * Bs.prod) = 0 := by omega
    have h2 : (dec3 z).2.1.val * Bs.prod = 0 := by omega
    refine ⟨?_, ?_, by omega⟩
    · rcases Nat.mul_eq_zero.mp h1 with e | e
      · exact e
      · have := Nat.mul_pos hb hB; omega
    · rcases Nat.mul_eq_zero.mp h2 with e | e
      · exact e
      · omega
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3] at h
    omega

omit [Scalar K] [CliffordT K] in
theorem regroup_dec3 {X : Ports} {a b : Nat} {Bs : Ports}
    (h : (X ++ [a * b * Bs.prod]).prod = ((X ++ [a, b]) ++ Bs).prod) (x : Basis X)
    (z : Fin (a * b * Bs.prod)) :
    Basis.regroup h (append x (z, ())) =
      append (append x (((dec3 z).1, ((dec3 z).2.1, ())) : Basis [a, b])) (dec3 z).2.2 := by
  have := flat_dec3 z
  rw [Basis.regroup_eq_iff]
  simp only [flat_append, Basis.flat, List.prod_cons, List.prod_nil, Nat.mul_one, Nat.add_zero]
  grind

theorem regroup_sandwich_apply {xs xs' ys ys' : Ports} (h₁ : xs'.prod = xs.prod)
    (h₂ : ys.prod = ys'.prod) (U : Circuit xs ys) (y : Basis ys') (x : Basis xs') :
    ((Circuit.regroup xs' xs h₁ ⨾ U ⨾ Circuit.regroup ys ys' h₂).denote : Mat K _ _) y x =
      (U.denote : Mat K _ _) (Basis.regroup h₂.symm y) (Basis.regroup h₁ x) := by
  simp only [denote_comp]
  rw [(Routes.regroup _).mul_pre, Circuit.Routes.mul_post' (Routes.regroup _)]

/-- **A closed cut meets its specification** once its open cut, traced over the pending block,
does (on zero work). -/
theorem ofCut_spec {Γ : Ctx} {Z : Ty} {Tn : Ports} {rp sp rq sq : Nat}
    (U : Circuit (Tn ++ ((ctxPorts true Γ ++ Z.ports false) ++ [rp, rq]))
      (Tn ++ ((ctxPorts false Γ ++ Z.ports true) ++ [sp, sq])))
    (hL : ClosesLegal K Tn U) (hpos : 0 < rp * rq * (borrow Tn).prod) (T : CAsn Γ → Asn Z → K)
    (hU : ∀ ρ β (wp : Fin sp) (wq : Fin sq) (zp : Fin rp) (zq : Fin rq), zp.val = 0 → zq.val = 0 →
      bsum Tn (fun t => (U.denote : Mat K _ _)
        (append t (append (outState Γ Z ρ β) ((wp, (wq, ())) : Basis [sp, sq])))
        (append t (append (inState Γ Z ρ β) ((zp, (zq, ())) : Basis [rp, rq])))) =
        if wp.val = 0 ∧ wq.val = 0 then T ρ β else 0) :
    (Compiled.ofCut U).Spec T := by
  refine ⟨hpos, fun ρ β w z hz => ?_⟩
  obtain ⟨hz₁, hz₂, hz₃⟩ := (dec3_zero_iff z).mp hz
  refine ((regroup_sandwich_apply _ _ (closeAll Tn U) _ _).trans
    (mat_congr _ (regroup_dec3 _ (outState Γ Z ρ β) w)
      (regroup_dec3 _ (inState Γ Z ρ β) z))).trans ?_
  refine (closeAll_apply Tn U hL _ _ _ _).trans ?_
  refine (ite_congr rfl (fun _ => hU ρ β _ _ _ _ hz₁ hz₂) (fun _ => rfl)).trans ?_
  have e : (dec3 w).2.2 = (dec3 z).2.2 ↔ flat (dec3 w).2.2 = 0 := by
    rw [Basis.eq_iff_flat, hz₃]
  simp only [e, dec3_zero_iff w]
  by_cases h1 : (dec3 w).1.val = 0 <;> by_cases h2 : (dec3 w).2.1.val = 0 <;>
    by_cases h3 : flat (dec3 w).2.2 = 0 <;> simp [h1, h2, h3]

/-! ## The three cut rules -/

omit [Scalar K] [CliffordT K] in
theorem borrow_mem : {ws : Ports} → ∀ {d : Nat}, d ∈ borrow ws → d ∈ ws
  | [], _, h => by simp [borrow] at h
  | w :: ws, d, h => by
    simp only [borrow, List.cons_append, List.mem_cons, List.nil_append] at h
    rcases h with h | h | h
    · exact h ▸ List.mem_cons_self
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (borrow_mem h)

omit [Scalar K] [CliffordT K] in
theorem borrow_prod_pos (a : Ty) (sgn : Bool) : 0 < (borrow (a.ports sgn)).prod :=
  prod_pos_of_mem _ (fun d h => Ty.ports_pos a sgn d (borrow_mem h))

/-- **Application** (`M N`): the cut on the argument type `A`. -/
theorem appV_spec {Γ Γ₁ Γ₂ : Ctx} {A B : Ty} (s : Split Γ Γ₁ Γ₂) {vf : Compiled Γ₁ (.arr A B)}
    {vx : Compiled Γ₂ A} {Tf : CAsn Γ₁ → Asn (.arr A B) → K} {Tx : CAsn Γ₂ → Asn A → K}
    (hf : vf.Spec Tf) (hx : vx.Spec Tx)
    (hL : ClosesLegal K (A.ports false) (Compiled.appU s vf vx)) :
    (Compiled.appV s vf vx).Spec (fun ρ β =>
      asum A (fun α => Tf (s.pl ρ) (append α.2 β.1, append α.1 β.2) * Tx (s.pr ρ) α)) := by
  refine ofCut_spec _ hL (Nat.mul_pos (Nat.mul_pos hx.1 hf.1) (borrow_prod_pos A false)) _
    (fun ρ β wp wq zp zq hzp hzq => ?_)
  refine (bsum_congr fun t => (cutOpen_apply s vx.circ vf.circ ρ t t β.2 β.1 wp wq zp zq).trans
    (bsum_congr fun tp => mul_congr' (hf.2 _ (append t β.1, append tp β.2) _ _ hzq)
      (hx.2 _ (tp, t) _ _ hzp))).trans ?_
  unfold asum
  rw [bsum_comm]
  by_cases h1 : wp.val = 0 <;> by_cases h2 : wq.val = 0 <;>
    simp only [h1, h2, ite_true, ite_false, and_true, and_false, K_mul_zero, K_zero_mul, bsum_zero]

theorem letPairQ_apply {Γ₂ : Ctx} {A B C : Ty} (vn : Compiled (A :: B :: Γ₂) C) (ρ : CAsn Γ₂)
    (t : Basis (A.ports false ++ B.ports false)) (tp : Basis (A.ports true ++ B.ports true))
    (cp : Basis (C.ports true)) (cn : Basis (C.ports false)) (w : Fin vn.s) (z : Fin vn.r) :
    ((Compiled.letPairQ vn).denote : Mat K _ _)
        (append (append (CAsn.outB Γ₂ ρ) (append t cp)) (w, ()))
        (append (append (CAsn.inB Γ₂ ρ) (append tp cn)) (z, ())) =
      (vn.circ.denote : Mat K (inputs (A :: B :: Γ₂) C ++ [vn.r]) (outputs (A :: B :: Γ₂) C ++ [vn.s]))
        (append (outState (A :: B :: Γ₂) C
          (((split tp).1, (split t).1), (((split tp).2, (split t).2), ρ)) (cp, cn)) (w, ()))
        (append (inState (A :: B :: Γ₂) C
          (((split tp).1, (split t).1), (((split tp).2, (split t).2), ρ)) (cp, cn)) (z, ())) := by
  obtain ⟨am, bm, rfl⟩ : ∃ am bm, t = append am bm := ⟨_, _, (Basis.append_split t).symm⟩
  obtain ⟨ap, bp, rfl⟩ : ∃ ap bp, tp = append ap bp := ⟨_, _, (Basis.append_split tp).symm⟩
  simp only [Basis.split_append]
  unfold Compiled.letPairQ
  simp only [denote_comp]
  rw [shuffle_mul_pre, shuffle_mul_post (y' := append (outState (A :: B :: Γ₂) C
      ((ap, am), ((bp, bm), ρ)) (cp, cn)) (w, ())) _ _ _ _ _
    (shuffleFn_eq (am, bm, CAsn.outB Γ₂ ρ, cp, ((w, ()) : Basis [vn.s]), ())
      (by dsimp only [outState]; flat_arith) (by flat_arith))]
  rw [shuffleFn_eq (y := append (inState (A :: B :: Γ₂) C ((ap, am), ((bp, bm), ρ)) (cp, cn)) (z, ()))
    (CAsn.inB Γ₂ ρ, ap, bp, cn, ((z, ()) : Basis [vn.r]), ())
    (by flat_arith) (by dsimp only [inState]; flat_arith)]

/-- **Tensor elimination** (`let x ⊗ y = M in N`): the cut on `A ⊗ B`. -/
theorem letPairV_spec {Γ Γ₁ Γ₂ : Ctx} {A B C : Ty} (s : Split Γ Γ₁ Γ₂)
    {vm : Compiled Γ₁ (.tensor A B)} {vn : Compiled (A :: B :: Γ₂) C}
    {Tm : CAsn Γ₁ → Asn (.tensor A B) → K} {Tn : CAsn (A :: B :: Γ₂) → Asn C → K}
    (hm : vm.Spec Tm) (hn : vn.Spec Tn)
    (hL : ClosesLegal K (A.ports false ++ B.ports false) (Compiled.letPairU s vm vn)) :
    (Compiled.letPairV s vm vn).Spec (fun ρ β =>
      asum (.tensor A B) (fun α => Tm (s.pl ρ) α *
        Tn (((split α.1).1, (split α.2).1), (((split α.1).2, (split α.2).2), s.pr ρ)) β)) := by
  refine ofCut_spec _ hL (Nat.mul_pos (Nat.mul_pos hm.1 hn.1) (borrow_prod_pos (.tensor A B) false)) _
    (fun ρ β wp wq zp zq hzp hzq => ?_)
  refine (bsum_congr fun t => (cutOpen_apply s.comm vm.circ (Compiled.letPairQ vn) ρ t t β.2 β.1
    wp wq zp zq).trans (bsum_congr fun tp => mul_congr'
      ((letPairQ_apply vn _ t tp β.1 β.2 wq zq).trans (hn.2 _ (β.1, β.2) _ _ hzq))
      (hm.2 _ (tp, t) _ _ hzp))).trans ?_
  unfold asum
  rw [bsum_comm]
  simp only [Split.pl_comm, Split.pr_comm]
  by_cases h1 : wp.val = 0 <;> by_cases h2 : wq.val = 0 <;>
    simp only [h1, h2, ite_true, ite_false, and_true, and_false, K_mul_zero, K_zero_mul, bsum_zero]
  exact bsum_congr fun _ => bsum_congr fun _ => Lean.Grind.CommRing.mul_comm _ _

theorem letSeqQ_apply {Γ₂ Δ Θ : Ctx} {A B C D : Ty} (s' : Split Γ₂ Δ Θ)
    (v₁ : Compiled (A :: Δ) C) (v₂ : Compiled (B :: Θ) D) (ρ : CAsn Γ₂)
    (t : Basis (A.ports false ++ B.ports false)) (tp : Basis (A.ports true ++ B.ports true))
    (cp : Basis (C.ports true ++ D.ports true)) (cn : Basis (C.ports false ++ D.ports false))
    (w : Fin (v₁.s * v₂.s)) (z : Fin (v₁.r * v₂.r)) :
    ((Compiled.letSeqQ s' v₁ v₂).denote : Mat K _ _)
        (append (append (CAsn.outB Γ₂ ρ) (append t cp)) (w, ()))
        (append (append (CAsn.inB Γ₂ ρ) (append tp cn)) (z, ())) =
      (v₁.circ.denote : Mat K (inputs (A :: Δ) C ++ [v₁.r]) (outputs (A :: Δ) C ++ [v₁.s]))
          (append (outState (A :: Δ) C (((split tp).1, (split t).1), s'.pl ρ)
            ((split cp).1, (split cn).1)) ((unpk w).1, ()))
          (append (inState (A :: Δ) C (((split tp).1, (split t).1), s'.pl ρ)
            ((split cp).1, (split cn).1)) ((unpk z).1, ())) *
        (v₂.circ.denote : Mat K (inputs (B :: Θ) D ++ [v₂.r]) (outputs (B :: Θ) D ++ [v₂.s]))
          (append (outState (B :: Θ) D (((split tp).2, (split t).2), s'.pr ρ)
            ((split cp).2, (split cn).2)) ((unpk w).2, ()))
          (append (inState (B :: Θ) D (((split tp).2, (split t).2), s'.pr ρ)
            ((split cp).2, (split cn).2)) ((unpk z).2, ())) := by
  obtain ⟨am, bm, rfl⟩ : ∃ am bm, t = append am bm := ⟨_, _, (Basis.append_split t).symm⟩
  obtain ⟨ap, bp, rfl⟩ : ∃ ap bp, tp = append ap bp := ⟨_, _, (Basis.append_split tp).symm⟩
  obtain ⟨c₁, d₁, rfl⟩ : ∃ c₁ d₁, cp = append c₁ d₁ := ⟨_, _, (Basis.append_split cp).symm⟩
  obtain ⟨c₂, d₂, rfl⟩ : ∃ c₂ d₂, cn = append c₂ d₂ := ⟨_, _, (Basis.append_split cn).symm⟩
  simp only [Basis.split_append]
  obtain ⟨τ₁, hR₁⟩ := routeSplit_routes true s'
  obtain ⟨τ₂, hR₂⟩ := routeSplitInv_routes false s'
  have hpre := (hR₁.par (Routes.id (xs := (A.ports true ++ B.ports true) ++
    (C.ports false ++ D.ports false)))).par (unpack_routes v₁.r v₂.r)
  have hpost := (hR₂.par (Routes.id (xs := (A.ports false ++ B.ports false) ++
    (C.ports true ++ D.ports true)))).par (pack_routes v₁.s v₂.s)
  unfold Compiled.letSeqQ
  simp only [denote_comp]
  rw [hpre.mul_pre, shuffle_mul_pre, Mat.mul_assoc]
  rw [hpost.mul_post (y' := append (append (append (CAsn.outB Δ (s'.pl ρ)) (CAsn.outB Θ (s'.pr ρ)))
    (append (append am bm) (append c₁ d₁))) ((unpk w).1, ((unpk w).2, ()))) _ (by
      simp only [Basis.split_append]
      rw [show append (CAsn.outB Δ (s'.pl ρ)) (CAsn.outB Θ (s'.pr ρ)) =
        append (CAsn.pB false Δ (s'.pl ρ)) (CAsn.pB false Θ (s'.pr ρ)) from rfl,
        ← routeSplit_pB, hR₂.inv_r, regroup_unpk]
      rfl)]
  rw [shuffle_mul_post (y' := append (append (outState (A :: Δ) C ((ap, am), s'.pl ρ) (c₁, c₂))
      ((unpk w).1, ())) (append (outState (B :: Θ) D ((bp, bm), s'.pr ρ) (d₁, d₂))
      ((unpk w).2, ()))) _ _ _ _ _
    (shuffleFn_eq (am, CAsn.outB Δ (s'.pl ρ), c₁, ((unpk w).1, ()), bm, CAsn.outB Θ (s'.pr ρ), d₁,
      ((unpk w).2, ()), ()) (by dsimp only [outState]; flat_arith) (by flat_arith))]
  simp only [Basis.split_append]
  rw [regroup_unpk']
  rw [show (s'.route true (CAsn.inB Γ₂ ρ)) =
      append (CAsn.inB Δ (s'.pl ρ)) (CAsn.inB Θ (s'.pr ρ)) from routeSplit_pB true s' ρ]
  rw [shuffleFn_eq (y := append (append (inState (A :: Δ) C ((ap, am), s'.pl ρ) (c₁, c₂))
      ((unpk z).1, ())) (append (inState (B :: Θ) D ((bp, bm), s'.pr ρ) (d₁, d₂)) ((unpk z).2, ())))
    (CAsn.inB Δ (s'.pl ρ), CAsn.inB Θ (s'.pr ρ), ap, bp, c₂, d₂, ((unpk z).1, ()), ((unpk z).2, ()), ())
    (by have := unpk_spec z; flat_arith) (by dsimp only [inState]; flat_arith)]
  rw [denote_par, Mat.kron_apply_append]

/-- **Seq elimination** (`let x ◁ y = M in (N₁ ◁ N₂)`): the cut on `A ◁ B`. -/
theorem letSeqV_spec {Γ Γ₁ Γ₂ Δ Θ : Ctx} {A B C D : Ty} (s : Split Γ Γ₁ Γ₂) (s' : Split Γ₂ Δ Θ)
    {vm : Compiled Γ₁ (.seq A B)} {v₁ : Compiled (A :: Δ) C} {v₂ : Compiled (B :: Θ) D}
    {Tm : CAsn Γ₁ → Asn (.seq A B) → K} {T₁ : CAsn (A :: Δ) → Asn C → K}
    {T₂ : CAsn (B :: Θ) → Asn D → K}
    (hm : vm.Spec Tm) (h₁ : v₁.Spec T₁) (h₂ : v₂.Spec T₂)
    (hL : ClosesLegal K (A.ports false ++ B.ports false) (Compiled.letSeqU s s' vm v₁ v₂)) :
    (Compiled.letSeqV s s' vm v₁ v₂).Spec (fun ρ β =>
      asum (.seq A B) (fun α => Tm (s.pl ρ) α *
        (T₁ (((split α.1).1, (split α.2).1), s'.pl (s.pr ρ)) ((split β.1).1, (split β.2).1) *
          T₂ (((split α.1).2, (split α.2).2), s'.pr (s.pr ρ)) ((split β.1).2, (split β.2).2)))) := by
  refine ofCut_spec _ hL (Nat.mul_pos (Nat.mul_pos hm.1 (Nat.mul_pos h₁.1 h₂.1))
    (borrow_prod_pos (.seq A B) false)) _ (fun ρ β wp wq zp zq hzp hzq => ?_)
  obtain ⟨hz₁, hz₂⟩ := unpk_zero hzq
  refine (bsum_congr fun t => (cutOpen_apply s.comm vm.circ (Compiled.letSeqQ s' v₁ v₂) ρ t t β.2 β.1
    wp wq zp zq).trans (bsum_congr fun tp => mul_congr'
      ((letSeqQ_apply s' v₁ v₂ _ t tp β.1 β.2 wq zq).trans
        ((mul_congr' (h₁.2 _ _ _ _ hz₁) (h₂.2 _ _ _ _ hz₂)).trans (ite_unpk_mul wq _ _)))
      (hm.2 _ (tp, t) _ _ hzp))).trans ?_
  unfold asum
  rw [bsum_comm]
  simp only [Split.pl_comm, Split.pr_comm]
  by_cases e₁ : wp.val = 0 <;> by_cases e₂ : wq.val = 0 <;>
    simp only [e₁, e₂, ite_true, ite_false, and_true, and_false, K_mul_zero, K_zero_mul, bsum_zero]
  exact bsum_congr fun _ => bsum_congr fun _ => Lean.Grind.CommRing.mul_comm _ _

end

end Qif
