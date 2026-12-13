import QifProof.Causal.Leaf

/-!
# Causality of cuts (T10/T11)

For a causal producer `P : Γp ⊢ A` and a causal consumer `Q : Γq ⊢ A ⊸ Z`:

* `loopTP_cut`: closing the pending block `A⁻` of the open cut through arbitrary per-leaf
  trace-preserving kernels gives a trace-preserving map (`LoopTP`): the loop is
  `⟨P' ⊗ E, Q⟩` where `P'` is `P` precomposed with the kernels on its negative leaves
  (`chanSt_st`), `E` a Lemma 2 test of `Z` (`leafTe_te`), and `Q ∈ St (A ⊸ Z)`.
* `causC_ofCut`: if the closure is legal, the closed cut is causal.

The proof is a finite sum calculus over the open cut's entries (`cutOpen_apply`):

* `cut_work`: tracing the work outputs of the doubled open cut (`cutB`) factors through the
  doubled kernels `ch` of the producer and the consumer (`cutW`);
* `cut_core`: summed against context states and per-leaf kernels, `cutW` is the consumer's
  output contracted with the producer's output transformed by the kernels;
* `leafCS`: per-leaf input states of a context are Lemma 2 states of every variable
  (`leafCS_sum` converts the context sums of `LoopTP`);
* `causC_of_dec3`, `dec3_bipolar`: for the packed work register `[rp·rq·Π borrow]` of a closed
  cut it suffices to check product work states; the borrowed factor is traced out
  (`cut_closed_ch`) by the identity on the borrowed wires (`closeAll_apply`).
-/

namespace Qif
namespace Caus

open Basis (split append)
open Circuit

section
variable {K : Type} [Scalar K] [CliffordT K]

/-! ## Generic helpers -/

omit [CliffordT K] in
theorem cut_sum_star (A : FT) (f : A.T → K) : star (A.sum f) = A.sum (fun a => star (f a)) :=
  lsum_star _ _

omit [CliffordT K] in
theorem cut_sum_mul_star (A : FT) (f g : A.T → K) :
    A.sum f * star (A.sum g) = A.sum (fun a => A.sum (fun b => f a * star (g b))) := by
  rw [cut_sum_star, FT.sum_mul_sum]

omit [CliffordT K] in
theorem cut_ite_and (p q : Prop) [Decidable p] [Decidable q] (x : K) :
    (if p ∧ q then (1 : K) else 0) * x = if p then (if q then x else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

omit [CliffordT K] in
/-- A tensor of states and tests closes an arrow state into a state of the codomain. -/
theorem cut_st {A Z : Ty} (Y : DT K (AF (.arr A Z))) (hY : St (.arr A Z) Y) (X : DT K (AF A))
    (hX : St A X) :
    St Z (contrL (pullDT (A := AF (.arr A Z)) (B := (AF A).prod (AF Z)) (ajoin A Z) Y) X) := by
  refine ((TObj Z).st_iff _).2 fun E hE => ?_
  rw [pr_comm, ← pr_tp_right]
  exact hY X E hX hE

omit [CliffordT K] in
theorem cut_chanSt_idc {a : Ty} (kn : Chans K (a.ports false)) (X : DT K (AF a))
    (β β' : (AF a).T) :
    chanSt (Chans.idc (a.ports true)) kn X β β' =
      (FT.basis (a.ports false)).sum (fun t => (FT.basis (a.ports false)).sum (fun t' =>
        kn.eval t t' β.2 β'.2 * X (β.1, t) (β'.1, t'))) := by
  obtain ⟨b1, b2⟩ := β
  obtain ⟨b1', b2'⟩ := β'
  unfold chanSt
  simp only [FT.sum_prod, Chans.idc_eval, cut_ite_and]
  simp only [K_ite_mul, K_zero_mul, FT.sum_ite_const, FT.sum_ite_eq']

/-! ## Leaf context states -/

/-- Lemma 2 states on every variable of a context, from per-leaf states of its inputs. -/
def leafCS : (Γ : Ctx) → PState K (ctxPorts true Γ) → CStates K Γ
  | [], _ => ()
  | a :: Γ, τ =>
    (⟨leafSt (loop_psplit (ws := a.ports true) (xs := ctxPorts true Γ) τ).1, leafSt_st a _⟩,
      leafCS Γ (loop_psplit (ws := a.ports true) (xs := ctxPorts true Γ) τ).2)

omit [CliffordT K] in
theorem leafCS_eval : (Γ : Ctx) → (τ : PState K (ctxPorts true Γ)) → (ρ ρ' : CAsn Γ) →
    (leafCS Γ τ).eval ρ ρ' = τ.eval (CAsn.inB Γ ρ) (CAsn.inB Γ ρ') *
      (if CAsn.outB Γ ρ = CAsn.outB Γ ρ' then 1 else 0)
  | [], _, (), () => by
    show (1 : K) = 1 * (if (() : Basis []) = () then 1 else 0)
    simp
  | a :: Γ, τ, (β, ρ), (β', ρ') => by
    show leafSt (loop_psplit (ws := a.ports true) (xs := ctxPorts true Γ) τ).1 β β' *
        (leafCS Γ (loop_psplit (ws := a.ports true) (xs := ctxPorts true Γ) τ).2).eval ρ ρ' =
      PState.eval (xs := a.ports true ++ ctxPorts true Γ) τ (append β.1 (CAsn.inB Γ ρ))
          (append β'.1 (CAsn.inB Γ ρ')) *
        (if append β.2 (CAsn.outB Γ ρ) = append β'.2 (CAsn.outB Γ ρ') then 1 else 0)
    rw [leafCS_eval Γ, loop_psplit_eval (ws := a.ports true) (xs := ctxPorts true Γ) τ, ite_append]
    unfold leafSt
    grind

omit [CliffordT K] in
theorem leafCS_sum (Γ : Ctx) (τ : PState K (ctxPorts true Γ)) (G : CAsn Γ → CAsn Γ → K) :
    (CF Γ).sum (fun ρ => (CF Γ).sum (fun ρ' => (leafCS Γ τ).eval ρ ρ' * G ρ ρ')) =
      (FT.basis (ctxPorts true Γ)).sum (fun xc => (FT.basis (ctxPorts true Γ)).sum (fun xc' =>
        (FT.basis (ctxPorts false Γ)).sum (fun yc =>
          τ.eval xc xc' * G (CAsn.ofB Γ xc yc) (CAsn.ofB Γ xc' yc)))) := by
  have hb : ∀ f : (CF Γ).T → K, (CF Γ).sum f =
      (FT.basis (ctxPorts true Γ)).sum (fun xc => (FT.basis (ctxPorts false Γ)).sum (fun yc =>
        f (CAsn.ofB Γ xc yc))) := fun f => by
    rw [FT.sum_bij (K := K) ((FT.basis (ctxPorts true Γ)).prod (FT.basis (ctxPorts false Γ))) (CF Γ)
      (fun p => CAsn.ofB Γ p.1 p.2) (fun ρ => (CAsn.inB Γ ρ, CAsn.outB Γ ρ))
      (fun p => by simp) (fun ρ => by simp) f, FT.sum_prod]
  rw [hb]
  simp only [hb, leafCS_eval, CAsn.inB_ofB, CAsn.outB_ofB, Lean.Grind.Semiring.mul_assoc,
    K_ite_mul, K_mul_ite, K_one_mul, K_zero_mul, K_mul_zero, FT.sum_ite_eq']
  exact FT.sum_congr _ fun xc => FT.sum_comm _ _ _

/-! ## The open cut, entrywise -/

section Open
variable {Γ Γq Γp : Ctx} (s : Split Γ Γq Γp) {A Z : Ty} {rp sp rq sq : Nat}
  (P : Circuit (inputs Γp A ++ [rp]) (outputs Γp A ++ [sp]))
  (Qc : Circuit (inputs Γq (.arr A Z) ++ [rq]) (outputs Γq (.arr A Z) ++ [sq]))

/-- The matrix of the open cut. -/
def cutM (y : Basis (A.ports false ++ ((ctxPorts false Γ ++ Z.ports true) ++ [sp, sq])))
    (x : Basis (A.ports false ++ ((ctxPorts true Γ ++ Z.ports false) ++ [rp, rq]))) : K :=
  ((cutOpen (Tn := A.ports false) (Tp := A.ports true) (Zn := Z.ports false) (Zp := Z.ports true)
    s P Qc).denote : Mat K _ _) y x

theorem cut_entry (ρ : CAsn Γ) (t u : Basis (A.ports false)) (ζ : Asn Z) (w : Basis [sp, sq])
    (z : Basis [rp, rq]) :
    cutM (K := K) s P Qc (append u (append (append (CAsn.outB Γ ρ) ζ.1) w))
        (append t (append (append (CAsn.inB Γ ρ) ζ.2) z)) =
      (FT.basis (A.ports true)).sum (fun tp =>
        (Qc.denote : Mat K _ _)
            (append (outState Γq (.arr A Z) (s.pl ρ) (ajoin A Z ((tp, u), ζ))) (w.2.1, ()))
            (append (inState Γq (.arr A Z) (s.pl ρ) (ajoin A Z ((tp, u), ζ))) (z.2.1, ())) *
          (P.denote : Mat K _ _) (append (outState Γp A (s.pr ρ) (tp, t)) (w.1, ()))
            (append (inState Γp A (s.pr ρ) (tp, t)) (z.1, ()))) := by
  obtain ⟨wp, wq, ⟨⟩⟩ := w
  obtain ⟨zp, zq, ⟨⟩⟩ := z
  exact cutOpen_apply s P Qc ρ t u ζ.2 ζ.1 wp wq zp zq

/-- The doubled open cut with work states `σp`, `σq` and traced work outputs. -/
def cutB (σp : DT K (FT.fin rp)) (σq : DT K (FT.fin rq)) (ρ ρ' : CAsn Γ)
    (t t' u u' : Basis (A.ports false)) (ζ ζ' : Asn Z) : K :=
  (FT.fin rp).sum (fun zp => (FT.fin rp).sum (fun zp' => σp zp zp' *
    (FT.fin rq).sum (fun zq => (FT.fin rq).sum (fun zq' => σq zq zq' *
      (FT.fin sp).sum (fun wp => (FT.fin sq).sum (fun wq =>
        cutM (K := K) s P Qc
            (append u (append (append (CAsn.outB Γ ρ) ζ.1) ((wp, (wq, ())) : Basis [sp, sq])))
            (append t (append (append (CAsn.inB Γ ρ) ζ.2) ((zp, (zq, ())) : Basis [rp, rq]))) *
          star (cutM (K := K) s P Qc
            (append u' (append (append (CAsn.outB Γ ρ') ζ'.1) ((wp, (wq, ())) : Basis [sp, sq])))
            (append t' (append (append (CAsn.inB Γ ρ') ζ'.2) ((zp', (zq', ())) : Basis [rp, rq]))))))))))

/-- The same, through the doubled kernels of the producer and the consumer. -/
def cutW (σp : DT K (FT.fin rp)) (σq : DT K (FT.fin rq)) (ρ ρ' : CAsn Γ)
    (t t' u u' : Basis (A.ports false)) (ζ ζ' : Asn Z) : K :=
  (FT.basis (A.ports true)).sum (fun tp => (FT.basis (A.ports true)).sum (fun tp' =>
    ch Qc σq (s.pl ρ, ajoin A Z ((tp, u), ζ)) (s.pl ρ', ajoin A Z ((tp', u'), ζ')) *
      ch P σp (s.pr ρ, (tp, t)) (s.pr ρ', (tp', t'))))

theorem cut_work (σp : DT K (FT.fin rp)) (σq : DT K (FT.fin rq)) (ρ ρ' : CAsn Γ)
    (t t' u u' : Basis (A.ports false)) (ζ ζ' : Asn Z) :
    cutB s P Qc σp σq ρ ρ' t t' u u' ζ ζ' = cutW s P Qc σp σq ρ ρ' t t' u u' ζ ζ' := by
  unfold cutB cutW
  simp only [cut_entry]
  simp only [cut_sum_mul_star]
  simp only [ch, ← FT.sum_fin]
  simp only [star_mul', FT.sum_mul_left, FT.sum_mul_right,
    FT.sum_comm (FT.fin rp) (FT.basis (A.ports true)),
    FT.sum_comm (FT.fin rq) (FT.basis (A.ports true)),
    FT.sum_comm (FT.fin sp) (FT.basis (A.ports true)),
    FT.sum_comm (FT.fin sq) (FT.basis (A.ports true)),
    FT.sum_comm (FT.fin sp) (FT.fin rq)]
  sum_congr_grind

/-- **The core identity**: the doubled closed loop, with per-leaf kernels `kn` on the pending
block, is the consumer's output contracted with the producer's output transformed by `kn`. -/
theorem cut_core (σ : CStates K Γ) (σp : DT K (FT.fin rp)) (σq : DT K (FT.fin rq))
    (kn : Chans K (A.ports false)) :
    contrL (pullDT (A := AF (.arr A Z)) (B := (AF A).prod (AF Z)) (ajoin A Z)
        (outC Qc (CStates.pl s σ) σq))
      (chanSt (Chans.idc (A.ports true)) kn (outC P (CStates.pr s σ) σp)) =
    fun ζ ζ' => (CF Γ).sum (fun ρ => (CF Γ).sum (fun ρ' => σ.eval ρ ρ' *
      (FT.basis (A.ports false)).sum (fun u => (FT.basis (A.ports false)).sum (fun u' =>
        (FT.basis (A.ports false)).sum (fun t => (FT.basis (A.ports false)).sum (fun t' =>
          kn.eval t t' u u' * cutW s P Qc σp σq ρ ρ' t t' u u' ζ ζ')))))) := by
  funext ζ ζ'
  unfold cutW
  simp only [contrL, pr, sliceR, pullDT, cut_chanSt_idc, outC_apply, FT.sum_prod,
    CStates.eval_split s σ, CF_sum_split s, Split.pl_join, Split.pr_join]
  simp only [FT.sum_mul_left, FT.sum_mul_right,
    FT.sum_comm (FT.basis (A.ports false)) (FT.basis (A.ports true)),
    FT.sum_comm (CF Γq) (FT.basis (A.ports true)), FT.sum_comm (CF Γp) (FT.basis (A.ports true)),
    FT.sum_comm (CF Γq) (FT.basis (A.ports false)), FT.sum_comm (CF Γp) (FT.basis (A.ports false)),
    FT.sum_comm (CF Γp) (CF Γq)]
  sum_congr_grind

omit [CliffordT K] in
theorem cut_pstate2_eval {a b : Nat} (τ : PState K [a, b]) (z z' : Basis [a, b]) :
    τ.eval z z' = τ.1.m z.1 z'.1 * τ.2.1.m z.2.1 z'.2.1 := by
  obtain ⟨τ₁, τ₂, ⟨⟩⟩ := τ
  obtain ⟨i, j, ⟨⟩⟩ := z
  obtain ⟨i', j', ⟨⟩⟩ := z'
  show τ₁.m i i' * (τ₂.m j j' * 1) = _
  rw [K_mul_one]

theorem cut_loopQ_def (τ : PState K ((ctxPorts true Γ ++ Z.ports false) ++ [rp, rq]))
    (t t' u u' : Basis (A.ports false)) :
    loop_Q ((cutOpen (Tn := A.ports false) (Tp := A.ports true) (Zn := Z.ports false)
        (Zp := Z.ports true) s P Qc).denote : Mat K _ _) τ t t' u u' =
      bsum ((ctxPorts true Γ ++ Z.ports false) ++ [rp, rq]) (fun x =>
        bsum ((ctxPorts true Γ ++ Z.ports false) ++ [rp, rq]) (fun x' => τ.eval x x' *
          bsum ((ctxPorts false Γ ++ Z.ports true) ++ [sp, sq]) (fun y =>
            cutM s P Qc (append u y) (append t x) * star (cutM s P Qc (append u' y) (append t' x'))))) :=
  rfl

/-- The `LoopTP` coefficient of a kernel entry, as context, `Z` and work sums of the doubled
open cut. -/
theorem cut_loopQ (τ : PState K ((ctxPorts true Γ ++ Z.ports false) ++ [rp, rq]))
    (t t' u u' : Basis (A.ports false)) :
    loop_Q ((cutOpen (Tn := A.ports false) (Tp := A.ports true) (Zn := Z.ports false)
        (Zp := Z.ports true) s P Qc).denote : Mat K _ _) τ t t' u u' =
      (CF Γ).sum (fun ρ => (CF Γ).sum (fun ρ' =>
        (leafCS Γ (loop_psplit (loop_psplit τ).1).1).eval ρ ρ' *
        (FT.basis (Z.ports true)).sum (fun zo => (FT.basis (Z.ports false)).sum (fun zn =>
          (FT.basis (Z.ports false)).sum (fun zn' =>
            (loop_psplit (loop_psplit τ).1).2.eval zn zn' *
              cutB s P Qc (loop_psplit τ).2.1.m (loop_psplit τ).2.2.1.m ρ ρ' t t' u u'
                (zo, zn) (zo, zn')))))) := by
  rw [leafCS_sum, cut_loopQ_def]
  unfold cutB
  simp only [bsum_append, bsum_cons, bsum_nil, loop_psplit_eval, cut_pstate2_eval,
    CAsn.outB_ofB, CAsn.inB_ofB]
  simp only [← FT.sum_basis, ← FT.sum_fin]
  simp only [FT.sum_mul_left,
    FT.sum_comm (FT.basis (Z.ports false)) (FT.basis (ctxPorts true Γ)),
    FT.sum_comm (FT.fin rp) (FT.basis (ctxPorts true Γ)),
    FT.sum_comm (FT.fin rq) (FT.basis (ctxPorts true Γ)),
    FT.sum_comm (FT.basis (Z.ports false)) (FT.basis (ctxPorts false Γ)),
    FT.sum_comm (FT.fin rp) (FT.basis (ctxPorts false Γ)),
    FT.sum_comm (FT.fin rq) (FT.basis (ctxPorts false Γ)),
    FT.sum_comm (FT.basis (Z.ports false)) (FT.basis (Z.ports true)),
    FT.sum_comm (FT.fin rp) (FT.basis (Z.ports true)),
    FT.sum_comm (FT.fin rq) (FT.basis (Z.ports true)),
    FT.sum_comm (FT.fin rp) (FT.basis (Z.ports false)),
    FT.sum_comm (FT.fin rq) (FT.basis (Z.ports false)),
    FT.sum_comm (FT.fin rq) (FT.fin rp)]
  sum_congr_grind

end Open

theorem loopTP_cut {Γ Γq Γp : Ctx} (s : Split Γ Γq Γp) {A Z : Ty} {rp sp rq sq : Nat}
    (P : Circuit (inputs Γp A ++ [rp]) (outputs Γp A ++ [sp]))
    (Qc : Circuit (inputs Γq (.arr A Z) ++ [rq]) (outputs Γq (.arr A Z) ++ [sq]))
    (hP : CausC K P) (hQ : CausC K Qc) :
    LoopTP (A.ports false)
      ((cutOpen (Tn := A.ports false) (Tp := A.ports true) (Zn := Z.ports false)
        (Zp := Z.ports true) s P Qc).denote : Mat K _ _) := by
  intro τ ks
  show loop_S (A.ports false) _ τ ks = 1
  have hY := cut_st _ (hQ (CStates.pl s (leafCS Γ (loop_psplit (loop_psplit τ).1).1))
      (loop_psplit τ).2.2.1.m ((pr_dlt _).trans (loop_psplit τ).2.2.1.tr)) _
    (chanSt_st A (Chans.idc (A.ports true)) ks _
      (hP (CStates.pr s (leafCS Γ (loop_psplit (loop_psplit τ).1).1)) (loop_psplit τ).2.1.m
        ((pr_dlt _).trans (loop_psplit τ).2.1.tr)))
  have h1 := (TObj Z).pair hY (leafTe_te Z (loop_psplit (loop_psplit τ).1).2)
  rw [cut_core] at h1
  refine Eq.trans ?_ h1
  rw [loop_S_kfirst]
  simp only [← FT.sum_basis]
  rw [FT.sum_swap22]
  simp only [cut_loopQ s P Qc τ, cut_work]
  unfold pr leafTe
  simp only [FT.sum_prod, K_ite_mul, K_one_mul, K_zero_mul, K_mul_ite, K_mul_zero,
    FT.sum_ite_const, FT.sum_ite_eq']
  simp only [FT.sum_mul_left, FT.sum_mul_right,
    FT.sum_comm (FT.basis (A.ports false)) (FT.basis (Z.ports true)),
    FT.sum_comm (FT.basis (A.ports false)) (FT.basis (Z.ports false)),
    FT.sum_comm (FT.basis (A.ports false)) (CF Γ),
    FT.sum_comm (CF Γ) (FT.basis (Z.ports true)),
    FT.sum_comm (CF Γ) (FT.basis (Z.ports false))]
  sum_congr_grind


/-! ## Packed work of a closed cut -/

/-- Encode `[a, b] ++ Bs → [a·b·Π Bs]` (inverse of `dec3`). -/
def enc3 {a b : Nat} {Bs : Ports} (p : Basis (a :: b :: Bs)) : Fin (a * b * Bs.prod) :=
  (Basis.regroup (xs := a :: b :: Bs) (ys := [a * b * Bs.prod])
    (by simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc]) p).1

theorem dec3_enc3 {a b : Nat} {Bs : Ports} (p : Basis (a :: b :: Bs)) : dec3 (enc3 p) = p :=
  Basis.regroup_symm _ p

theorem enc3_dec3 {a b : Nat} {Bs : Ports} (z : Fin (a * b * Bs.prod)) : enc3 (dec3 z) = z :=
  congrArg Prod.fst (Basis.regroup_symm (xs := [a * b * Bs.prod]) (ys := a :: b :: Bs)
    (by simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc])
    ((z, ()) : Basis [a * b * Bs.prod]))

omit [CliffordT K] in
theorem fsum_dec3 {a b : Nat} {Bs : Ports} (f : Fin (a * b * Bs.prod) → K) :
    (FT.fin (a * b * Bs.prod)).sum f =
      (FT.fin a).sum (fun i => (FT.fin b).sum (fun j => (FT.basis Bs).sum (fun k =>
        f (enc3 (i, (j, k)))))) := by
  rw [FT.sum_bij (K := K) ((FT.fin a).prod ((FT.fin b).prod (FT.basis Bs))) (FT.fin _)
    (fun p => enc3 (p.1, (p.2.1, p.2.2))) dec3 dec3_enc3 enc3_dec3 f]
  simp only [FT.sum_prod]

omit [CliffordT K] in
/-- **Trace-one work states on `[a·b·Π Bs]` are generated by products.** -/
theorem dec3_bipolar {a b : Nat} {Bs : Ports} (X : DT K (FT.fin (a * b * Bs.prod)))
    (hX : pr X dlt = 1) (E : DT K (FT.fin (a * b * Bs.prod)))
    (hE : ∀ (σ₁ : DT K (FT.fin a)) (σ₂ : DT K (FT.fin b)) (σ₃ : DT K (FT.basis Bs)),
      pr σ₁ dlt = 1 → pr σ₂ dlt = 1 → pr σ₃ dlt = 1 →
      pr (fun z z' => σ₁ (dec3 z).1 (dec3 z').1 * σ₂ (dec3 z).2.1 (dec3 z').2.1 *
        σ₃ (dec3 z).2.2 (dec3 z').2.2 : DT K (FT.fin (a * b * Bs.prod))) E = 1) :
    pr X E = 1 := by
  let D : FT := ((FT.fin a).prod (FT.fin b)).prod (FT.basis Bs)
  let e : Fin (a * b * Bs.prod) → D.T := fun z => (((dec3 z).1, (dec3 z).2.1), (dec3 z).2.2)
  let e' : D.T → Fin (a * b * Bs.prod) := fun p => enc3 (p.1.1, (p.1.2, p.2))
  have h₁ : ∀ z, e' (e z) = z := enc3_dec3
  have h₂ : ∀ p, e (e' p) = p := fun p => by
    show (((dec3 (e' p)).1, (dec3 (e' p)).2.1), (dec3 (e' p)).2.2) = p
    rw [show e' p = enc3 (p.1.1, (p.1.2, p.2)) from rfl, dec3_enc3]
  have hpp : pullDT (A := D) (B := FT.fin _) e (pullDT (A := FT.fin _) (B := D) e' E) = E :=
    pullDT_pullDT (A := FT.fin _) (B := D) e e' h₁ E
  have key : pullDT (A := FT.fin _) (B := D) e' E = dlt := by
    refine (contrR_dlt_iff (A := (FT.fin a).prod (FT.fin b)) (B := FT.basis Bs) _).1
      fun σ₃ h₃ => ?_
    refine (contrR_dlt_iff (A := FT.fin a) (B := FT.fin b) _).1 fun σ₂ h₂' => ?_
    refine (eq_dlt_iff _).1 fun σ₁ h₁' => ?_
    rw [pr_contrR, pr_comm, pr_contrR, pr_comm]
    have e1 := pr_pullDT (K := K) (A := FT.fin _) (B := D) e e' h₁ h₂
      (pullDT (A := D) (B := FT.fin _) e (tp (tp σ₁ σ₂) σ₃)) E
    rw [pullDT_pullDT (A := D) (B := FT.fin _) e' e h₂] at e1
    rw [e1]
    exact hE σ₁ σ₂ σ₃ h₁' h₂' h₃
  have hE' : E = dlt := by
    rw [← hpp, key]
    exact pullDT_dlt _ fun z z' h => by rw [← h₁ z, h, h₁]
  rw [hE']
  exact hX

/-- **Packed work registers `[r₁·r₂·Π Bs]`**: product work states suffice. -/
theorem causC_of_dec3 {Γ : Ctx} {a : Ty} {r₁ r₂ sw : Nat} {Bs : Ports}
    (c : Circuit (inputs Γ a ++ [r₁ * r₂ * Bs.prod]) (outputs Γ a ++ [sw]))
    (h : ∀ (σ : CStates K Γ) (σ₁ : DT K (FT.fin r₁)) (σ₂ : DT K (FT.fin r₂))
      (σ₃ : DT K (FT.basis Bs)), pr σ₁ dlt = 1 → pr σ₂ dlt = 1 → pr σ₃ dlt = 1 →
      St a (outC c σ (fun z z' => σ₁ (dec3 z).1 (dec3 z').1 * σ₂ (dec3 z).2.1 (dec3 z').2.1 *
        σ₃ (dec3 z).2.2 (dec3 z').2.2))) : CausC K c := by
  intro σ σR hR
  refine (TObj a).gen (fun g => ∃ (σ₁ : DT K (FT.fin r₁)) (σ₂ : DT K (FT.fin r₂))
      (σ₃ : DT K (FT.basis Bs)), pr σ₁ dlt = 1 ∧ pr σ₂ dlt = 1 ∧ pr σ₃ dlt = 1 ∧
      g = fun z z' => σ₁ (dec3 z).1 (dec3 z').1 * σ₂ (dec3 z).2.1 (dec3 z').2.1 *
        σ₃ (dec3 z).2.2 (dec3 z').2.2) (fun X => outC c σ X)
    (fun β β' z z' => (CF Γ).sum (fun ρ => (CF Γ).sum (fun ρ' =>
      wk c (ρ, β) (ρ', β') z z' * σ.eval ρ ρ')))
    (fun X β β' => outC_lin c σ X β β') ?_ σR ?_
  · rintro g ⟨σ₁, σ₂, σ₃, h₁, h₂, h₃, rfl⟩
    exact h σ σ₁ σ₂ σ₃ h₁ h₂ h₃
  · intro E hE
    exact dec3_bipolar σR hR E fun σ₁ σ₂ σ₃ h₁ h₂ h₃ => hE _ ⟨σ₁, σ₂, σ₃, h₁, h₂, h₃, rfl⟩

section Closed
variable {Γ Γq Γp : Ctx} (s : Split Γ Γq Γp) {A Z : Ty} {rp sp rq sq : Nat}
  (P : Circuit (inputs Γp A ++ [rp]) (outputs Γp A ++ [sp]))
  (Qc : Circuit (inputs Γq (.arr A Z) ++ [rq]) (outputs Γq (.arr A Z) ++ [sq]))

/-- Entries of a closed cut: the open cut traced over the pending block, the identity on the
borrowed wires. -/
def CutClosed (C : Circuit (inputs Γ Z ++ [rp * rq * (borrow (A.ports false)).prod])
    (outputs Γ Z ++ [sp * sq * (borrow (A.ports false)).prod])) : Prop :=
  ∀ (ρ : CAsn Γ) (ζ : Asn Z) (w : Basis [sp * sq * (borrow (A.ports false)).prod])
    (z : Basis [rp * rq * (borrow (A.ports false)).prod]),
    (C.denote : Mat K _ _) (append (outState Γ Z ρ ζ) w) (append (inState Γ Z ρ ζ) z) =
      if (dec3 w.1).2.2 = (dec3 z.1).2.2 then
        (FT.basis (A.ports false)).sum (fun t => cutM s P Qc
          (append t (append (append (CAsn.outB Γ ρ) ζ.1)
            (((dec3 w.1).1, ((dec3 w.1).2.1, ())) : Basis [sp, sq])))
          (append t (append (append (CAsn.inB Γ ρ) ζ.2)
            (((dec3 z.1).1, ((dec3 z.1).2.1, ())) : Basis [rp, rq]))))
      else 0

theorem cutClosed_ofCut
    (hL : ClosesLegal K (A.ports false)
      (cutOpen (Tn := A.ports false) (Tp := A.ports true) (Zn := Z.ports false)
        (Zp := Z.ports true) s P Qc)) :
    CutClosed (K := K) s P Qc (Compiled.ofCut (Z := Z)
      (cutOpen (Tn := A.ports false) (Tp := A.ports true) (Zn := Z.ports false)
        (Zp := Z.ports true) s P Qc)).circ := by
  intro ρ ζ w z
  obtain ⟨w, ⟨⟩⟩ := w
  obtain ⟨z, ⟨⟩⟩ := z
  exact ((regroup_sandwich_apply _ _ (closeAll (A.ports false) _) _ _).trans
    (mat_congr _ (regroup_dec3 _ (outState Γ Z ρ ζ) w) (regroup_dec3 _ (inState Γ Z ρ ζ) z))).trans
    (closeAll_apply (A.ports false) _ hL _ _ _ _)

theorem cut_closed_ch
    (C : Circuit (inputs Γ Z ++ [rp * rq * (borrow (A.ports false)).prod])
      (outputs Γ Z ++ [sp * sq * (borrow (A.ports false)).prod]))
    (hC : CutClosed (K := K) s P Qc C)
    (σ₁ : DT K (FT.fin rp)) (σ₂ : DT K (FT.fin rq)) (σ₃ : DT K (FT.basis (borrow (A.ports false))))
    (h₃ : pr σ₃ dlt = 1) (ρ ρ' : CAsn Γ) (ζ ζ' : Asn Z) :
    ch C (fun z z' => σ₁ (dec3 z).1 (dec3 z').1 * σ₂ (dec3 z).2.1 (dec3 z').2.1 *
        σ₃ (dec3 z).2.2 (dec3 z').2.2) (ρ, ζ) (ρ', ζ') =
      (FT.basis (A.ports false)).sum (fun t => (FT.basis (A.ports false)).sum (fun t' =>
        cutB s P Qc σ₁ σ₂ ρ ρ' t t' t t' ζ ζ')) := by
  refine Eq.trans ?_ ((congrArg (· * _) ((pr_dlt σ₃).symm.trans h₃)).trans (K_one_mul _))
  unfold CutClosed at hC
  unfold ch
  simp only [hC]
  simp only [← FT.sum_fin, fsum_dec3, dec3_enc3]
  simp only [Mat.star_ite, star_zero, K_ite_mul, K_mul_ite, K_zero_mul, K_mul_zero,
    FT.sum_ite_eq, FT.sum_ite_const, cut_sum_mul_star]
  unfold cutB
  simp only [FT.sum_mul_left, FT.sum_mul_right,
    FT.sum_comm (FT.fin rp) (FT.basis (A.ports false)),
    FT.sum_comm (FT.fin rq) (FT.basis (A.ports false)),
    FT.sum_comm (FT.fin sp) (FT.basis (A.ports false)),
    FT.sum_comm (FT.fin sq) (FT.basis (A.ports false)),
    FT.sum_comm (FT.basis (borrow (A.ports false))) (FT.basis (A.ports false)),
    FT.sum_comm (FT.fin rq) (FT.fin rp),
    FT.sum_comm (FT.basis (borrow (A.ports false))) (FT.fin rp),
    FT.sum_comm (FT.basis (borrow (A.ports false))) (FT.fin rq),
    FT.sum_comm (FT.fin sp) (FT.basis (borrow (A.ports false))),
    FT.sum_comm (FT.fin sq) (FT.basis (borrow (A.ports false)))]
  sum_congr_grind

/-- The output of a closed cut on product work states. -/
theorem cut_closed_outC
    (C : Circuit (inputs Γ Z ++ [rp * rq * (borrow (A.ports false)).prod])
      (outputs Γ Z ++ [sp * sq * (borrow (A.ports false)).prod]))
    (hC : CutClosed (K := K) s P Qc C) (σ : CStates K Γ)
    (σ₁ : DT K (FT.fin rp)) (σ₂ : DT K (FT.fin rq)) (σ₃ : DT K (FT.basis (borrow (A.ports false))))
    (h₃ : pr σ₃ dlt = 1) :
    outC C σ (fun z z' => σ₁ (dec3 z).1 (dec3 z').1 * σ₂ (dec3 z).2.1 (dec3 z').2.1 *
        σ₃ (dec3 z).2.2 (dec3 z').2.2) =
      contrL (pullDT (A := AF (.arr A Z)) (B := (AF A).prod (AF Z)) (ajoin A Z)
          (outC Qc (CStates.pl s σ) σ₂))
        (chanSt (Chans.idc (A.ports true)) (Chans.idc (A.ports false))
          (outC P (CStates.pr s σ) σ₁)) := by
  rw [cut_core s P Qc σ σ₁ σ₂ (Chans.idc (A.ports false))]
  funext ζ ζ'
  rw [outC_apply]
  refine FT.sum_congr _ fun ρ => FT.sum_congr _ fun ρ' => ?_
  rw [cut_closed_ch s P Qc C hC σ₁ σ₂ σ₃ h₃]
  refine (Lean.Grind.CommRing.mul_comm _ _).trans (congrArg (σ.eval ρ ρ' * ·) ?_)
  simp only [cut_work, Chans.idc_eval, cut_ite_and]
  simp only [FT.sum_ite_const, FT.sum_ite_eq]

end Closed

theorem causC_ofCut {Γ Γq Γp : Ctx} (s : Split Γ Γq Γp) {A Z : Ty} {rp sp rq sq : Nat}
    (P : Circuit (inputs Γp A ++ [rp]) (outputs Γp A ++ [sp]))
    (Qc : Circuit (inputs Γq (.arr A Z) ++ [rq]) (outputs Γq (.arr A Z) ++ [sq]))
    (hP : CausC K P) (hQ : CausC K Qc)
    (hL : ClosesLegal K (A.ports false)
      (cutOpen (Tn := A.ports false) (Tp := A.ports true) (Zn := Z.ports false)
        (Zp := Z.ports true) s P Qc)) :
    CausC K (Compiled.ofCut (Z := Z)
      (cutOpen (Tn := A.ports false) (Tp := A.ports true) (Zn := Z.ports false)
        (Zp := Z.ports true) s P Qc)).circ := by
  refine causC_of_dec3 (r₁ := rp) (r₂ := rq) (Bs := borrow (A.ports false))
    (sw := sp * sq * (borrow (A.ports false)).prod) _ fun σ σ₁ σ₂ σ₃ h₁ h₂ h₃ => ?_
  rw [cut_closed_outC s P Qc _ (cutClosed_ofCut s P Qc hL) σ σ₁ σ₂ σ₃ h₃]
  exact cut_st _ (hQ _ _ h₂) _ (chanSt_st A _ _ _ (hP _ _ h₁))

end

end Caus
end Qif
