import QifProof.Compile.Spec

/-!
# Compile specification: coherent control (`mux`)

`WorkSpec c M`: on a zero work input the circuit `c` outputs zero work and acts as `M`.  Padding
(`pad`, `padArm`) and work recasts preserve it; the `mux` combinator then evaluates the
control's specification on its `Q` output and selects the arm on that value.
-/

namespace Qif

open Basis (split append flat)
open scoped Mat
open Sim (flat_append flat_regroup)
open Circuit

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- On a zero work input, `c` outputs zero work and acts as `M`. -/
def WorkSpec {X Y : Ports} {r s : Nat} (c : Circuit (X ++ [r]) (Y ++ [s]))
    (M : Basis Y → Basis X → K) : Prop :=
  ∀ (y : Basis Y) (x : Basis X) (w : Fin s) (z : Fin r), z.val = 0 →
    (c.denote : Mat K (X ++ [r]) (Y ++ [s])) (append y (w, ())) (append x (z, ())) =
      if w.val = 0 then M y x else 0

/-- A compiled specification, read on arbitrary basis states. -/
theorem Compiled.Spec.workSpec {Γ : Ctx} {a : Ty} {v : Compiled Γ a} {T : CAsn Γ → Asn a → K}
    (h : v.Spec T) :
    WorkSpec (X := inputs Γ a) (Y := outputs Γ a) v.circ
      (fun y x => T (CAsn.ofB Γ (split x).1 (split y).1) ((split y).2, (split x).2)) := by
  intro y x w z hz
  have := h.2 (CAsn.ofB Γ (split x).1 (split y).1) ((split y).2, (split x).2) w z hz
  simp only [outState, inState, CAsn.outB_ofB, CAsn.inB_ofB] at this
  rw [Basis.append_split (xs := ctxPorts false Γ) (ys := Ty.ports true a) y,
    Basis.append_split (xs := ctxPorts true Γ) (ys := Ty.ports false a) x] at this
  exact this

theorem regroup_append_work {X : Ports} {a b : Nat} (hp : (X ++ [a]).prod = (X ++ [b]).prod)
    (x : Basis X) (z : Fin a) (z' : Fin b) (hz : z'.val = z.val) :
    Basis.regroup hp (append x (z, ())) = append x (z', ()) := by
  have hX : 0 < X.prod := Nat.lt_of_le_of_lt (Nat.zero_le _) (Basis.flat_lt x)
  simp only [List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one] at hp
  have hab : a = b := Nat.eq_of_mul_eq_mul_left hX hp
  subst hab
  rw [Basis.regroup_eq_iff, flat_append, flat_append, Basis.flat_single, Basis.flat_single, hz]

theorem regroup_append_unpk {X : Ports} {a b : Nat}
    (hp : (X ++ [a * b]).prod = ((X ++ [a]) ++ [b]).prod) (x : Basis X) (z : Fin (a * b)) :
    Basis.regroup hp (append x (z, ())) = append (append x ((unpk z).1, ())) ((unpk z).2, ()) := by
  rw [Basis.regroup_eq_iff, flat_append, flat_append, flat_append, Basis.flat_single,
    Basis.flat_single, Basis.flat_single, ← unpk_spec z]
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
  grind

theorem pad_workSpec {X Y : Ports} {rb sb : Nat} (B : Circuit (X ++ [rb]) (Y ++ [sb])) (k : Nat)
    {M : Basis Y → Basis X → K} (hB : WorkSpec B M) : WorkSpec (pad B k) M := by
  intro y x w z hz
  obtain ⟨hz₁, hz₂⟩ := unpk_zero hz
  simp only [pad, denote_comp]
  rw [(Routes.regroup _).mul_pre, Circuit.Routes.mul_post' (Routes.regroup _),
    regroup_append_unpk, regroup_append_unpk, denote_par, Mat.kron_apply_append,
    hB _ _ _ _ hz₁]
  show (if (unpk w).1.val = 0 then M y x else 0) *
    (Mat.id [k] : Mat K [k] [k]) ((unpk w).2, ()) ((unpk z).2, ()) = _
  rw [Mat.id_apply]
  have e : (((unpk w).2, ()) = (((unpk z).2, ()) : Basis [k])) ↔ (unpk w).2.val = 0 := by
    constructor
    · intro h; rw [show (unpk w).2 = (unpk z).2 from congrArg Prod.fst h]; exact hz₂
    · intro h; rw [show (unpk w).2 = (unpk z).2 from Fin.ext (h.trans hz₂.symm)]
  simp only [e, ← unpk_eq_zero_iff w]
  by_cases h1 : (unpk w).1.val = 0 <;> by_cases h2 : (unpk w).2.val = 0 <;> simp [h1, h2]

theorem padArm_workSpec {X Y : Ports} {rb sb : Nat} (r : Nat) (hr : rb * (r / rb) = r)
    (B : Circuit (X ++ [rb]) (Y ++ [sb])) {M : Basis Y → Basis X → K} (hB : WorkSpec B M) :
    WorkSpec (padArm r hr B) M := by
  intro y x w z hz
  simp only [padArm, denote_comp]
  rw [(Routes.recast _).mul_pre]
  have e := regroup_append_work (X := X) (a := r) (b := rb * (r / rb))
    (by simp only [List.prod_append, List.prod_cons, List.prod_nil, hr]) x z
    ⟨z.val, by rw [hr]; exact z.isLt⟩ rfl
  exact (congrArg (fun t => ((B.pad (r / rb)).denote : Mat K _ _) (append y (w, ())) t) e).trans
    (pad_workSpec B (r / rb) hB y x w _ hz)

theorem recast_workSpec {X Y : Ports} {r s s' : Nat} (c : Circuit (X ++ [r]) (Y ++ [s]))
    (h : Y ++ [s] = Y ++ [s']) {M : Basis Y → Basis X → K} (hc : WorkSpec c M) :
    WorkSpec (c ⨾ recast h) M := by
  intro y x w z hz
  have hs : s = s' := by simpa using h
  subst hs
  simp only [denote_comp]
  rw [Circuit.Routes.mul_post' (Routes.recast _), regroup_append_work _ y w w rfl]
  exact hc y x w z hz

/-- The circuit of `muxV`, over arbitrary port lists. -/
def muxCore {Γ Γ₀ Δ : Ctx} (sp : Split Γ Γ₀ Δ) {An Ap : Ports} {rc sc r s : Nat}
    (C : Circuit ((ctxPorts true Γ₀ ++ []) ++ [rc]) ((ctxPorts false Γ₀ ++ [2]) ++ [sc]))
    (A₀ A₁ : Circuit ((ctxPorts true Δ ++ An) ++ [r]) ((ctxPorts false Δ ++ Ap) ++ [s])) :
    Circuit ((ctxPorts true Γ ++ (An ++ [])) ++ [rc * r]) ((ctxPorts false Γ ++ (Ap ++ [2])) ++ [sc * s]) :=
  par (par (routeSplit true sp) (Circuit.id (An ++ []))) (unpack rc r) ⨾
  shuffle [ctxPorts true Γ₀, ctxPorts true Δ, An, [rc], [r]] [0, 2] (by blocks) (by blocks) ⨾
  par C (Circuit.id ((ctxPorts true Δ ++ An) ++ [r])) ⨾
  shuffle [ctxPorts false Γ₀, [2], [sc], ctxPorts true Δ, An, [r]] [0, 1, 1, 1, 1]
    (by blocks) (by blocks) ⨾
  par (Circuit.id (ctxPorts false Γ₀ ++ [sc])) (mux A₀ A₁) ⨾
  shuffle [ctxPorts false Γ₀, [sc], ctxPorts false Δ, Ap, [s], [2]] [0, 1, 1, 2]
    (by blocks) (by blocks) ⨾
  par (par (routeSplitInv false sp) (Circuit.id (Ap ++ [2]))) (pack sc s)

omit [Scalar K] [CliffordT K] in
theorem ite_and_zero {α : Type} [Zero α] (p q : Prop) [Decidable p] [Decidable q] (x : α) :
    (if p ∧ q then x else 0) = if p then (if q then x else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem muxCore_apply {Γ Γ₀ Δ : Ctx} (sp : Split Γ Γ₀ Δ) {An Ap : Ports} {rc sc r s : Nat}
    (C : Circuit ((ctxPorts true Γ₀ ++ []) ++ [rc]) ((ctxPorts false Γ₀ ++ [2]) ++ [sc]))
    (A₀ A₁ : Circuit ((ctxPorts true Δ ++ An) ++ [r]) ((ctxPorts false Δ ++ Ap) ++ [s]))
    (ρ : CAsn Γ) (an : Basis An) (ap : Basis Ap) (c' : Fin 2) (w : Fin (sc * s))
    (z : Fin (rc * r)) :
    ((muxCore sp C A₀ A₁).denote : Mat K _ _)
        (append (append (CAsn.outB Γ ρ) (append ap (c', ()))) (w, ()))
        (append (append (CAsn.inB Γ ρ) (append an ())) (z, ())) =
      (C.denote : Mat K _ _) (append (append (CAsn.outB Γ₀ (sp.pl ρ)) (c', ())) ((unpk w).1, ()))
          (append (append (CAsn.inB Γ₀ (sp.pl ρ)) ()) ((unpk z).1, ())) *
        (if c'.val = 0 then
          (A₀.denote : Mat K _ _) (append (append (CAsn.outB Δ (sp.pr ρ)) ap) ((unpk w).2, ()))
            (append (append (CAsn.inB Δ (sp.pr ρ)) an) ((unpk z).2, ()))
        else
          (A₁.denote : Mat K _ _) (append (append (CAsn.outB Δ (sp.pr ρ)) ap) ((unpk w).2, ()))
            (append (append (CAsn.inB Δ (sp.pr ρ)) an) ((unpk z).2, ()))) := by
  obtain ⟨τ₁, hR₁⟩ := routeSplit_routes true sp
  obtain ⟨τ₂, hR₂⟩ := routeSplitInv_routes false sp
  have hpre := (hR₁.par (Routes.id (xs := An ++ []))).par (unpack_routes rc r)
  have hpost := (hR₂.par (Routes.id (xs := Ap ++ [2]))).par (pack_routes sc s)
  unfold muxCore
  simp only [denote_comp]
  rw [hpre.mul_pre, shuffle_mul_pre]
  simp only [Mat.mul_assoc]
  rw [hpost.mul_post (y' := append (append (append (CAsn.outB Γ₀ (sp.pl ρ)) (CAsn.outB Δ (sp.pr ρ)))
    (append ap (c', ()))) ((unpk w).1, ((unpk w).2, ()))) _ (by
      simp only [Basis.split_append]
      rw [show append (CAsn.outB Γ₀ (sp.pl ρ)) (CAsn.outB Δ (sp.pr ρ)) =
        append (CAsn.pB false Γ₀ (sp.pl ρ)) (CAsn.pB false Δ (sp.pr ρ)) from rfl,
        ← routeSplit_pB, hR₂.inv_r, regroup_unpk]
      rfl)]
  rw [shuffle_mul_post (y' := append (append (CAsn.outB Γ₀ (sp.pl ρ)) ((unpk w).1, ()))
    (append (append (append (CAsn.outB Δ (sp.pr ρ)) ap) ((unpk w).2, ())) (c', ()))) _ _ _ _ _
    (shuffleFn_eq (CAsn.outB Γ₀ (sp.pl ρ), ((unpk w).1, ()), CAsn.outB Δ (sp.pr ρ), ap,
      ((unpk w).2, ()), (c', ()), ()) (by flat_arith) (by flat_arith))]
  rw [← Mat.mul_assoc]
  simp only [Basis.split_append]
  rw [regroup_unpk']
  rw [show (sp.route true (CAsn.inB Γ ρ)) =
      append (CAsn.inB Γ₀ (sp.pl ρ)) (CAsn.inB Δ (sp.pr ρ)) from routeSplit_pB true sp ρ]
  rw [shuffleFn_eq (y := append (append (append (CAsn.inB Γ₀ (sp.pl ρ)) ()) ((unpk z).1, ()))
    (append (append (CAsn.inB Δ (sp.pr ρ)) an) ((unpk z).2, ())))
    (CAsn.inB Γ₀ (sp.pl ρ), CAsn.inB Δ (sp.pr ρ), an, ((unpk z).1, ()), ((unpk z).2, ()), ())
    (by have := unpk_spec z; flat_arith) (by flat_arith)]
  rw [Mat.mul_apply, bsum_append]
  simp only [shuffle_mul_pre, denote_par, denote_id, Mat.kron_apply_append, Mat.id_apply, K_mul_ite,
    K_mul_one, K_mul_zero, bsum_ite_eq]
  rw [bsum_append, bsum_append]
  simp only [bsum_single]
  have hσ : ∀ h₁ h₂ (g : Basis (ctxPorts false Γ₀)) (i : Fin 2) (j : Fin sc),
      shuffleFn [ctxPorts false Γ₀, [2], [sc], ctxPorts true Δ, An, [r]] [0, 1, 1, 1, 1]
        (xs := ((ctxPorts false Γ₀ ++ [2]) ++ [sc]) ++ ((ctxPorts true Δ ++ An) ++ [r]))
        (ys := (ctxPorts false Γ₀ ++ [sc]) ++ (((ctxPorts true Δ ++ An) ++ [r]) ++ [2])) h₁ h₂
        (append (append (append g (i, ())) (j, ()))
          (append (append (CAsn.inB Δ (sp.pr ρ)) an) ((unpk z).2, ()))) =
      append (append g (j, ()))
        (append (append (append (CAsn.inB Δ (sp.pr ρ)) an) ((unpk z).2, ())) (i, ())) :=
    fun _ _ g i j => shuffleFn_eq (g, (i, ()), (j, ()), CAsn.inB Δ (sp.pr ρ), an, ((unpk z).2, ()), ())
      (by flat_arith) (by flat_arith)
  simp only [hσ, Mat.kron_apply_append, denote_mux, Mat.id_apply, Basis.append_inj,
    Prod.mk.injEq, and_true, ite_and_zero, K_ite_mul, K_one_mul, K_zero_mul,
    bsum_fsum_comm, bsum_ite_eq', fsum_ite_eq']
  conv => lhs; arg 2; ext i; rw [Mat.mux_apply]
  simp only [K_ite_mul, K_zero_mul, fsum_ite_eq']
  by_cases hc : c'.val = 0
  · have : c' = 0 := Fin.ext hc
    simp only [this, ite_true, Fin.val_zero]
    exact Lean.Grind.CommRing.mul_comm _ _
  · have : c' ≠ 0 := fun e => hc (e ▸ rfl)
    simp only [this, hc, ite_false]
    exact Lean.Grind.CommRing.mul_comm _ _

theorem muxV_spec {Γ Γ₀ Δ : Ctx} {a : Ty} (sp : Split Γ Γ₀ Δ) {vc : Compiled Γ₀ Q}
    {v₀ v₁ : Compiled Δ a} {Tc : CAsn Γ₀ → Asn Q → K} {T₀ T₁ : CAsn Δ → Asn a → K}
    (hc : vc.Spec Tc) (h₀ : v₀.Spec T₀) (h₁ : v₁.Spec T₁) :
    (Compiled.muxV sp vc v₀ v₁).Spec (fun ρ β =>
      Tc (sp.pl ρ) ((split β.1).2, ()) *
        (if (split β.1).2.1 = 0 then T₀ (sp.pr ρ) ((split β.1).1, (split β.2).1)
          else T₁ (sp.pr ρ) ((split β.1).1, (split β.2).1))) := by
  refine ⟨Nat.mul_pos hc.1 (Nat.lcm_pos h₀.1 h₁.1), fun ρ β w z hz => ?_⟩
  obtain ⟨hzc, hza⟩ := unpk_zero hz
  obtain ⟨p, n⟩ := β
  obtain ⟨ap, q, rfl⟩ : ∃ (ap : Basis (a.ports true)) (q : Basis (Ty.ports true Q)),
      p = append ap q := ⟨_, _, (Basis.append_split p).symm⟩
  obtain ⟨an, u, rfl⟩ : ∃ (an : Basis (a.ports false)) (u : Basis (Ty.ports false Q)),
      n = append an u := ⟨_, _, (Basis.append_split n).symm⟩
  have hA₀ := padArm_workSpec (Nat.lcm v₀.r v₁.r) (Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _))
    v₀.circ h₀.workSpec
  have hA₁ := recast_workSpec _ (by rw [mux_work_eq (outputs_prod_pos Δ a) v₀.circ v₁.circ])
    (padArm_workSpec (Nat.lcm v₀.r v₁.r) (Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _))
      v₁.circ h₁.workSpec)
  refine (muxCore_apply sp vc.circ _ _ ρ an ap q.1 w z).trans ?_
  refine (mul_congr' (hc.2 (sp.pl ρ) (q, ()) _ _ hzc)
    (ite_congr rfl (fun _ => hA₀ _ _ _ _ hza) (fun _ => hA₁ _ _ _ _ hza))).trans ?_
  simp only [Basis.split_append, CAsn.ofB_inB_outB]
  by_cases hc0 : q.1.val = 0
  · have : q.1 = 0 := Fin.ext hc0
    simp only [this, ite_true]
    exact ite_unpk_mul w _ _
  · have : q.1 ≠ 0 := fun e => hc0 (e ▸ rfl)
    simp only [hc0, this, ite_false]
    exact ite_unpk_mul w _ _

end

end Qif
