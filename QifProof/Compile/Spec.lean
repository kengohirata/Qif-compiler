import QifProof.Compile.Apply

/-!
# The compile specification, rule by rule

`Compiled.Spec v T` is eq. (1) of `qif-machine.tex` in entry form: the work register is
non-empty and, on a zero work input, `v.circ` outputs zero work and acts on the program ports
as the tensor `T` (read as the map `Γ⁺ A⁻ → Γ⁻ A⁺`):

`⟨Γ⁻ A⁺, w| C |Γ⁺ A⁻, 0⟩ = δ_{w,0} · T`.

Each combinator of `Qif/Compile.lean` maps specs of its children to the spec of the semantic
clause of `sem` (`QifProof/Semantics/Pure.lean`).
-/

namespace Qif

open Basis (split append flat)
open scoped Mat
open Sim (flat_append flat_regroup)
open Circuit

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- The basis state `Γ⁺ A⁻` of an assignment. -/
def inState (Γ : Ctx) (a : Ty) (ρ : CAsn Γ) (β : Asn a) : Basis (inputs Γ a) :=
  append (CAsn.inB Γ ρ) β.2

/-- The basis state `Γ⁻ A⁺` of an assignment. -/
def outState (Γ : Ctx) (a : Ty) (ρ : CAsn Γ) (β : Asn a) : Basis (outputs Γ a) :=
  append (CAsn.outB Γ ρ) β.1

/-- **The compile specification** (eq. 1, entrywise). -/
def Compiled.Spec {Γ : Ctx} {a : Ty} (v : Compiled Γ a) (T : CAsn Γ → Asn a → K) : Prop :=
  0 < v.r ∧ ∀ (ρ : CAsn Γ) (β : Asn a) (w : Fin v.s) (z : Fin v.r), z.val = 0 →
    (v.circ.denote : Mat K (inputs Γ a ++ [v.r]) (outputs Γ a ++ [v.s]))
      (append (outState Γ a ρ β) (w, ())) (append (inState Γ a ρ β) (z, ())) =
      if w.val = 0 then T ρ β else 0

/-- A specification only depends on the tensor. -/
theorem Compiled.Spec.congr {Γ : Ctx} {a : Ty} {v : Compiled Γ a} {T T' : CAsn Γ → Asn a → K}
    (h : v.Spec T) (e : ∀ ρ β, T ρ β = T' ρ β) : v.Spec T' :=
  ⟨h.1, fun ρ β w z hz => by rw [h.2 ρ β w z hz, e]⟩

/-! ## Values without work -/

theorem ofCore_apply {Γ : Ctx} {a : Ty} (c : Circuit (inputs Γ a) (outputs Γ a))
    (Y : Basis (outputs Γ a)) (X : Basis (inputs Γ a)) (w : Fin (Compiled.ofCore c).s)
    (z : Fin (Compiled.ofCore c).r) :
    ((Compiled.ofCore c).circ.denote : Mat K (inputs Γ a ++ [(Compiled.ofCore c).r])
        (outputs Γ a ++ [(Compiled.ofCore c).s]))
        (append Y (w, ())) (append X (z, ())) = (c.denote : Mat K _ _) Y X := by
  have : w = z := Subsingleton.elim (α := Fin 1) _ _
  subst this
  show (c.denote ⊗ₖ Mat.id [1] : Mat K _ _) (append Y (w, ())) (append X (w, ())) = _
  rw [Mat.kron_apply_append, Mat.id_apply]
  simp

theorem Compiled.ofCore_spec {Γ : Ctx} {a : Ty} (c : Circuit (inputs Γ a) (outputs Γ a))
    (T : CAsn Γ → Asn a → K)
    (h : ∀ ρ β, (c.denote : Mat K _ _) (outState Γ a ρ β) (inState Γ a ρ β) = T ρ β) :
    (Compiled.ofCore c).Spec T := by
  refine ⟨Nat.one_pos, fun ρ β w z _ => ?_⟩
  rw [ofCore_apply, h]
  have : w.val = 0 := Nat.lt_one_iff.mp (w.isLt : w.val < 1)
  simp [this]

/-! ## Leaves -/

theorem varV_spec (a : Ty) (hA : Mode.admits .q a = true) :
    (Compiled.varV a).Spec (sem (K := K) (.var a hA)) := by
  refine Compiled.ofCore_spec _ _ (fun ρ β => ?_)
  refine (shuffle_apply _ _ _ _ _ _).trans ?_
  rw [shuffleFn_eq (xs := inputs [a] a) (ys := outputs [a] a) (y := append (append β.2 ()) ρ.1.1)
    (ρ.1.1, β.2, ())
    (by simp only [inState, CAsn.inB]; flat_arith) (by flat_arith)]
  simp only [outState, CAsn.outB, sem]
  dsimp only [ctxPorts, outputs]
  simp only [Basis.append_inj, Prod.ext_iff]
  by_cases h1 : β.1 = ρ.1.1 <;> by_cases h2 : β.2 = ρ.1.2 <;> simp [h1, h2, eq_comm]

theorem unitV_spec : (Compiled.unitV).Spec (sem (K := K) (Term.unit : Term .q [] .one)) :=
  Compiled.ofCore_spec _ _ (fun _ _ => by
    show (Mat.id [] : Mat K [] []) () () = 1
    simp [Mat.id_apply])

end

section
variable {K : Type} [Scalar K] [CliffordT K]

/-! ## Parallel composition -/

omit [CliffordT K] in
theorem mul_congr' {a b c d : K} (h₁ : a = b) (h₂ : c = d) : a * c = b * d := h₁ ▸ h₂ ▸ rfl

theorem pairV_spec {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (s : Split Γ Γ₁ Γ₂) {v₁ : Compiled Γ₁ a}
    {v₂ : Compiled Γ₂ b} {T₁ : CAsn Γ₁ → Asn a → K} {T₂ : CAsn Γ₂ → Asn b → K}
    (h₁ : v₁.Spec T₁) (h₂ : v₂.Spec T₂) :
    (Compiled.pairV s v₁ v₂).Spec (fun ρ β =>
      T₁ (s.pl ρ) ((split β.1).1, (split β.2).1) * T₂ (s.pr ρ) ((split β.1).2, (split β.2).2)) := by
  refine ⟨Nat.mul_pos h₁.1 h₂.1, fun ρ β w z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := unpk_zero hz
  exact (parallel_apply' s v₁.circ v₂.circ ρ β.2 β.1 w z).trans
    ((mul_congr' (h₁.2 _ ((split β.1).1, (split β.2).1) _ _ hz1)
      (h₂.2 _ ((split β.1).2, (split β.2).2) _ _ hz2)).trans (ite_unpk_mul w _ _))

theorem seqV_spec {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (s : Split Γ Γ₁ Γ₂) {v₁ : Compiled Γ₁ a}
    {v₂ : Compiled Γ₂ b} {T₁ : CAsn Γ₁ → Asn a → K} {T₂ : CAsn Γ₂ → Asn b → K}
    (h₁ : v₁.Spec T₁) (h₂ : v₂.Spec T₂) :
    (Compiled.seqV s v₁ v₂).Spec (fun ρ β =>
      T₁ (s.pl ρ) ((split β.1).1, (split β.2).1) * T₂ (s.pr ρ) ((split β.1).2, (split β.2).2)) := by
  refine ⟨Nat.mul_pos h₁.1 h₂.1, fun ρ β w z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := unpk_zero hz
  exact (parallel_apply' s v₁.circ v₂.circ ρ β.2 β.1 w z).trans
    ((mul_congr' (h₁.2 _ ((split β.1).1, (split β.2).1) _ _ hz1)
      (h₂.2 _ ((split β.1).2, (split β.2).2) _ _ hz2)).trans (ite_unpk_mul w _ _))

theorem letUnitV_spec {Γ Γ₁ Γ₂ : Ctx} {c : Ty} (s : Split Γ Γ₁ Γ₂) {v₁ : Compiled Γ₁ .one}
    {v₂ : Compiled Γ₂ c} {T₁ : CAsn Γ₁ → Asn .one → K} {T₂ : CAsn Γ₂ → Asn c → K}
    (h₁ : v₁.Spec T₁) (h₂ : v₂.Spec T₂) :
    (Compiled.letUnitV s v₁ v₂).Spec (fun ρ β => T₁ (s.pl ρ) ((), ()) * T₂ (s.pr ρ) β) := by
  refine ⟨Nat.mul_pos h₁.1 h₂.1, fun ρ β w z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := unpk_zero hz
  exact (parallel_apply' s v₁.circ v₂.circ ρ β.2 β.1 w z).trans
    ((mul_congr' (h₁.2 _ ((), ()) _ _ hz1) (h₂.2 _ β _ _ hz2)).trans (ite_unpk_mul w _ _))

/-! ## Relabellings -/

theorem Circuit.Routes.mul_post' {xs ys zs : Ports} {c : Circuit xs ys} {σ τ}
    (h : Routes c σ τ) (N : Mat K zs xs) (y : Basis ys) (z : Basis zs) :
    (c.denote ⬝ N) y z = N (τ y) z :=
  h.mul_post N (h.inv_r y) z

omit [Scalar K] [CliffordT K] in
theorem mat_congr {xs ys : Ports} (M : Mat K xs ys) {y y' : Basis ys} {x x' : Basis xs}
    (hy : y = y') (hx : x = x') : M y x = M y' x' := hy ▸ hx ▸ rfl

theorem mul_add_inj {P a b c d : Nat} (hb : b < P) (hd : d < P) (h : a * P + b = c * P + d) :
    a = c ∧ b = d := by
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have e₁ : ∀ x y, y < P → (x * P + y) / P = x := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hy, Nat.zero_add]
  have e₂ : ∀ x y, y < P → (x * P + y) % P = y := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  exact ⟨by rw [← e₁ a b hb, h, e₁ c d hd], by rw [← e₂ a b hb, h, e₂ c d hd]⟩


theorem reshape_core_apply {X X' Y Y' : Ports} {r s : Nat} (c : Circuit (X' ++ [r]) (Y' ++ [s]))
    (pre : Circuit X X') (post : Circuit Y' Y) {σ : Basis X → Basis X'} {τ π κ}
    (hpre : Routes pre σ τ) (hpost : Routes post π κ)
    (y : Basis Y) (x : Basis X) (y' : Basis Y') (hY : π y' = y) (w : Fin s) (z : Fin r) :
    ((Circuit.par pre (Circuit.id [r]) ⨾ c ⨾ Circuit.par post (Circuit.id [s])).denote :
        Mat K (X ++ [r]) (Y ++ [s])) (append y (w, ())) (append x (z, ())) =
      (c.denote : Mat K _ _) (append y' (w, ())) (append (σ x) (z, ())) := by
  simp only [denote_comp]
  rw [(hpre.par Routes.id).mul_pre, (hpost.par Routes.id).mul_post (y' := append y' (w, ())) _
    (by simp only [Basis.split_append, hY])]
  simp only [Basis.split_append]

theorem reshape_apply {Γ Δ : Ctx} {a b : Ty} (v : Compiled Γ a)
    (pre : Circuit (inputs Δ b) (inputs Γ a)) (post : Circuit (outputs Γ a) (outputs Δ b))
    {σ : Basis (inputs Δ b) → Basis (inputs Γ a)} {τ π κ}
    (hpre : Routes pre σ τ) (hpost : Routes post π κ)
    (Y : Basis (outputs Δ b)) (X : Basis (inputs Δ b)) (Y' : Basis (outputs Γ a)) (hY : π Y' = Y)
    (w : Fin v.s) (z : Fin v.r) :
    ((v.reshape pre post).circ.denote : Mat K (inputs Δ b ++ [v.r]) (outputs Δ b ++ [v.s]))
        (append Y (w, ())) (append X (z, ())) =
      (v.circ.denote : Mat K (inputs Γ a ++ [v.r]) (outputs Γ a ++ [v.s]))
        (append Y' (w, ())) (append (σ X) (z, ())) :=
  reshape_core_apply v.circ pre post hpre hpost Y X Y' hY w z

theorem reshape_spec {Γ Δ : Ctx} {a b : Ty} {v : Compiled Γ a} {T : CAsn Γ → Asn a → K}
    (h : v.Spec T) (pre : Circuit (inputs Δ b) (inputs Γ a))
    (post : Circuit (outputs Γ a) (outputs Δ b))
    {σ : Basis (inputs Δ b) → Basis (inputs Γ a)} {τ π κ}
    (hpre : Routes pre σ τ) (hpost : Routes post π κ) (f : CAsn Δ → Asn b → CAsn Γ × Asn a)
    (hX : ∀ ρ β, σ (inState Δ b ρ β) = inState Γ a (f ρ β).1 (f ρ β).2)
    (hY : ∀ ρ β, π (outState Γ a (f ρ β).1 (f ρ β).2) = outState Δ b ρ β) :
    (v.reshape pre post).Spec (fun ρ β => T (f ρ β).1 (f ρ β).2) := by
  refine ⟨h.1, fun ρ β w z hz => ?_⟩
  rw [reshape_apply v pre post hpre hpost _ _ _ (hY ρ β) w z, hX]
  exact h.2 _ _ w z hz

theorem awaitV_spec {Γ : Ctx} {a b : Ty} {v : Compiled Γ (.seq a b)} {T : CAsn Γ → Asn (.seq a b) → K}
    (h : v.Spec T) : (Compiled.awaitV v).Spec (fun ρ β => T ρ β) := h

theorem exchV_spec {Γ Δ : Ctx} {a : Ty} (e : Exchange Γ Δ) {v : Compiled Γ a}
    {T : CAsn Γ → Asn a → K} (h : v.Spec T) :
    (Compiled.exchV e v).Spec (fun ρ β => T (e.act ρ) β) := by
  obtain ⟨σ₁, τ₁, h₁, hσ₁⟩ := routeExch_routes true e
  obtain ⟨σ₂, τ₂, h₂, hσ₂⟩ := routeExch_routes false e
  refine reshape_spec h _ _ (h₁.adjoint.par Routes.id) (h₂.par Routes.id) (fun ρ β => (e.act ρ, β))
    (fun ρ β => ?_) (fun ρ β => ?_)
  · simp only [inState, Basis.split_append]
    rw [show CAsn.inB Δ ρ = σ₁ (CAsn.pB true Γ (e.act ρ)) from (hσ₁ ρ).symm, h₁.inv_l]
    rfl
  · simp only [outState, Basis.split_append]
    rw [show CAsn.outB Γ (e.act ρ) = CAsn.pB false Γ (e.act ρ) from rfl, hσ₂ ρ]
    rfl

theorem reshape_spec' {Γ Δ : Ctx} {a b : Ty} {v : Compiled Γ a} {T : CAsn Γ → Asn a → K}
    (h : v.Spec T) (pre : Circuit (inputs Δ b) (inputs Γ a))
    (post : Circuit (outputs Γ a) (outputs Δ b))
    {σ : Basis (inputs Δ b) → Basis (inputs Γ a)} {π}
    (hpre : ∃ τ, Routes pre σ τ) (hpost : ∃ κ, Routes post π κ)
    (f : CAsn Δ → Asn b → CAsn Γ × Asn a)
    (hX : ∀ ρ β, σ (inState Δ b ρ β) = inState Γ a (f ρ β).1 (f ρ β).2)
    (hY : ∀ ρ β, π (outState Γ a (f ρ β).1 (f ρ β).2) = outState Δ b ρ β) :
    (v.reshape pre post).Spec (fun ρ β => T (f ρ β).1 (f ρ β).2) :=
  let ⟨_, hpre⟩ := hpre
  let ⟨_, hpost⟩ := hpost
  reshape_spec h pre post hpre hpost f hX hY

theorem lamV_spec {Γ : Ctx} {a b : Ty} {v : Compiled (a :: Γ) b} {T : CAsn (a :: Γ) → Asn b → K}
    (h : v.Spec T) :
    (Compiled.lamV v).Spec (fun ρ β =>
      T (((split β.2).1, (split β.1).1), ρ) ((split β.1).2, (split β.2).2)) := by
  refine reshape_spec' h _ _ (shuffle_routes _ _ _ _) (shuffle_routes _ _ _ _)
    (fun ρ (β : Asn (.arr a b)) => ((((split β.2).1, (split β.1).1), ρ), ((split β.1).2, (split β.2).2)))
    (fun ρ β => ?_) (fun ρ β => ?_)
  · refine shuffleFn_eq (CAsn.inB Γ ρ, (split β.2).1, (split β.2).2, ()) ?_ ?_
    · have := Basis.flat_split (xs := a.ports true) (ys := b.ports false) β.2
      dsimp only [inState]; flat_arith
    · dsimp only [inState]; flat_arith
  · refine shuffleFn_eq ((split β.1).1, CAsn.outB Γ ρ, (split β.1).2, ()) ?_ ?_
    · dsimp only [outState]; flat_arith
    · have := Basis.flat_split (xs := a.ports false) (ys := b.ports true) β.1
      dsimp only [outState]; flat_arith

theorem exposeV_spec {Γ : Ctx} {a b c : Ty} {v : Compiled Γ (.arr a (.seq b c))}
    {T : CAsn Γ → Asn (.arr a (.seq b c)) → K} (h : v.Spec T) :
    (Compiled.exposeV v).Spec (fun ρ β => T ρ (Basis.assoc β.1, Basis.assoc β.2)) := by
  refine reshape_spec h _ _ (Routes.recast _) (Routes.recast _)
    (fun ρ (β : Asn (.seq (.arr a b) c)) => (ρ, (Basis.assoc β.1, Basis.assoc β.2))) (fun ρ β => ?_) (fun ρ β => ?_)
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_assoc β.2
    dsimp only [inState]; flat_arith
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_assoc β.1
    dsimp only [outState]; flat_arith

theorem assocLV_spec {Γ : Ctx} {a b c : Ty} {v : Compiled Γ (.seq (.seq a b) c)}
    {T : CAsn Γ → Asn (.seq (.seq a b) c) → K} (h : v.Spec T) :
    (Compiled.assocLV v).Spec (fun ρ β => T ρ (Basis.unassoc β.1, Basis.unassoc β.2)) := by
  refine reshape_spec h _ _ (Routes.recast _) (Routes.recast _)
    (fun ρ (β : Asn (.seq a (.seq b c))) => (ρ, (Basis.unassoc β.1, Basis.unassoc β.2))) (fun ρ β => ?_) (fun ρ β => ?_)
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_unassoc β.2
    dsimp only [inState]; flat_arith
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_unassoc β.1
    dsimp only [outState]; flat_arith

theorem assocRV_spec {Γ : Ctx} {a b c : Ty} {v : Compiled Γ (.seq a (.seq b c))}
    {T : CAsn Γ → Asn (.seq a (.seq b c)) → K} (h : v.Spec T) :
    (Compiled.assocRV v).Spec (fun ρ β => T ρ (Basis.assoc β.1, Basis.assoc β.2)) := by
  refine reshape_spec h _ _ (Routes.recast _) (Routes.recast _)
    (fun ρ (β : Asn (.seq (.seq a b) c)) => (ρ, (Basis.assoc β.1, Basis.assoc β.2))) (fun ρ β => ?_) (fun ρ β => ?_)
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_assoc β.2
    dsimp only [inState]; flat_arith
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_assoc β.1
    dsimp only [outState]; flat_arith

theorem interchV_spec {Γ : Ctx} {a b c d : Ty} {v : Compiled Γ (.tensor (.seq a c) (.seq b d))}
    {T : CAsn Γ → Asn (.tensor (.seq a c) (.seq b d)) → K} (h : v.Spec T) :
    (Compiled.interchV v).Spec (fun ρ β => T ρ (Basis.mid β.1, Basis.mid β.2)) := by
  refine reshape_spec' h _ _ (shuffle_routes _ _ _ _) (shuffle_routes _ _ _ _)
    (fun ρ (β : Asn (.seq (.tensor a b) (.tensor c d))) => (ρ, (Basis.mid β.1, Basis.mid β.2)))
    (fun ρ β => ?_) (fun ρ β => ?_)
  · obtain ⟨p, n⟩ := β
    obtain ⟨n₁, n₂, rfl⟩ : ∃ (x : Basis (a.ports false ++ b.ports false))
        (y : Basis (c.ports false ++ d.ports false)), n = append x y :=
      ⟨_, _, (Basis.append_split n).symm⟩
    obtain ⟨n₁₁, n₁₂, rfl⟩ : ∃ (x : Basis (a.ports false)) (y : Basis (b.ports false)),
        n₁ = append x y := ⟨_, _, (Basis.append_split n₁).symm⟩
    obtain ⟨n₂₁, n₂₂, rfl⟩ : ∃ (x : Basis (c.ports false)) (y : Basis (d.ports false)),
        n₂ = append x y := ⟨_, _, (Basis.append_split n₂).symm⟩
    refine shuffleFn_eq (CAsn.inB Γ ρ, n₁₁, n₁₂, n₂₁, n₂₂, ()) ?_ ?_
    · dsimp only [inState]; flat_arith
    · dsimp only [inState]; rw [Basis.mid_append]; flat_arith
  · obtain ⟨p, n⟩ := β
    obtain ⟨p₁, p₂, rfl⟩ : ∃ (x : Basis (a.ports true ++ b.ports true))
        (y : Basis (c.ports true ++ d.ports true)), p = append x y :=
      ⟨_, _, (Basis.append_split p).symm⟩
    obtain ⟨p₁₁, p₁₂, rfl⟩ : ∃ (x : Basis (a.ports true)) (y : Basis (b.ports true)),
        p₁ = append x y := ⟨_, _, (Basis.append_split p₁).symm⟩
    obtain ⟨p₂₁, p₂₂, rfl⟩ : ∃ (x : Basis (c.ports true)) (y : Basis (d.ports true)),
        p₂ = append x y := ⟨_, _, (Basis.append_split p₂).symm⟩
    refine shuffleFn_eq (CAsn.outB Γ ρ, p₁₁, p₂₁, p₁₂, p₂₂, ()) ?_ ?_
    · dsimp only [outState]; rw [Basis.mid_append]; flat_arith
    · dsimp only [outState]; flat_arith

end

end Qif
