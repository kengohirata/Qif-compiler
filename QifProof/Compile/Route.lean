import QifProof.Semantics.Pure
import QifProof.Sim
import Qif.Compile

/-!
# Routing circuits denote permutation matrices

`Circuit.Routes c σ τ` says that `c` denotes the permutation matrix of the bijection `σ`
(inverse `τ`), over every scalar ring.  Every routing combinator of the compiler (`recast`,
`regroup`, `bswap`, `shuffle`, `routeSplit`, `routeExch`, `pack`/`unpack` and their parallel
and sequential composites) is shown to route, and its permutation is computed on the
structured basis states used by the semantics (`CAsn.inB`/`outB`, `Basis.append`).

Reassociations are regroupings: `regroup h x = y ↔ flat x = flat y` reduces every such claim
to an identity between big-endian flat indices.
-/

namespace Qif

open Basis (split append flat)
open scoped Mat
open Sim (flat_append flat_regroup)


namespace Basis

theorem eq_iff_flat {xs : Ports} {a b : Basis xs} : a = b ↔ flat a = flat b :=
  ⟨fun h => h ▸ rfl, fun h => toFin_injective (Fin.ext h)⟩

theorem regroup_eq_iff {xs ys : Ports} {h : xs.prod = ys.prod} {x : Basis xs} {y : Basis ys} :
    regroup h x = y ↔ flat x = flat y := by
  rw [eq_iff_flat, flat_regroup]

theorem flat_split {xs ys : Ports} (c : Basis (xs ++ ys)) :
    flat c = flat (split c).1 * ys.prod + flat (split c).2 := by
  conv => lhs; rw [← append_split c]
  exact flat_append _ _

@[simp] theorem flat_unit (u : Basis []) : flat u = 0 := rfl

@[simp] theorem flat_single {d : Nat} (i : Fin d) (u : Basis []) : flat (xs := [d]) (i, u) = i.val := by
  simp [flat]

theorem flat_pair {d e : Nat} (i : Fin d) (j : Fin e) (u : Basis []) :
    flat (xs := [d, e]) (i, (j, u)) = i.val * e + j.val := by
  simp [flat]; grind

/-- Reassociation `(xs ++ ys) ++ zs → xs ++ (ys ++ zs)` is a regrouping. -/
@[simp] theorem regroup_assoc {xs ys zs : Ports} (h : ((xs ++ ys) ++ zs).prod = (xs ++ (ys ++ zs)).prod)
    (x : Basis ((xs ++ ys) ++ zs)) : regroup h x = assoc x := by
  rw [regroup_eq_iff]
  simp only [assoc, flat_append, List.prod_append]
  rw [flat_split x, flat_split (split x).1]
  grind

/-- Reassociation `xs ++ (ys ++ zs) → (xs ++ ys) ++ zs` is a regrouping. -/
@[simp] theorem regroup_unassoc {xs ys zs : Ports}
    (h : (xs ++ (ys ++ zs)).prod = ((xs ++ ys) ++ zs).prod) (x : Basis (xs ++ (ys ++ zs))) :
    regroup h x = unassoc x := by
  rw [regroup_eq_iff]
  simp only [unassoc, flat_append]
  rw [flat_split x, flat_split (split x).2]
  grind

theorem flat_assoc {xs ys zs : Ports} (x : Basis ((xs ++ ys) ++ zs)) : flat (assoc x) = flat x := by
  rw [← regroup_assoc (by simp [List.prod_append]) x, flat_regroup]

theorem flat_unassoc {xs ys zs : Ports} (x : Basis (xs ++ (ys ++ zs))) :
    flat (unassoc x) = flat x := by
  rw [← regroup_unassoc (by simp [List.prod_append]) x, flat_regroup]

theorem regroup_regroup {xs ys zs : Ports} (h₁ : xs.prod = ys.prod) (h₂ : ys.prod = zs.prod)
    (x : Basis xs) : regroup h₂ (regroup h₁ x) = regroup (h₁.trans h₂) x := by
  rw [regroup_eq_iff, flat_regroup, flat_regroup]

end Basis

/-! ## Routing circuits -/

namespace Circuit

variable {xs ys zs us vs : Ports}

/-- `c` denotes the permutation matrix of the bijection `σ` (inverse `τ`), over every scalar
ring. -/
structure Routes (c : Circuit xs ys) (σ : Basis xs → Basis ys) (τ : Basis ys → Basis xs) :
    Prop where
  denote_eq : ∀ (K : Type) [Scalar K] [CliffordT K], (c.denote : Mat K xs ys) = Mat.ofFun σ
  inv_l : ∀ x, τ (σ x) = x
  inv_r : ∀ y, σ (τ y) = y

namespace Routes

variable {c : Circuit xs ys} {σ : Basis xs → Basis ys} {τ : Basis ys → Basis xs}

theorem iff (h : Routes c σ τ) (x : Basis xs) (y : Basis ys) : σ x = y ↔ x = τ y :=
  ⟨fun e => e ▸ (h.inv_l x).symm, fun e => e ▸ h.inv_r y⟩

theorem congr (h : Routes c σ τ) {σ' : Basis xs → Basis ys} {τ' : Basis ys → Basis xs}
    (hσ : ∀ x, σ x = σ' x) (hτ : ∀ y, τ y = τ' y) : Routes c σ' τ' where
  denote_eq K _ _ := by rw [h.denote_eq K]; exact congrArg Mat.ofFun (funext hσ)
  inv_l x := by rw [← hσ, ← hτ, h.inv_l]
  inv_r y := by rw [← hσ, ← hτ, h.inv_r]

theorem id : Routes (Circuit.id xs) (fun x => x) (fun x => x) where
  denote_eq _ _ _ := Mat.ofFun_id.symm
  inv_l _ := rfl
  inv_r _ := rfl

theorem bswap : Routes (Circuit.bswap xs ys) Basis.bswap Basis.bswap where
  denote_eq _ _ _ := rfl
  inv_l := Basis.bswap_bswap
  inv_r := Basis.bswap_bswap

theorem regroup (h : xs.prod = ys.prod) :
    Routes (Circuit.regroup xs ys h) (Basis.regroup h) (Basis.regroup h.symm) where
  denote_eq _ _ _ := rfl
  inv_l := Basis.regroup_symm h
  inv_r := Basis.regroup_symm h.symm

theorem recast (h : xs = ys) :
    Routes (Circuit.recast h) (Basis.regroup (congrArg List.prod h))
      (Basis.regroup (congrArg List.prod h).symm) :=
  regroup _

theorem comp {c₁ : Circuit xs ys} {c₂ : Circuit ys zs} {σ₁ τ₁ σ₂ τ₂}
    (h₁ : Routes c₁ σ₁ τ₁) (h₂ : Routes c₂ σ₂ τ₂) :
    Routes (c₁ ⨾ c₂) (fun x => σ₂ (σ₁ x)) (fun z => τ₁ (τ₂ z)) where
  denote_eq K _ _ := by
    rw [denote_comp, h₁.denote_eq K, h₂.denote_eq K, Mat.ofFun_comp]
  inv_l x := by simp only [h₂.inv_l, h₁.inv_l]
  inv_r z := by simp only [h₁.inv_r, h₂.inv_r]

theorem kron_ofFun {K : Type} [Scalar K] (σ₁ : Basis xs → Basis ys) (σ₂ : Basis us → Basis vs) :
    (Mat.ofFun σ₁ ⊗ₖ Mat.ofFun σ₂ : Mat K (xs ++ us) (ys ++ vs)) =
      Mat.ofFun (fun x => append (σ₁ (split x).1) (σ₂ (split x).2)) := by
  funext y x
  obtain ⟨y₁, y₂, rfl⟩ : ∃ a b, y = append a b := ⟨_, _, (Basis.append_split y).symm⟩
  rw [Mat.kron_apply, Mat.ofFun_apply, Mat.ofFun_apply, Mat.ofFun_apply, Basis.split_append]
  by_cases h1 : σ₁ (split x).1 = y₁ <;> by_cases h2 : σ₂ (split x).2 = y₂ <;>
    simp [h1, h2, Basis.append_inj]

theorem par {c₁ : Circuit xs ys} {c₂ : Circuit us vs} {σ₁ τ₁ σ₂ τ₂}
    (h₁ : Routes c₁ σ₁ τ₁) (h₂ : Routes c₂ σ₂ τ₂) :
    Routes (Circuit.par c₁ c₂) (fun x => append (σ₁ (split x).1) (σ₂ (split x).2))
      (fun y => append (τ₁ (split y).1) (τ₂ (split y).2)) where
  denote_eq K _ _ := by rw [denote_par, h₁.denote_eq K, h₂.denote_eq K, kron_ofFun]
  inv_l x := by simp only [Basis.split_append, h₁.inv_l, h₂.inv_l, Basis.append_split]
  inv_r y := by simp only [Basis.split_append, h₁.inv_r, h₂.inv_r, Basis.append_split]

theorem adjoint (h : Routes c σ τ) : Routes (Circuit.adjoint c) τ σ where
  denote_eq K _ _ := by
    rw [denote_adjoint, h.denote_eq K, Mat.adj_ofFun σ τ (h.iff)]
  inv_l := h.inv_r
  inv_r := h.inv_l

section
variable {K : Type} [Scalar K] [CliffordT K]

theorem apply (h : Routes c σ τ) (y : Basis ys) (x : Basis xs) :
    (c.denote : Mat K xs ys) y x = if σ x = y then 1 else 0 := by
  rw [h.denote_eq K, Mat.ofFun_apply]

/-- A routing circuit applied first: `(N ⬝ c) z x = N z (σ x)`. -/
theorem mul_pre (h : Routes c σ τ) (N : Mat K ys zs) (z : Basis zs) (x : Basis xs) :
    (N ⬝ c.denote) z x = N z (σ x) := by
  rw [h.denote_eq K, Mat.mul_ofFun_apply]

/-- A routing circuit applied last: `(c ⬝ N) y z = N y' z` for the preimage `y'` of `y`. -/
theorem mul_post (h : Routes c σ τ) (N : Mat K zs xs) {y : Basis ys} {y' : Basis xs}
    (hy : σ y' = y) (z : Basis zs) : (c.denote ⬝ N) y z = N y' z := by
  rw [h.denote_eq K, Mat.ofFun_mul_apply σ τ h.iff, ← hy, h.inv_l]

end

end Routes

end Circuit

/-! ## Block lists and block permutations -/

open Circuit (bflat blockAt dropAt selectAll)

/-- One basis state per block. -/
@[reducible] def BList : List Ports → Type
  | [] => Unit
  | b :: bs => Basis b × BList bs

namespace BList

/-- Concatenate the blocks. -/
def join : {bs : List Ports} → BList bs → Basis (bflat bs)
  | [], _ => ()
  | _ :: _, v => append v.1 (join v.2)

/-- Cut into blocks. -/
def ofB : {bs : List Ports} → Basis (bflat bs) → BList bs
  | [], _ => ()
  | _ :: _, x => ((split x).1, ofB (split x).2)

@[simp] theorem ofB_join : {bs : List Ports} → (v : BList bs) → ofB (join v) = v
  | [], () => rfl
  | _ :: _, (x, v) => by simp [join, ofB, ofB_join v]

@[simp] theorem join_ofB : {bs : List Ports} → (x : Basis (bflat bs)) → join (ofB x) = x
  | [], () => rfl
  | b :: _, x => by
    simp only [join, ofB, join_ofB (split x).2]
    exact Basis.append_split (xs := b) x

/-- Take block `i` out. -/
def pickB : {bs : List Ports} → BList bs → (i : Nat) → Basis (blockAt bs i) × BList (dropAt bs i)
  | [], _, _ => ((), ())
  | _ :: _, v, 0 => v
  | _ :: _, v, i + 1 => ((pickB v.2 i).1, (v.1, (pickB v.2 i).2))

/-- Select blocks by indices into the remaining ones. -/
def select : {bs : List Ports} → BList bs → (is : List Nat) → BList (selectAll bs is)
  | _, v, [] => v
  | _, v, i :: is => ((pickB v i).1, select (pickB v i).2 is)

end BList

namespace Circuit

open BList

theorem pick_routes : (bs : List Ports) → (i : Nat) →
    ∃ τ, Routes (pick bs i) (fun x => append (pickB (ofB x) i).1 (join (pickB (ofB x) i).2)) τ
  | [], _ => ⟨_, Routes.id.congr (fun _ => rfl) (fun _ => rfl)⟩
  | b :: _, 0 => ⟨_, Routes.id.congr (fun x => by
      show x = append (split x).1 (join (ofB (split x).2))
      rw [join_ofB]; exact (Basis.append_split (xs := b) x).symm) (fun _ => rfl)⟩
  | b :: bs, i + 1 => by
    obtain ⟨τ, h⟩ := pick_routes bs i
    refine ⟨_, (((Routes.id (xs := b)).par h).comp ((Routes.recast _).comp
      ((Routes.bswap.par Routes.id).comp (Routes.recast _)))).congr (fun x => ?_) (fun _ => rfl)⟩
    simp only [Basis.split_append, Basis.regroup_unassoc, Basis.unassoc_append,
      Basis.bswap_append]
    rw [Basis.regroup_eq_iff]
    simp only [pickB, ofB, join, blockAt, dropAt, bflat, flat_append, List.prod_append]
    grind

theorem permute_routes : (bs : List Ports) → (is : List Nat) →
    ∃ τ, Routes (permute bs is) (fun x => join (select (ofB x) is)) τ
  | _, [] => ⟨_, Routes.id.congr (fun x => (join_ofB x).symm) (fun _ => rfl)⟩
  | bs, i :: is => by
    obtain ⟨τ₁, h₁⟩ := pick_routes bs i
    obtain ⟨τ₂, h₂⟩ := permute_routes (dropAt bs i) is
    exact ⟨_, (h₁.comp (Routes.id.par h₂)).congr (fun x => by simp [select]; rfl)
      (fun _ => rfl)⟩

/-- The routing function of a block permutation. -/
def shuffleFn (bs : List Ports) (is : List Nat) {xs ys : Ports} (h₁ : xs = bflat bs)
    (h₂ : bflat (selectAll bs is) = ys) (x : Basis xs) : Basis ys :=
  Basis.regroup (congrArg List.prod h₂) (join (select (ofB (Basis.regroup (congrArg List.prod h₁) x)) is))

theorem shuffle_routes (bs : List Ports) (is : List Nat) {xs ys : Ports} (h₁ : xs = bflat bs)
    (h₂ : bflat (selectAll bs is) = ys) : ∃ τ, Routes (shuffle bs is h₁ h₂) (shuffleFn bs is h₁ h₂) τ := by
  obtain ⟨τ, h⟩ := permute_routes bs is
  exact ⟨_, (Routes.recast h₁).comp (h.comp (Routes.recast h₂))⟩

/-- Evaluate a block permutation through the blocks `v` of its input. -/
theorem shuffleFn_eq {bs : List Ports} {is : List Nat} {xs ys : Ports} {h₁ : xs = bflat bs}
    {h₂ : bflat (selectAll bs is) = ys} (v : BList bs) {x : Basis xs} {y : Basis ys}
    (hx : flat x = flat (join v)) (hy : flat (join (select v is)) = flat y) :
    shuffleFn bs is h₁ h₂ x = y := by
  have e : Basis.regroup (congrArg List.prod h₁) x = join v := Basis.regroup_eq_iff.mpr hx
  rw [shuffleFn, e, ofB_join, Basis.regroup_eq_iff]
  exact hy

end Circuit

/-! ## Routing along contexts -/

/-- The ports of one polarity of an assignment of a type. -/
def Asn.port : (sgn : Bool) → {a : Ty} → Asn a → Basis (a.ports sgn)
  | true, _, β => β.1
  | false, _, β => β.2

namespace CAsn

/-- The basis state on the context ports of polarity `sgn`. -/
def pB : (sgn : Bool) → (Γ : Ctx) → CAsn Γ → Basis (ctxPorts sgn Γ)
  | true, Γ, ρ => inB Γ ρ
  | false, Γ, ρ => outB Γ ρ

@[simp] theorem pB_true (Γ : Ctx) (ρ : CAsn Γ) : pB true Γ ρ = inB Γ ρ := rfl
@[simp] theorem pB_false (Γ : Ctx) (ρ : CAsn Γ) : pB false Γ ρ = outB Γ ρ := rfl

theorem pB_cons (sgn : Bool) (a : Ty) (Γ : Ctx) (ρ : CAsn (a :: Γ)) :
    pB sgn (a :: Γ) ρ = append (Asn.port sgn ρ.1) (pB sgn Γ ρ.2) := by
  cases sgn <;> rfl

end CAsn

namespace Split

/-- The routing function of `routeSplit`: `Γ^± → Γ₁^± ++ Γ₂^±`. -/
def route (sgn : Bool) : {Γ Γ₁ Γ₂ : Ctx} → Split Γ Γ₁ Γ₂ → Basis (ctxPorts sgn Γ) →
    Basis (ctxPorts sgn Γ₁ ++ ctxPorts sgn Γ₂)
  | _, _, _, .nil, x => x
  | _, _, _, .left s, x =>
    Basis.append (Basis.append (split x).1 (split (route sgn s (split x).2)).1) (split (route sgn s (split x).2)).2
  | _, _, _, .right s, x =>
    Basis.append (split (route sgn s (split x).2)).1 (Basis.append (split x).1 (split (route sgn s (split x).2)).2)

theorem route_pB (sgn : Bool) : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (ρ : CAsn Γ) →
    s.route sgn (CAsn.pB sgn Γ ρ) = Basis.append (CAsn.pB sgn Γ₁ (s.pl ρ)) (CAsn.pB sgn Γ₂ (s.pr ρ))
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left s, ρ => by
    simp only [route, CAsn.pB_cons, Basis.split_append, route_pB sgn s, pl_left, pr_left]
  | _, _, _, .right s, ρ => by
    simp only [route, CAsn.pB_cons, Basis.split_append, route_pB sgn s, pl_right, pr_right]

theorem inOrder_of_leftFree (sgn : Bool) : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) →
    s.leftFree sgn = true → s.inOrder sgn = true
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left s, h => by
    simp only [leftFree, Bool.and_eq_true] at h
    exact inOrder_of_leftFree sgn s h.2
  | _, _, _, .right s, h => by
    simp only [leftFree] at h
    simp only [inOrder]
    split
    · exact inOrder_of_leftFree sgn s h
    · exact h

theorem flat_lt_one {xs : Ports} (h : xs.prod = 1) (x : Basis xs) : flat x = 0 := by
  have := Basis.flat_lt x
  omega

theorem flat_route (sgn : Bool) : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) →
    s.inOrder sgn = true → ∀ x, flat (s.route sgn x) = flat x
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .left (Γ := Γ) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (a := a) s, h, x => by
    simp only [inOrder] at h
    have ih := flat_route sgn s h (split x).2
    have hp := congrArg List.prod (ports_of_inOrder sgn s h)
    simp only [List.prod_append] at hp
    simp only [route]
    dsimp only [ctxPorts]
    simp only [flat_append]
    refine Eq.trans ?_ (Basis.flat_split (xs := a.ports sgn) (ys := ctxPorts sgn Γ) x).symm
    rw [← ih, Basis.flat_split (s.route sgn (split x).2), hp]
    grind
  | _, _, _, .right (Γ := Γ) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (a := a) s, h, x => by
    simp only [inOrder] at h
    simp only [route]
    dsimp only [ctxPorts]
    simp only [flat_append, List.prod_append]
    refine Eq.trans ?_ (Basis.flat_split (xs := a.ports sgn) (ys := ctxPorts sgn Γ) x).symm
    split at h
    · rename_i he
      have hpa : (a.ports sgn).prod = 1 := by
        simp only [List.isEmpty_iff] at he; rw [he]; rfl
      have ih := flat_route sgn s h (split x).2
      rw [← ih, Basis.flat_split (s.route sgn (split x).2), hpa, flat_lt_one hpa (split x).1]
      grind
    · have hl := ports_of_leftFree sgn s h
      have ih := flat_route sgn s (inOrder_of_leftFree sgn s h) (split x).2
      have hp1 : (ctxPorts sgn Γ₁).prod = 1 := by rw [hl.1]; rfl
      have hp : (ctxPorts sgn Γ).prod = (ctxPorts sgn Γ₂).prod := by rw [hl.2]
      rw [← ih, Basis.flat_split (s.route sgn (split x).2), hp,
        flat_lt_one hp1 (split (s.route sgn (split x).2)).1]
      grind

end Split

namespace Circuit

open Split in
theorem routeSplit_routes (sgn : Bool) : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) →
    ∃ τ, Routes (routeSplit sgn s) (s.route sgn) τ
  | _, _, _, .nil => by
    unfold routeSplit
    simp only [Split.inOrder, ↓reduceDIte]
    exact ⟨_, (Routes.recast _).congr (fun x => (Basis.regroup_eq_iff.mpr rfl)) (fun _ => rfl)⟩
  | _, _, _, .left s => by
    obtain ⟨τ, h⟩ := routeSplit_routes sgn s
    unfold routeSplit
    dsimp only
    split
    · exact ⟨_, (Routes.recast _).congr (fun x => (Basis.regroup_eq_iff.mpr (flat_route sgn _ ‹_› x).symm))
        (fun _ => rfl)⟩
    · refine ⟨_, ((Routes.id.par h).comp (Routes.recast _)).congr (fun x => ?_) (fun _ => rfl)⟩
      simp only [route]
      rw [Basis.regroup_eq_iff]
      dsimp only [ctxPorts]
      simp only [flat_append, List.prod_append]
      rw [Basis.flat_split (s.route sgn (split x).2)]
      grind
  | _, _, _, .right s => by
    obtain ⟨τ, h⟩ := routeSplit_routes sgn s
    unfold routeSplit
    dsimp only
    split
    · exact ⟨_, (Routes.recast _).congr (fun x => (Basis.regroup_eq_iff.mpr (flat_route sgn _ ‹_› x).symm))
        (fun _ => rfl)⟩
    · refine ⟨_, ((Routes.id.par h).comp ((Routes.recast _).comp
        ((Routes.bswap.par Routes.id).comp (Routes.recast _)))).congr (fun x => ?_) (fun _ => rfl)⟩
      simp only [route]
      rw [Basis.regroup_eq_iff]
      dsimp only [ctxPorts]
      simp only [Basis.regroup_unassoc, Basis.unassoc, Basis.split_append, Basis.bswap_append,
        flat_append, List.prod_append]
      grind

/-- The context routing applied to a structured assignment. -/
theorem routeSplit_pB (sgn : Bool) {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) (ρ : CAsn Γ) :
    s.route sgn (CAsn.pB sgn Γ ρ) = append (CAsn.pB sgn Γ₁ (s.pl ρ)) (CAsn.pB sgn Γ₂ (s.pr ρ)) :=
  Split.route_pB sgn s ρ

theorem routeExch_routes (sgn : Bool) : {Γ Δ : Ctx} → (e : Exchange Γ Δ) →
    ∃ σ τ, Routes (routeExch sgn e) σ τ ∧ ∀ ρ, σ (CAsn.pB sgn Γ (e.act ρ)) = CAsn.pB sgn Δ ρ
  | _, _, .refl => ⟨_, _, Routes.id, fun _ => rfl⟩
  | _, _, .swap (a := a) (b := b) (Γ := Γ) => ⟨_, _,
      (Routes.recast (List.append_assoc (a.ports sgn) (b.ports sgn) (ctxPorts sgn Γ)).symm).comp
        ((Routes.bswap.par Routes.id).comp
          (Routes.recast (List.append_assoc (b.ports sgn) (a.ports sgn) (ctxPorts sgn Γ)))),
      fun ρ => by
        simp only [Exchange.act_swap, CAsn.pB_cons]
        dsimp only [ctxPorts]
        simp only [Basis.regroup_unassoc, Basis.unassoc_append,
          Basis.split_append, Basis.bswap_append, Basis.regroup_assoc, Basis.assoc_append]⟩
  | _, _, .keep e => by
    obtain ⟨σ, τ, h, hσ⟩ := routeExch_routes sgn e
    exact ⟨_, _, Routes.id.par h, fun ρ => by
      simp only [Exchange.act_keep, CAsn.pB_cons, Basis.split_append, hσ] <;> rfl⟩
  | _, _, .comp e₁ e₂ => by
    obtain ⟨σ₁, τ₁, h₁, hσ₁⟩ := routeExch_routes sgn e₁
    obtain ⟨σ₂, τ₂, h₂, hσ₂⟩ := routeExch_routes sgn e₂
    exact ⟨_, _, h₁.comp h₂, fun ρ => by simp only [Exchange.act_comp, hσ₁, hσ₂]⟩

end Circuit

end Qif
