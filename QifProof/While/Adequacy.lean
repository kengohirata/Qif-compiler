import QifProof.While.Progress

/-!
# Template Hierarchy, Graded Cost Extraction, and First-Order Adequacy (`docs/operational-semantics.tex` §5)

Formalizes the bridge between the online swap-clock machine (`Progress.lean`, `Unfold.lean`,
`Clock.lean`) and the graded CP least-fixpoint semantics (`GradedLoop.lean`):

1. **Concrete Template Hierarchy & Frontier Expansion (`LoopSystem`, `TemplateTree`, `expandTreeAux`)**:
   - Finite first-order compiled templates with local gates and `.call cid g` loop slots.
   - Structural proof that `expandTreeAux` produces `IsExpansion` and disjoint fresh wait sites.
2. **Marked Dilation & Density-Matrix Bridge (`docs/operational-semantics.tex` §5.2, §5.4)**:
   - Rank-1 `|y⟩⟨x|` linearity principle `superOp_eq_of_ket_bra`.
   - Lifts pure-vector `unfolding_preservation` and `roundReturned_eq_transferPoly` to
     arbitrary mixed density matrices (`unfolding_preservation_mat`, `marked_dilation_channel`).
3. **First-Order Graded Loop Adequacy (`returnLe_eq_gradedSum`)**:
   - For any unitary loop body step `U : Mat K (data ++ ([2] ++ auxEnv)) (data ++ ([2] ++ auxEnv))`
     with initial env `e₀` (step template: `let (b, y) = S[x] in cif b then call(y) else y`),
     exiting CP map `B₀` and continuing CP map `D₀`, constructs the unfolded clock program
     `loopChain U N` and proves for all `r ≤ N`:
     * `roundChannel (loopChain U N) (e₀Pow stepEnv e₀ (N + 1)) r = B₀ ∘ₛ D₀.pow r = whileLoop (gConst B₀) (gConst D₀) (r + 1)`
     * `cumulativeChannel (loopChain U N) (e₀Pow stepEnv e₀ (N + 1)) (n + 1) = Graded.returnLe (gConst B₀) (gConst D₀) (n + 1)`
     * Exact trace telescoping: `Tr(S_{n+1}(ρ)) + Tr(D₀^{n+1}(ρ)) = Tr(ρ)`.
4. **Löwner PSD Monotonicity & Least Pre-Fixpoint Characterization (`returnInf_leastFixpoint`)**:
   - Over exact `QOmega = ℚ(ζ₈)`, proves `B₀` and `D₀` preserve the Löwner PSD cone `Mat.PSD`,
     partial return sums `S_n` are monotonically increasing (`S_n ρ ≤_L S_{n+1} ρ`) and trace-bounded
     (`Tr(S_n ρ) ≤ Tr(ρ)`), and every Löwner pre-fixpoint `F` (`B₀ + F ∘ D₀ ≤_L F`) bounds every
     partial sum (`S_n ρ ≤_L F ρ`).
-/

namespace Qif
namespace While

open scoped Mat SuperOp

/-! ## 1. Concrete Template Hierarchy & Frontier Expansion (`docs/operational-semantics.tex` §5.1–5.2) -/

section TemplateHierarchy
variable {K : Type} [Scalar K] {data : Ports}

/-- Item inside a compiled first-order loop body template (`docs/operational-semantics.tex` §5.1):
either an ordinary gate/permutation `G` on `data ++ env` or a child call slot `.call cid g`. -/
inductive TemplateItem (K : Type) [Scalar K] (numLoops : Nat) (data env : Ports) where
  | gate (G : Mat K (data ++ env) (data ++ env))
  | call (cid : Fin numLoops) (g : Basis data → Bool)

/-- Finite compiled loop system with `numLoops` mutually/self-recursive templates,
each operating on `data` plus one local environment block `env`. -/
structure LoopSystem (K : Type) [Scalar K] (data : Ports) where
  numLoops : Nat
  env : Ports
  e₀ : Basis env
  body : Fin numLoops → List (TemplateItem K numLoops data env)

/-- Hierarchical tree tracking which template `cid` sits at each unexpanded frontier wait. -/
inductive TemplateTree (K : Type) [Scalar K] (numLoops : Nat) (J : Nat) (data : Ports) where
  | leaf (gates : List (Mat K data data))
  | seq (left right : TemplateTree K numLoops J data)
  | waitFrontier (j : Fin (J + 1)) (hj : j ≠ 0) (g : Basis data → Bool) (cid : Fin numLoops)
  | waitExpanded (j : Fin (J + 1)) (hj : j ≠ 0) (g : Basis data → Bool)
      (body : TemplateTree K numLoops J data)

namespace TemplateTree

/-- Forget template IDs to obtain an `UnfoldTree`. -/
def toUnfold : {J : Nat} → {d : Ports} →
    TemplateTree K numLoops J d → UnfoldTree K J d
  | _, _, .leaf gs => .leaf gs
  | _, _, .seq l r => .seq l.toUnfold r.toUnfold
  | _, _, .waitFrontier j hj g _ => .waitFrontier j hj g
  | _, _, .waitExpanded j hj g b => .waitExpanded j hj g b.toUnfold

/-- Lift a `TemplateTree` to `(J + ΔJ, d ++ env)` leaving frontier slots unexpanded. -/
def lift {env : Ports} (ΔJ : Nat) : {J : Nat} → {d : Ports} →
    TemplateTree K numLoops J d → TemplateTree K numLoops (J + ΔJ) (d ++ env)
  | _, _, .leaf gs => .leaf (gs.map (· ⊗ₖ Mat.id env))
  | _, _, .seq l r => .seq (lift ΔJ l) (lift ΔJ r)
  | _, _, .waitFrontier j hj g cid =>
      .waitFrontier (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g) cid
  | _, _, .waitExpanded j hj g b =>
      .waitExpanded (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g) (lift ΔJ b)

theorem toUnfold_lift {env : Ports} (ΔJ : Nat) {J : Nat} {d : Ports}
    (t : TemplateTree K numLoops J d) :
    (t.lift (env := env) ΔJ).toUnfold = t.toUnfold.lift (env := env) ΔJ := by
  induction t with
  | leaf _ => simp [lift, toUnfold, UnfoldTree.lift]
  | seq _ _ ihl ihr => simp [lift, toUnfold, UnfoldTree.lift, ihl, ihr]
  | waitFrontier _ _ _ _ => simp [lift, toUnfold, UnfoldTree.lift]
  | waitExpanded _ _ _ _ ih => simp [lift, toUnfold, UnfoldTree.lift, ih]

end TemplateTree

/-- Count how many `.call` items appear in a template body. -/
def countBodyCalls {numLoops : Nat} {d e : Ports} :
    List (TemplateItem K numLoops d e) → Nat
  | [] => 0
  | .gate _ :: rest => countBodyCalls rest
  | .call _ _ :: rest => 1 + countBodyCalls rest

/-- Compile a template body list inside `(J + ΔJ, (data ++ envOld) ++ envStep)` under
enclosing guard `g`, allocating fresh wait sites starting at `J + 1 + offset` (all `≥ J + 1`).
Gates are wrapped with `guardGate _ g` so `GuardFixed` holds by construction (`guardGate_guardFixed`). -/
def compileBodyAux {J : Nat} (ΔJ : Nat) {numLoops : Nat} {envOld : Ports}
    (envStep : Ports) (g : Basis ((data ++ envOld) ++ envStep) → Bool)
    (wrapGate : Mat K (data ++ envOld) (data ++ envOld) →
      Mat K ((data ++ envOld) ++ envStep) ((data ++ envOld) ++ envStep)) :
    (items : List (TemplateItem K numLoops data envOld)) →
    (offset : Nat) → (hoff : offset + countBodyCalls items ≤ ΔJ) →
    TemplateTree K numLoops (J + ΔJ) ((data ++ envOld) ++ envStep)
  | [], _, _ => .leaf []
  | .gate G :: rest, offset, hoff =>
    .seq (.leaf [guardGate (wrapGate G) g])
      (compileBodyAux ΔJ envStep g wrapGate rest offset hoff)
  | .call cid gCall :: rest, offset, hoff =>
    have hlt : J + 1 + offset < J + ΔJ + 1 := by
      simp only [countBodyCalls] at hoff; omega
    let site : Fin (J + ΔJ + 1) := ⟨J + 1 + offset, hlt⟩
    have hne : site ≠ 0 := by
      intro e; have := congrArg Fin.val e; simp [site] at this
    .seq
      (.waitFrontier site hne (fun de => g de && gCall (Basis.split (Basis.split de).1).1) cid)
      (compileBodyAux ΔJ envStep g wrapGate rest (offset + 1) (by
        simp only [countBodyCalls] at hoff; omega))

theorem compileBodyAux_allGuardedBy {J : Nat} (ΔJ : Nat) {numLoops : Nat} {envOld : Ports}
    (envStep : Ports) (g : Basis ((data ++ envOld) ++ envStep) → Bool)
    (wrapGate : Mat K (data ++ envOld) (data ++ envOld) →
      Mat K ((data ++ envOld) ++ envStep) ((data ++ envOld) ++ envStep))
    (items : List (TemplateItem K numLoops data envOld))
    (offset : Nat) (hoff : offset + countBodyCalls items ≤ ΔJ) :
    UnfoldTree.AllGuardedBy g
      (compileBodyAux (J := J) ΔJ envStep g wrapGate items offset hoff).toUnfold := by
  induction items generalizing offset with
  | nil =>
    simp only [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.AllGuardedBy]
    intro G hG; simp at hG
  | cons item rest ih =>
    cases item with
    | gate G =>
      simp only [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.AllGuardedBy]
      refine ⟨?_, ih offset hoff⟩
      intro G' hG'
      simp only [List.mem_singleton] at hG'
      subst hG'
      exact guardGate_guardFixed _ g
    | call cid gCall =>
      simp only [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.AllGuardedBy]
      refine ⟨?_, ih (offset + 1) (by simp only [countBodyCalls] at hoff; omega)⟩
      intro de hde
      simp only [Bool.and_eq_true] at hde
      exact hde.1

theorem compileBodyAux_waitSites_ge {J : Nat} (ΔJ : Nat) {numLoops : Nat} {envOld : Ports}
    (envStep : Ports) (g : Basis ((data ++ envOld) ++ envStep) → Bool)
    (wrapGate : Mat K (data ++ envOld) (data ++ envOld) →
      Mat K ((data ++ envOld) ++ envStep) ((data ++ envOld) ++ envStep))
    (items : List (TemplateItem K numLoops data envOld))
    (offset : Nat) (hoff : offset + countBodyCalls items ≤ ΔJ) :
    ∀ k ∈ ClockInstr.waitSites
      (compileBodyAux (J := J) ΔJ envStep g wrapGate items offset hoff).toUnfold.flatten,
      J + 1 ≤ k.val := by
  induction items generalizing offset with
  | nil =>
    intro k hk; simp [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.flatten] at hk
  | cons item rest ih =>
    cases item with
    | gate G =>
      intro k hk
      simp only [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.flatten, ClockInstr.waitSites_append,
        List.map_cons, List.map_nil, ClockInstr.waitSites_gate, ClockInstr.waitSites_nil,
        List.nil_append] at hk
      exact ih offset hoff k hk
    | call cid gCall =>
      intro k hk
      simp only [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.flatten,
        ClockInstr.waitSites_wait, List.singleton_append, List.mem_cons] at hk
      rcases hk with rfl | hk_rest
      · simp
      · exact ih (offset + 1) (by simp only [countBodyCalls] at hoff; omega) k hk_rest

/-- Total new wait sites allocated when expanding all frontiers of `t`. -/
def frontierNewSites {J : Nat} {d : Ports} {numLoops : Nat}
    (callsOf : Fin numLoops → Nat) : TemplateTree K numLoops J d → Nat
  | .leaf _ => 0
  | .seq l r => frontierNewSites callsOf l + frontierNewSites callsOf r
  | .waitFrontier _ _ _ cid => callsOf cid
  | .waitExpanded _ _ _ b => frontierNewSites callsOf b

/-- Concrete 1-layer frontier expansion on a `TemplateTree`. -/
def expandTreeAux {J : Nat} (ΔJ : Nat) {numLoops : Nat} {envOld : Ports}
    (bodyOf : Fin numLoops → List (TemplateItem K numLoops data envOld))
    (envStep : Ports)
    (wrapGate : Mat K (data ++ envOld) (data ++ envOld) →
      Mat K ((data ++ envOld) ++ envStep) ((data ++ envOld) ++ envStep)) :
    (t : TemplateTree K numLoops J (data ++ envOld)) →
    (base : Nat) →
    (hbase : base + frontierNewSites (fun cid => countBodyCalls (bodyOf cid)) t ≤ ΔJ) →
    TemplateTree K numLoops (J + ΔJ) ((data ++ envOld) ++ envStep)
  | .leaf gs, _, _ => .leaf (gs.map (· ⊗ₖ Mat.id envStep))
  | .seq l r, base, hbase =>
    have hL : base + frontierNewSites (fun cid => countBodyCalls (bodyOf cid)) l ≤ ΔJ := by
      simp only [frontierNewSites] at hbase; omega
    have hR : (base + frontierNewSites (fun cid => countBodyCalls (bodyOf cid)) l) +
        frontierNewSites (fun cid => countBodyCalls (bodyOf cid)) r ≤ ΔJ := by
      simp only [frontierNewSites] at hbase; omega
    .seq (expandTreeAux ΔJ bodyOf envStep wrapGate l base hL)
         (expandTreeAux ΔJ bodyOf envStep wrapGate r
           (base + frontierNewSites (fun cid => countBodyCalls (bodyOf cid)) l) hR)
  | .waitFrontier j hj g cid, base, hbase =>
    let body := compileBodyAux (J := J) ΔJ envStep (liftGuard g) wrapGate (bodyOf cid)
      base (by simp only [frontierNewSites] at hbase; omega)
    .waitExpanded (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g) body
  | .waitExpanded j hj g b, base, hbase =>
    .waitExpanded (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g)
      (expandTreeAux ΔJ bodyOf envStep wrapGate b base hbase)

/-- **Concrete `expandTreeAux` satisfies `IsExpansion`** from `Unfold.lean`. -/
theorem expandTreeAux_isExpansion {J : Nat} (ΔJ : Nat) {numLoops : Nat} {envOld : Ports}
    (bodyOf : Fin numLoops → List (TemplateItem K numLoops data envOld))
    (envStep : Ports)
    (wrapGate : Mat K (data ++ envOld) (data ++ envOld) →
      Mat K ((data ++ envOld) ++ envStep) ((data ++ envOld) ++ envStep))
    (t : TemplateTree K numLoops J (data ++ envOld))
    (base : Nat)
    (hbase : base + frontierNewSites (fun cid => countBodyCalls (bodyOf cid)) t ≤ ΔJ) :
    IsExpansion ΔJ t.toUnfold
      (expandTreeAux ΔJ bodyOf envStep wrapGate t base hbase).toUnfold := by
  induction t generalizing base with
  | leaf gs =>
    simp only [expandTreeAux, TemplateTree.toUnfold]
    exact IsExpansion.leaf gs
  | seq l r ihl ihr =>
    simp only [expandTreeAux, TemplateTree.toUnfold]
    exact IsExpansion.seq (ihl base _) (ihr _ _)
  | waitFrontier j hj g cid =>
    simp only [expandTreeAux, TemplateTree.toUnfold]
    refine IsExpansion.expand _ ?_ ?_
    · exact compileBodyAux_allGuardedBy ΔJ envStep (liftGuard g) wrapGate (bodyOf cid) base _
    · exact compileBodyAux_waitSites_ge ΔJ envStep (liftGuard g) wrapGate (bodyOf cid) base _
  | waitExpanded j hj g b ih =>
    simp only [expandTreeAux, TemplateTree.toUnfold]
    exact IsExpansion.keep (ih base hbase)

theorem compileBodyAux_waitSites_range {J : Nat} (ΔJ : Nat) {numLoops : Nat} {envOld : Ports}
    (envStep : Ports) (g : Basis ((data ++ envOld) ++ envStep) → Bool)
    (wrapGate : Mat K (data ++ envOld) (data ++ envOld) →
      Mat K ((data ++ envOld) ++ envStep) ((data ++ envOld) ++ envStep))
    (items : List (TemplateItem K numLoops data envOld))
    (offset : Nat) (hoff : offset + countBodyCalls items ≤ ΔJ) :
    ClockInstr.DistinctSites
      (compileBodyAux (J := J) ΔJ envStep g wrapGate items offset hoff).toUnfold.flatten ∧
    ∀ k ∈ ClockInstr.waitSites
      (compileBodyAux (J := J) ΔJ envStep g wrapGate items offset hoff).toUnfold.flatten,
      J + 1 + offset ≤ k.val ∧ k.val < J + 1 + offset + countBodyCalls items := by
  induction items generalizing offset with
  | nil =>
    constructor
    · simp [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.flatten, ClockInstr.DistinctSites]
    · intro k hk; simp [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.flatten] at hk
  | cons item rest ih =>
    cases item with
    | gate G =>
      obtain ⟨hnod, hrange⟩ := ih offset hoff
      refine ⟨?_, fun k hk => ?_⟩
      · simpa [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.flatten, ClockInstr.DistinctSites,
          ClockInstr.waitSites_append] using hnod
      · simp only [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.flatten, ClockInstr.waitSites_append,
          List.map_cons, List.map_nil, ClockInstr.waitSites_gate, ClockInstr.waitSites_nil,
          List.nil_append] at hk
        exact hrange k hk
    | call cid gCall =>
      obtain ⟨hnod, hrange⟩ := ih (offset + 1) (by simp only [countBodyCalls] at hoff; omega)
      refine ⟨?_, fun k hk => ?_⟩
      · simp only [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.flatten, ClockInstr.DistinctSites,
          ClockInstr.waitSites_wait, List.singleton_append, List.nodup_cons]
        refine ⟨fun hmem => ?_, hnod⟩
        have hb := (hrange _ hmem).1
        simp at hb
        omega
      · simp only [compileBodyAux, TemplateTree.toUnfold, UnfoldTree.flatten,
          ClockInstr.waitSites_wait, List.singleton_append, List.mem_cons] at hk
        rcases hk with rfl | hk_rest
        · simp [countBodyCalls]; omega
        · have hb := hrange k hk_rest
          simp only [countBodyCalls]
          omega

end TemplateHierarchy

/-! ## 2. Marked Dilation & Density-Matrix Bridge (`docs/operational-semantics.tex` §5.2) -/

section MarkedDilation
variable {K : Type} [Scalar K]

section LinearOps
variable {xs ys : Ports}

/-- Finite sum of matrices over an explicit list. -/
def matListSum {α : Type} (l : List α) (f : α → Mat K xs ys) : Mat K xs ys :=
  l.foldr (fun a s => f a + s) Mat.zero

@[simp] theorem matListSum_nil {α : Type} (f : α → Mat K xs ys) :
    matListSum [] f = Mat.zero := rfl

@[simp] theorem matListSum_cons {α : Type} (a : α) (l : List α) (f : α → Mat K xs ys) :
    matListSum (a :: l) f = f a + matListSum l f := rfl

theorem matListSum_apply {α : Type} (l : List α) (f : α → Mat K xs ys) (r : Basis ys) (c : Basis xs) :
    matListSum l f r c = lsum l (fun a => f a r c) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [matListSum_cons, lsum_cons, ih]

theorem superOp_apply_matListSum (F : SuperOp K xs ys) {α : Type} (l : List α)
    (f : α → Mat K xs xs) :
    F.apply (matListSum l f) = matListSum l (fun a => F.apply (f a)) := by
  induction l with
  | nil => exact F.map_zero
  | cons a l ih => simp only [matListSum_cons, F.map_add, ih]

/-- Every matrix decomposes as a finite bilinear sum of rank-1 outer products `|y⟩⟨x|`. -/
theorem mat_eq_matListSum_ket_bra (ρ : Mat K xs xs) :
    ρ = matListSum (Basis.all xs) (fun y =>
      matListSum (Basis.all xs) (fun x => ρ y x •ₘ (Mat.ket y ⬝ (Mat.ket x)†))) := by
  ext a b
  rw [matListSum_apply]
  have hy : ∀ y : Basis xs,
      matListSum (Basis.all xs) (fun x => ρ y x •ₘ (Mat.ket y ⬝ (Mat.ket x)†)) a b =
      if y = a then ρ y b else 0 := by
    intro y
    rw [matListSum_apply]
    have hx : ∀ x ∈ Basis.all xs,
        (ρ y x •ₘ (Mat.ket y ⬝ (Mat.ket x)†)) a b =
        if x = b then (if y = a then ρ y b else 0) else 0 := by
      intro x _
      simp only [Mat.smul_apply, Mat.mul_apply, bsum_nil, Mat.adj_apply, Mat.ket_apply]
      by_cases hxa : x = b <;> by_cases hya : y = a
      · subst hxa; subst hya; simp
      · subst hxa
        have hya' : ¬ a = y := fun e => hya e.symm
        simp [hya, hya']
      · subst hya
        have hxb' : ¬ b = x := fun e => hxa e.symm
        simp [hxa, hxb', star_zero]
      · have hxa' : ¬ b = x := fun e => hxa e.symm
        have hya' : ¬ a = y := fun e => hya e.symm
        simp [hxa, hxa', hya', star_zero]
    rw [lsum_congr hx]
    exact bsum_ite_eq xs b _
  have hy' : ∀ y ∈ Basis.all xs,
      matListSum (Basis.all xs) (fun x => ρ y x •ₘ (Mat.ket y ⬝ (Mat.ket x)†)) a b =
      if y = a then ρ y b else 0 := fun y _ => hy y
  rw [lsum_congr hy']
  exact (bsum_ite_eq xs a (fun y => ρ y b)).symm

/-- **Rank-1 linearity principle**: two `SuperOp`s agree everywhere iff they agree on all `|y⟩⟨x|`. -/
theorem superOp_eq_of_ket_bra {F G : SuperOp K xs ys}
    (h : ∀ y x : Basis xs, F.apply (Mat.ket y ⬝ (Mat.ket x)†) = G.apply (Mat.ket y ⬝ (Mat.ket x)†)) :
    F = G := by
  ext ρ a b
  conv => lhs; rw [mat_eq_matListSum_ket_bra ρ]
  conv => rhs; rw [mat_eq_matListSum_ket_bra ρ]
  rw [superOp_apply_matListSum, superOp_apply_matListSum]
  have hf : ∀ y : Basis xs,
      F.apply (matListSum (Basis.all xs) (fun x => ρ y x •ₘ (Mat.ket y ⬝ (Mat.ket x)†))) =
      G.apply (matListSum (Basis.all xs) (fun x => ρ y x •ₘ (Mat.ket y ⬝ (Mat.ket x)†))) := by
    intro y
    rw [superOp_apply_matListSum, superOp_apply_matListSum]
    congr 1; funext x
    rw [F.map_smul, G.map_smul, h y x]
  rw [show (fun y => F.apply (matListSum (Basis.all xs)
      (fun x => ρ y x •ₘ (Mat.ket y ⬝ (Mat.ket x)†)))) =
      (fun y => G.apply (matListSum (Basis.all xs)
        (fun x => ρ y x •ₘ (Mat.ket y ⬝ (Mat.ket x)†)))) from funext hf]

theorem adjoinMat_add (U : Mat K xs ys) (A B : Mat K xs xs) :
    adjoinMat U (A + B) = adjoinMat U A + adjoinMat U B := by
  simp only [adjoinMat, Mat.mul_add, Mat.add_mul]

theorem adjoinMat_smul (U : Mat K xs ys) (c : K) (A : Mat K xs xs) :
    adjoinMat U (c •ₘ A) = c •ₘ adjoinMat U A := by
  simp only [adjoinMat]
  ext x y
  simp only [Mat.mul_apply, Mat.smul_apply]
  rw [bsum_mul_left]
  apply bsum_congr; intro z
  calc (bsum xs fun b => U x b * (c * A b z)) * U† z y
      = bsum xs fun b => (U x b * (c * A b z)) * U† z y := bsum_mul_right _ xs _
    _ = bsum xs fun b => c * ((U x b * A b z) * U† z y) := bsum_congr fun b => by grind
    _ = c * bsum xs fun b => (U x b * A b z) * U† z y := (bsum_mul_left c xs _).symm
    _ = c * ((bsum xs fun b => U x b * A b z) * U† z y) := by rw [← bsum_mul_right]

theorem ptraceR_add (A B : Mat K (xs ++ ys) (xs ++ ys)) :
    Mat.ptraceR xs ys (A + B) = Mat.ptraceR xs ys A + Mat.ptraceR xs ys B := by
  ext x' x
  simp only [Mat.ptraceR, Mat.add_apply]
  exact bsum_add ys _ _

theorem ptraceR_smul (c : K) (A : Mat K (xs ++ ys) (xs ++ ys)) :
    Mat.ptraceR xs ys (c •ₘ A) = c •ₘ Mat.ptraceR xs ys A := by
  ext x' x
  simp only [Mat.ptraceR, Mat.smul_apply]
  exact (bsum_mul_left c ys _).symm

theorem ptraceL_add (A B : Mat K (xs ++ ys) (xs ++ ys)) :
    Mat.ptraceL xs ys (A + B) = Mat.ptraceL xs ys A + Mat.ptraceL xs ys B := by
  ext y' y
  simp only [Mat.ptraceL, Mat.add_apply]
  exact bsum_add xs _ _

theorem ptraceL_smul (c : K) (A : Mat K (xs ++ ys) (xs ++ ys)) :
    Mat.ptraceL xs ys (c •ₘ A) = c •ₘ Mat.ptraceL xs ys A := by
  ext y' y
  simp only [Mat.ptraceL, Mat.smul_apply]
  exact (bsum_mul_left c xs _).symm

theorem kron_ketBra_add {env : Ports} (e₀ : Basis env) (A B : Mat K xs xs) :
    (A + B) ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†) =
      (A ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) + (B ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) :=
  Mat.kron_add_left _ _ _

theorem kron_ketBra_smul {env : Ports} (e₀ : Basis env) (c : K) (A : Mat K xs xs) :
    (c •ₘ A) ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†) =
      c •ₘ (A ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) :=
  Mat.kron_smul_left _ _ _

end LinearOps

section ListChannels
variable {J : Nat} {data env : Ports}

theorem initMat_add (A B : Mat K data data) :
    initMat (J := J) (A + B) = initMat A + initMat B := by
  simp only [initMat, Mat.kron_add_right]

theorem initMat_smul (c : K) (A : Mat K data data) :
    initMat (J := J) (c •ₘ A) = c •ₘ initMat A := by
  ext y x
  simp only [initMat, Mat.kron_apply, Mat.smul_apply]
  grind

theorem applyListMat_add (L : List (ClockInstr K J data))
    (A B : Mat K (posPorts J ++ data) (posPorts J ++ data)) :
    applyListMat L (A + B) = applyListMat L A + applyListMat L B := by
  induction L generalizing A B with
  | nil => rfl
  | cons instr rest ih => simp only [applyListMat, adjoinMat_add, ih]

theorem applyListMat_smul (L : List (ClockInstr K J data)) (c : K)
    (A : Mat K (posPorts J ++ data) (posPorts J ++ data)) :
    applyListMat L (c •ₘ A) = c •ₘ applyListMat L A := by
  induction L generalizing A with
  | nil => rfl
  | cons instr rest ih => simp only [applyListMat, adjoinMat_smul, ih]

theorem applyListMat_outer_vw (L : List (ClockInstr K J data))
    (v w : Vec K (posPorts J ++ data)) :
    applyListMat L (v ⬝ w†) = ClockInstr.applyList L v ⬝ (ClockInstr.applyList L w)† := by
  induction L generalizing v w with
  | nil => rfl
  | cons instr rest ih =>
    simp only [applyListMat, ClockInstr.applyList, adjoinMat]
    have h1 : instr.mat ⬝ (v ⬝ w†) ⬝ instr.mat† =
        (instr.mat ⬝ v) ⬝ (instr.mat ⬝ w)† := by
      rw [Mat.adj_mul]
      simp only [Mat.mul_assoc]
    rw [h1, ih]

/-- General-width pending projection `p₀ = 0` on density matrices. -/
def contStateRaw {d : Ports} (ρ : Mat K (posPorts J ++ d) (posPorts J ++ d)) :
    Mat K (posPorts J ++ d) (posPorts J ++ d) :=
  pendingMat ⬝ ρ ⬝ (pendingMat (J := J) (data := d))†

/-- General-width halting branch (`p₀ = 1`) before tracing out `pos`. -/
def haltStateRaw {d : Ports} (ρ : Mat K (posPorts J ++ d) (posPorts J ++ d)) :
    Mat K (posPorts J ++ d) (posPorts J ++ d) :=
  runningMat J d ⬝ ρ ⬝ (runningMat J d)†

theorem contStateRaw_outer_vw {d : Ports} (v w : Vec K (posPorts J ++ d)) :
    contStateRaw (v ⬝ w†) = projPending v ⬝ (projPending w)† := by
  simp only [contStateRaw, projPending]
  rw [Mat.adj_mul]
  simp only [Mat.mul_assoc]

theorem contStateRaw_add {d : Ports} (A B : Mat K (posPorts J ++ d) (posPorts J ++ d)) :
    contStateRaw (A + B) = contStateRaw A + contStateRaw B := by
  simp only [contStateRaw, Mat.mul_add, Mat.add_mul]

theorem contStateRaw_smul {d : Ports} (c : K) (A : Mat K (posPorts J ++ d) (posPorts J ++ d)) :
    contStateRaw (c •ₘ A) = c •ₘ contStateRaw A :=
  adjoinMat_smul _ c A

theorem haltReturn_add (A B : Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env))) :
    haltReturn (A + B) = haltReturn A + haltReturn B := by
  simp only [haltReturn, haltState, Mat.mul_add, Mat.add_mul, ptraceL_add, ptraceR_add]

theorem haltReturn_smul (c : K)
    (A : Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env))) :
    haltReturn (c •ₘ A) = c •ₘ haltReturn A := by
  simp only [haltReturn, haltState]
  change Mat.ptraceR data env (Mat.ptraceL (posPorts J) (data ++ env)
    (adjoinMat (runningMat J (data ++ env)) (c •ₘ A))) = _
  rw [adjoinMat_smul, ptraceL_smul, ptraceR_smul]
  rfl

/-- Multi-round live state on a fixed instruction list `L` starting from `ρ` (`docs/operational-semantics.tex` §5.2). -/
def roundLiveRaw {d : Ports} (L : List (ClockInstr K J d)) (ρ : Mat K d d) : Nat →
    Mat K (posPorts J ++ d) (posPorts J ++ d)
  | 0 => applyListMat L (initMat ρ)
  | r + 1 => applyListMat L (contStateRaw (roundLiveRaw L ρ r))

theorem roundLiveRaw_add {d : Ports} (L : List (ClockInstr K J d)) (A B : Mat K d d) (r : Nat) :
    roundLiveRaw L (A + B) r = roundLiveRaw L A r + roundLiveRaw L B r := by
  induction r with
  | zero => simp only [roundLiveRaw, initMat_add, applyListMat_add]
  | succ r ih => simp only [roundLiveRaw, ih, contStateRaw_add, applyListMat_add]

theorem roundLiveRaw_smul {d : Ports} (L : List (ClockInstr K J d)) (c : K) (A : Mat K d d) (r : Nat) :
    roundLiveRaw L (c •ₘ A) r = c •ₘ roundLiveRaw L A r := by
  induction r with
  | zero => simp only [roundLiveRaw, initMat_smul, applyListMat_smul]
  | succ r ih => simp only [roundLiveRaw, ih, contStateRaw_smul, applyListMat_smul]

/-- Operational returned data density matrix in round `r` (tracing out `pos` and `env`). -/
def roundReturnedMat (L : List (ClockInstr K J (data ++ env))) (e₀ : Basis env)
    (ρ₀ : Mat K data data) (r : Nat) : Mat K data data :=
  haltReturn (roundLiveRaw L (ρ₀ ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) r)

private theorem initRun_apply_split (v₀ : Vec K data) (p : Basis (posPorts J)) (d : Basis data) :
    initRun v₀ (Basis.append p d) () =
      (if p = oneHotBasis 0 then (1 : K) else 0) * v₀ d () := by
  have h0 : () = Basis.append (xs := []) (ys := []) () () := rfl
  conv => lhs; rw [h0]; simp only [initRun, Mat.kron_apply_append, Mat.ket_apply]

theorem initMat_outer_vw {d : Ports} (v₀ w₀ : Vec K d) :
    initMat (J := J) (v₀ ⬝ w₀†) = initRun v₀ ⬝ (initRun w₀)† := by
  ext pd' pd
  rw [← Basis.append_split pd', ← Basis.append_split pd]
  simp only [initMat, Mat.kron_apply_append, Mat.mul_apply, bsum_nil, Mat.adj_apply, Mat.ket_apply,
    initRun_apply_split, star_mul']
  grind

theorem roundLiveRaw_outer_vw {d : Ports} (L : List (ClockInstr K J d))
    (v₀ w₀ : Vec K d) (r : Nat) :
    roundLiveRaw L (v₀ ⬝ w₀†) r =
      ClockInstr.applyList L (ClockInstr.roundEntrance L v₀ r) ⬝
        (ClockInstr.applyList L (ClockInstr.roundEntrance L w₀ r))† := by
  induction r with
  | zero =>
    simp only [roundLiveRaw, ClockInstr.roundEntrance]
    rw [initMat_outer_vw, applyListMat_outer_vw]
  | succ r' ih =>
    simp only [roundLiveRaw, ClockInstr.roundEntrance]
    rw [ih, contStateRaw_outer_vw, applyListMat_outer_vw]

private theorem getBit_oneHot_eq_one_iff {J' : Nat} (k : Fin (J' + 1)) :
    getBit (oneHotBasis k) 0 = 1 ↔ k = 0 := by
  rw [getBit_oneHotBasis]
  by_cases hk : (0 : Fin (J' + 1)) = k
  · constructor
    · intro _; exact hk.symm
    · intro _; simp [hk]
  · constructor
    · intro h; simp [hk] at h
    · intro hk0; exact absurd hk0.symm hk

/-- For any two one-hot state vectors `u, z`, tracing out `posPorts J` after `haltStateRaw`
yields the outer product of their active `p₀ = 1` sectors. -/
theorem ptraceL_haltStateRaw_outer_vw {d : Ports} {u z : Vec K (posPorts J ++ d)}
    (hu : InOneHot u) (hz : InOneHot z) :
    Mat.ptraceL (posPorts J) d (haltStateRaw (u ⬝ z†)) =
      sector u 0 ⬝ (sector z 0)† := by
  ext de' de
  simp only [Mat.ptraceL, haltStateRaw, runningMat, Mat.mul_apply, bsum_nil, Mat.diag_apply,
    Mat.adj_apply]
  have hterm : ∀ p : Basis (posPorts J),
      (bsum (posPorts J ++ d) fun x =>
        (bsum (posPorts J ++ d) fun b =>
          (if b = Basis.append p de' then
            (if getBit (Basis.split b).1 0 = 1 then (1 : K) else 0) else 0) *
            (u b () * star (z x ()))) *
        star (if x = p.append de then
          if getBit (Basis.split x).1 0 = 1 then 1 else 0 else 0)) =
      if p = oneHotBasis 0 then u (Basis.append (oneHotBasis 0) de') () *
        star (z (Basis.append (oneHotBasis 0) de) ()) else 0 := by
    intro p
    have h1 : ∀ x : Basis (posPorts J ++ d),
        (bsum (posPorts J ++ d) fun b =>
          (if b = Basis.append p de' then
            (if getBit (Basis.split b).1 0 = 1 then (1 : K) else 0) else 0) *
            (u b () * star (z x ()))) =
        (if getBit p 0 = 1 then u (Basis.append p de') () else 0) * star (z x ()) := by
      intro x
      have hf : ∀ b : Basis (posPorts J ++ d),
          (if b = Basis.append p de' then
            (if getBit (Basis.split b).1 0 = 1 then (1 : K) else 0) else 0) *
            (u b () * star (z x ())) =
          if b = Basis.append p de' then
            (if getBit p 0 = 1 then u (Basis.append p de') () else 0) * star (z x ())
          else 0 := by
        intro b
        by_cases hb : b = Basis.append p de'
        · subst hb; simp only [Basis.split_append, ite_true]; split <;> simp
        · simp [hb]
      rw [bsum_congr hf, bsum_ite_eq]
    rw [bsum_congr (fun x => by rw [h1 x])]
    have h2 : ∀ x : Basis (posPorts J ++ d),
        ((if getBit p 0 = 1 then u (Basis.append p de') () else 0) * star (z x ())) *
          star (if x = Basis.append p de then if getBit (Basis.split x).1 0 = 1 then 1 else 0 else 0) =
        if x = Basis.append p de then
          (if getBit p 0 = 1 then u (Basis.append p de') () else 0) *
            (if getBit p 0 = 1 then star (z (Basis.append p de) ()) else 0)
        else 0 := by
      intro x
      by_cases hx : x = Basis.append p de
      · subst hx; simp only [Basis.split_append, ite_true]
        by_cases hp1 : getBit p 0 = 1 <;> simp [hp1, star_one', star_zero]
      · simp [hx, star_zero]
    rw [bsum_congr h2, bsum_ite_eq]
    by_cases hp0 : p = oneHotBasis 0
    · subst hp0
      have hb0 : getBit (oneHotBasis (J := J) 0) 0 = 1 := (getBit_oneHot_eq_one_iff 0).mpr rfl
      simp [hb0]
    · by_cases hoh : IsOneHotB p
      · obtain ⟨k, hk⟩ := (isOneHotB_iff_exists p).mp hoh
        have hk0 : k ≠ 0 := fun e => hp0 (hk.trans (e ▸ rfl))
        have hnb : getBit p 0 ≠ 1 := by
          intro e; rw [hk, getBit_oneHot_eq_one_iff] at e; exact hk0 e
        simp [hp0, hnb]
      · rw [hu p de' hoh, hz p de hoh, star_zero]
        split <;> simp
  refine (bsum_congr fun p => hterm p).trans ?_
  rw [bsum_ite_eq]
  simp only [sector_apply]

/-- Marked-dilation operational channel of an instruction list `L` at round `r` (`SuperOp K data data`):
prepares `|e₀⟩⟨e₀|` on `env`, executes `r` rounds of `L`, measures `p₀ = 1`, and traces out `pos` and `env`. -/
def roundChannel (L : List (ClockInstr K J (data ++ env))) (e₀ : Basis env) (r : Nat) :
    SuperOp K data data where
  apply ρ₀ := roundReturnedMat L e₀ ρ₀ r
  map_add ρ₁ ρ₂ := by
    simp only [roundReturnedMat, kron_ketBra_add, roundLiveRaw_add, haltReturn_add]
  map_smul c ρ₀ := by
    simp only [roundReturnedMat, kron_ketBra_smul, roundLiveRaw_smul, haltReturn_smul]

/-- Partial-trace doubled pure-tensor CP channel `ρ₀ ↦ Tr_env(V (ρ₀ ⊗ |e₀⟩⟨e₀|) V†)`. -/
def traceEnvAdjoin (e₀ : Basis env) (V : Mat K (data ++ env) (data ++ env)) :
    SuperOp K data data where
  apply ρ₀ := Mat.ptraceR data env (adjoinMat V (ρ₀ ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)))
  map_add ρ₁ ρ₂ := by
    simp only [kron_ketBra_add, adjoinMat_add, ptraceR_add]
  map_smul c ρ₀ := by
    simp only [kron_ketBra_smul, adjoinMat_smul, ptraceR_smul]

private theorem kron_ketBra_outer_vw (v w : Vec K data) (e₀ : Basis env) :
    (v ⬝ w†) ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†) =
      (v ⊗ₖ Mat.ket e₀) ⬝ (w ⊗ₖ Mat.ket e₀)† := by
  ext de' de
  rw [← Basis.append_split de', ← Basis.append_split de]
  simp only [Mat.mul_apply, List.nil_append, bsum_nil, Mat.adj_apply,
    Mat.ket_apply, Mat.kron_apply, Basis.split_append, Basis.split_nil_left, star_mul']
  by_cases he' : (Basis.split de').2 = e₀ <;> by_cases he : (Basis.split de).2 = e₀ <;>
    simp only [he', he, ite_true, ite_false, star_one', star_zero,
      K_mul_one, K_mul_zero, K_zero_mul]

/-- **Marked Dilation & Transfer-Polynomial Bridge (`docs/operational-semantics.tex` §5.2)**:
For any distinct-wait instruction list `L`, the round-`r` operational clock channel equals
`Tr_env ∘ Dbl([z^r] U_L(z))` on **every** density matrix (pure or mixed). -/
theorem marked_dilation_channel (L : List (ClockInstr K J (data ++ env)))
    (hNodup : ClockInstr.DistinctSites L) (e₀ : Basis env) (r : Nat) :
    roundChannel L e₀ r = traceEnvAdjoin e₀ (ClockInstr.transferPoly L r) := by
  refine superOp_eq_of_ket_bra fun y x => ?_
  change roundReturnedMat L e₀ (Mat.ket y ⬝ (Mat.ket x)†) r =
    Mat.ptraceR data env (adjoinMat (ClockInstr.transferPoly L r)
      ((Mat.ket y ⬝ (Mat.ket x)†) ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)))
  rw [roundReturnedMat, kron_ketBra_outer_vw, roundLiveRaw_outer_vw]
  change Mat.ptraceR data env (Mat.ptraceL (posPorts J) (data ++ env)
      (haltStateRaw _)) = _
  rw [ptraceL_haltStateRaw_outer_vw
    (ClockInstr.applyList_preserves_oneHot L (ClockInstr.roundEntrance_inOneHot L _ r))
    (ClockInstr.applyList_preserves_oneHot L (ClockInstr.roundEntrance_inOneHot L _ r))]
  change Mat.ptraceR data env
      (ClockInstr.roundReturned L (Mat.ket y ⊗ₖ Mat.ket e₀) r ⬝
        (ClockInstr.roundReturned L (Mat.ket x ⊗ₖ Mat.ket e₀) r)†) =
    Mat.ptraceR data env
      (adjoinMat (ClockInstr.transferPoly L r)
        ((Mat.ket y ⊗ₖ Mat.ket e₀) ⬝ (Mat.ket x ⊗ₖ Mat.ket e₀)†))
  rw [ClockInstr.roundReturned_eq_transferPoly L hNodup,
      ClockInstr.roundReturned_eq_transferPoly L hNodup]
  unfold adjoinMat
  rw [Mat.adj_mul]
  simp only [Mat.mul_assoc]

/-- Cumulative operational returned channel through rounds `0 .. n - 1`:
`cumulativeChannel L e₀ n = Σ_{r < n} roundChannel L e₀ r`. -/
def cumulativeChannel (L : List (ClockInstr K J (data ++ env))) (e₀ : Basis env) :
    Nat → SuperOp K data data
  | 0 => SuperOp.zero
  | n + 1 => cumulativeChannel L e₀ n + roundChannel L e₀ n

theorem cumulativeChannel_eq_sum (L : List (ClockInstr K J (data ++ env))) (e₀ : Basis env)
    (n : Nat) :
    cumulativeChannel L e₀ n = SuperOp.sum n (fun r => roundChannel L e₀ r.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SuperOp.sum_succ', cumulativeChannel, ih]
    rfl

end ListChannels
end MarkedDilation

/-! ## 3. Density-Matrix Unfolding Preservation (`docs/operational-semantics.tex` §5.4) -/

section DensityUnfold
variable {K : Type} [Scalar K] {J : Nat} {data env : Ports}

private theorem ptraceR_ketBra_outer {d e : Ports} (u z : Vec K d) (e₀ : Basis e) :
    Mat.ptraceR d e ((u ⊗ₖ Mat.ket e₀) ⬝ (z ⊗ₖ Mat.ket e₀)†) = u ⬝ z† := by
  ext d' d₀
  simp only [Mat.ptraceR, Mat.mul_apply, List.nil_append, bsum_nil, Mat.adj_apply, Mat.kron_apply,
    Basis.split_append, Basis.split_nil_left, Mat.ket_apply, star_mul']
  have hf : ∀ b : Basis e,
      (u d' () * if b = e₀ then (1 : K) else 0) * (star (z d₀ ()) * star (if b = e₀ then (1 : K) else 0)) =
      if b = e₀ then u d' () * star (z d₀ ()) else 0 := by
    intro b
    by_cases hb : b = e₀ <;> simp only [hb, ite_true, ite_false, star_one', star_zero,
      K_mul_one, K_mul_zero]
  refine (bsum_congr fun b => hf b).trans (bsum_ite_eq e e₀ _)

private theorem embedMat_outer_vw (ΔJ : Nat) (e₀ : Basis env)
    (u z : Vec K (posPorts J ++ data)) :
    embedMat ΔJ e₀ (u ⬝ z†) = embedState ΔJ e₀ u ⬝ (embedState ΔJ e₀ z)† := by
  ext pde' pde
  rw [← Basis.append_split pde', ← Basis.append_split (Basis.split pde').2,
      ← Basis.append_split pde, ← Basis.append_split (Basis.split pde).2]
  rw [embedMat_apply]
  simp only [Mat.mul_apply, bsum_nil, Mat.adj_apply, embedState_apply]
  split <;> rename_i h
  · simp [h]
  · by_cases h1 : isOldPos ΔJ (Basis.split pde').1 = true ∧ (Basis.split (Basis.split pde').2).2 = e₀
    · have h2 : ¬(isOldPos ΔJ (Basis.split pde).1 = true ∧ (Basis.split (Basis.split pde).2).2 = e₀) :=
        fun h2 => h ⟨h1.1, h1.2, h2.1, h2.2⟩
      simp [h1, h2, star_zero, K_mul_zero]
    · simp [h1, K_zero_mul]

/-- **Density-Matrix Extension / Unfolding Preservation (`docs/operational-semantics.tex` §5.4)**:
For any one-step expansion `t₀ → t₁` with frontier depth `≥ n + 1` and any mixed density matrix
`ρ : Mat K data data`, through every sweep `r ≤ n`:
1. The end-of-sweep live density matrix in `t₁` is the exact `embedMat` of `t₀`'s live matrix.
2. The round-`r` returned active data matrix after tracing out `pos` and fresh `env` equals
   `t₀`'s returned active matrix. -/
theorem unfolding_preservation_mat (ΔJ n : Nat) (e₀ : Basis env)
    (t₀ : UnfoldTree K J data) (t₁ : UnfoldTree K (J + ΔJ) (data ++ env))
    (hExp : IsExpansion ΔJ t₀ t₁)
    (hWG₀ : UnfoldTree.WellGuarded t₀)
    (hMin : UnfoldTree.MinFrontierDepth (n + 1) t₀)
    (hNodup₁ : ClockInstr.DistinctSites (UnfoldTree.flatten t₁))
    (r : Nat) (hr : r ≤ n) :
    ∀ ρ : Mat K data data,
      roundLiveRaw (UnfoldTree.flatten t₁) (ρ ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) r =
        embedMat ΔJ e₀ (roundLiveRaw (UnfoldTree.flatten t₀) ρ r) ∧
      Mat.ptraceR data env
          (Mat.ptraceL (posPorts (J + ΔJ)) (data ++ env)
            (haltStateRaw (roundLiveRaw (UnfoldTree.flatten t₁)
              (ρ ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) r))) =
        Mat.ptraceL (posPorts J) data
          (haltStateRaw (roundLiveRaw (UnfoldTree.flatten t₀) ρ r)) := by
  have hRank1 : ∀ y x : Basis data,
      roundLiveRaw (UnfoldTree.flatten t₁)
          ((Mat.ket y ⬝ (Mat.ket x)†) ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) r =
        embedMat ΔJ e₀ (roundLiveRaw (UnfoldTree.flatten t₀) (Mat.ket y ⬝ (Mat.ket x)†) r) ∧
      Mat.ptraceR data env
          (Mat.ptraceL (posPorts (J + ΔJ)) (data ++ env)
            (haltStateRaw (roundLiveRaw (UnfoldTree.flatten t₁)
              ((Mat.ket y ⬝ (Mat.ket x)†) ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) r))) =
        Mat.ptraceL (posPorts J) data
          (haltStateRaw (roundLiveRaw (UnfoldTree.flatten t₀) (Mat.ket y ⬝ (Mat.ket x)†) r)) := by
    intro y x
    have hy := unfolding_preservation ΔJ n e₀ t₀ t₁ hExp hWG₀ hMin hNodup₁ (Mat.ket y) r hr
    have hx := unfolding_preservation ΔJ n e₀ t₀ t₁ hExp hWG₀ hMin hNodup₁ (Mat.ket x) r hr
    rw [kron_ketBra_outer_vw, roundLiveRaw_outer_vw, roundLiveRaw_outer_vw]
    constructor
    · rw [hy.2.1, hx.2.1, embedMat_outer_vw]
    · rw [ptraceL_haltStateRaw_outer_vw
          (ClockInstr.applyList_preserves_oneHot _ (ClockInstr.roundEntrance_inOneHot _ _ r))
          (ClockInstr.applyList_preserves_oneHot _ (ClockInstr.roundEntrance_inOneHot _ _ r)),
        ptraceL_haltStateRaw_outer_vw
          (ClockInstr.applyList_preserves_oneHot _ (ClockInstr.roundEntrance_inOneHot _ _ r))
          (ClockInstr.applyList_preserves_oneHot _ (ClockInstr.roundEntrance_inOneHot _ _ r))]
      change Mat.ptraceR data env
          (ClockInstr.roundReturned (UnfoldTree.flatten t₁) (Mat.ket y ⊗ₖ Mat.ket e₀) r ⬝
            (ClockInstr.roundReturned (UnfoldTree.flatten t₁) (Mat.ket x ⊗ₖ Mat.ket e₀) r)†) =
        ClockInstr.roundReturned (UnfoldTree.flatten t₀) (Mat.ket y) r ⬝
          (ClockInstr.roundReturned (UnfoldTree.flatten t₀) (Mat.ket x) r)†
      rw [hy.2.2, hx.2.2, ptraceR_ketBra_outer]
  let L1 : SuperOp K data (posPorts (J + ΔJ) ++ (data ++ env)) :=
    { apply := fun ρ => roundLiveRaw (UnfoldTree.flatten t₁) (ρ ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) r
      map_add := fun A B => by simp only [kron_ketBra_add, roundLiveRaw_add]
      map_smul := fun c A => by simp only [kron_ketBra_smul, roundLiveRaw_smul] }
  let R1 : SuperOp K data (posPorts (J + ΔJ) ++ (data ++ env)) :=
    { apply := fun ρ => embedMat ΔJ e₀ (roundLiveRaw (UnfoldTree.flatten t₀) ρ r)
      map_add := fun A B => by
        simp only [roundLiveRaw_add]
        ext a b
        rw [← Basis.append_split a, ← Basis.append_split (Basis.split a).2,
            ← Basis.append_split b, ← Basis.append_split (Basis.split b).2]
        simp only [embedMat_apply, Mat.add_apply]
        split <;> simp
      map_smul := fun c A => by
        simp only [roundLiveRaw_smul]
        ext a b
        rw [← Basis.append_split a, ← Basis.append_split (Basis.split a).2,
            ← Basis.append_split b, ← Basis.append_split (Basis.split b).2]
        simp only [embedMat_apply, Mat.smul_apply]
        split <;> simp }
  let L2 : SuperOp K data data :=
    { apply := fun ρ => Mat.ptraceR data env (Mat.ptraceL (posPorts (J + ΔJ)) (data ++ env)
        (haltStateRaw (L1.apply ρ)))
      map_add := fun A B => by
        simp only [L1.map_add, haltStateRaw, Mat.mul_add, Mat.add_mul, ptraceL_add, ptraceR_add]
      map_smul := fun c A => by
        rw [L1.map_smul]
        change Mat.ptraceR data env (Mat.ptraceL (posPorts (J + ΔJ)) (data ++ env)
          (adjoinMat _ (c •ₘ L1.apply A))) = _
        rw [adjoinMat_smul, ptraceL_smul, ptraceR_smul]
        rfl }
  let R2 : SuperOp K data data :=
    { apply := fun ρ => Mat.ptraceL (posPorts J) data
        (haltStateRaw (roundLiveRaw (UnfoldTree.flatten t₀) ρ r))
      map_add := fun A B => by
        simp only [roundLiveRaw_add, haltStateRaw, Mat.mul_add, Mat.add_mul, ptraceL_add]
      map_smul := fun c A => by
        rw [roundLiveRaw_smul]
        change Mat.ptraceL (posPorts J) data (adjoinMat _ (c •ₘ _)) = _
        rw [adjoinMat_smul, ptraceL_smul]
        rfl }
  have hEq1 : L1 = R1 := superOp_eq_of_ket_bra fun y x => (hRank1 y x).1
  have hEq2 : L2 = R2 := superOp_eq_of_ket_bra fun y x => (hRank1 y x).2
  intro ρ
  exact ⟨congrArg (fun F : SuperOp K _ _ => F.apply ρ) hEq1,
         congrArg (fun F : SuperOp K _ _ => F.apply ρ) hEq2⟩

end DensityUnfold

/-! ## 4. First-Order Graded Loop Adequacy (`returnLe_eq_gradedSum`, `docs/operational-semantics.tex` §5.4) -/

section FirstOrderAdequacy
variable {K : Type} [Scalar K] {data auxEnv : Ports}

/-- Environment block for a single loop step (eq. (4)):
one fresh boolean continuation qubit `[2]` paired with `auxEnv`. -/
abbrev stepEnv (auxEnv : Ports) : Ports := [2] ++ auxEnv

/-- Continuation bit predicate on `Basis (stepEnv auxEnv)`: true iff the `[2]` qubit is `|1⟩`. -/
def isContBit (s : Basis (stepEnv auxEnv)) : Bool := s.1 == 1

/-- Exit projector `I - P_cont` on `data ++ stepEnv auxEnv`. -/
def stepExitProj : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv) :=
  Mat.diag (fun ds => if isContBit (Basis.split ds).2 then 0 else 1)

/-- Continuation projector `P_cont` on `data ++ stepEnv auxEnv`. -/
def stepContProj : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv) :=
  Mat.diag (fun ds => if isContBit (Basis.split ds).2 then 1 else 0)

/-- Single-step exiting superoperator `B₀(ρ) = Tr_E ((I - P_cont) U (ρ ⊗ |e₀⟩⟨e₀|) U† (I - P_cont))`. -/
def loopExitOp (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv))
    (e₀ : Basis (stepEnv auxEnv)) : SuperOp K data data :=
  traceEnvAdjoin e₀ (stepExitProj ⬝ U)

/-- Single-step continuing superoperator `D₀(ρ) = Tr_E (P_cont U (ρ ⊗ |e₀⟩⟨e₀|) U† P_cont)`. -/
def loopContOp (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv))
    (e₀ : Basis (stepEnv auxEnv)) : SuperOp K data data :=
  traceEnvAdjoin e₀ (stepContProj ⬝ U)

theorem loopStep_trace_preserving
    {U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)} (hU : U.Unitary)
    (e₀ : Basis (stepEnv auxEnv)) (σ : Mat K data data) :
    Mat.trace ((loopExitOp U e₀).apply σ) + Mat.trace ((loopContOp U e₀).apply σ) =
      Mat.trace σ := by
  simp only [loopExitOp, loopContOp, traceEnvAdjoin, Mat.trace_ptraceR]
  have he : Mat.trace (σ ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) = Mat.trace σ := by
    rw [Mat.trace_kron, Mat.trace_mul_comm]
    have hiso : (Mat.ket e₀ : Mat K [] (stepEnv auxEnv)).Isometry := by
      unfold Mat.Isometry; funext u v; cases u; cases v
      simp only [Mat.mul_apply, Mat.adj_apply, Mat.ket_apply, Mat.id_apply, ite_true]
      have hf : ∀ x : Basis (stepEnv auxEnv),
          star (if x = e₀ then (1 : K) else 0) * (if x = e₀ then (1 : K) else 0) =
          if x = e₀ then (1 : K) else 0 := by
        intro x; by_cases hx : x = e₀ <;> simp [hx, star_one', star_zero]
      rw [bsum_congr hf, bsum_ite_eq]
    rw [hiso]
    have htr1 : Mat.trace (Mat.id [] : Mat K [] []) = 1 := by simp [Mat.trace, Mat.id_apply]
    rw [htr1, K_mul_one]
  let ρE := σ ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)
  have hsumP : (stepExitProj (K := K) (data := data) (auxEnv := auxEnv))† ⬝ stepExitProj +
      (stepContProj (K := K) (data := data) (auxEnv := auxEnv))† ⬝ stepContProj =
      Mat.id (data ++ stepEnv auxEnv) := by
    have ha1 : (stepExitProj (K := K) (data := data) (auxEnv := auxEnv))† = stepExitProj :=
      diag_adj_real _ fun ds => by split <;> simp
    have ha2 : (stepContProj (K := K) (data := data) (auxEnv := auxEnv))† = stepContProj :=
      diag_adj_real _ fun ds => by split <;> simp
    rw [ha1, ha2]
    unfold stepExitProj stepContProj
    rw [Mat.diag_mul_diag, Mat.diag_mul_diag, Mat.diag_add, ← Mat.diag_one]
    refine Mat.diag_congr fun ds => ?_
    cases isContBit (Basis.split ds).2 <;> simp
  unfold adjoinMat
  have hA : Mat.trace ((stepExitProj ⬝ U) ⬝ ρE ⬝ (stepExitProj ⬝ U)†) =
      Mat.trace ((stepExitProj† ⬝ stepExitProj) ⬝ (U ⬝ ρE ⬝ U†)) := by
    rw [Mat.adj_mul]
    calc Mat.trace (((stepExitProj ⬝ U) ⬝ ρE) ⬝ (U† ⬝ stepExitProj†))
        = Mat.trace ((stepExitProj ⬝ (U ⬝ ρE ⬝ U†)) ⬝ stepExitProj†) := by
          simp only [Mat.mul_assoc]
      _ = Mat.trace (stepExitProj† ⬝ (stepExitProj ⬝ (U ⬝ ρE ⬝ U†))) :=
          Mat.trace_mul_comm _ _
      _ = Mat.trace ((stepExitProj† ⬝ stepExitProj) ⬝ (U ⬝ ρE ⬝ U†)) := by
          rw [← Mat.mul_assoc]
  have hB : Mat.trace ((stepContProj ⬝ U) ⬝ ρE ⬝ (stepContProj ⬝ U)†) =
      Mat.trace ((stepContProj† ⬝ stepContProj) ⬝ (U ⬝ ρE ⬝ U†)) := by
    rw [Mat.adj_mul]
    calc Mat.trace (((stepContProj ⬝ U) ⬝ ρE) ⬝ (U† ⬝ stepContProj†))
        = Mat.trace ((stepContProj ⬝ (U ⬝ ρE ⬝ U†)) ⬝ stepContProj†) := by
          simp only [Mat.mul_assoc]
      _ = Mat.trace (stepContProj† ⬝ (stepContProj ⬝ (U ⬝ ρE ⬝ U†))) :=
          Mat.trace_mul_comm _ _
      _ = Mat.trace ((stepContProj† ⬝ stepContProj) ⬝ (U ⬝ ρE ⬝ U†)) := by
          rw [← Mat.mul_assoc]
  rw [hA, hB, ← trace_add, ← Mat.add_mul, hsumP, Mat.id_mul, Mat.trace_mul_comm, ← Mat.mul_assoc,
      hU.1, Mat.id_mul]
  exact he

/-- `m`-fold concatenation of `stepEnv auxEnv`. -/
def envPow (stepEnv : Ports) : Nat → Ports
  | 0 => []
  | m + 1 => envPow stepEnv m ++ stepEnv

/-- Fresh `|e₀⟩^{⊗ m}` input assignment on `envPow stepEnv m`. -/
def e₀Pow (stepEnv : Ports) (e₀ : Basis stepEnv) : (m : Nat) → Basis (envPow stepEnv m)
  | 0 => ()
  | m + 1 => Basis.append (e₀Pow stepEnv e₀ m) e₀

/-- Project out the `k`-th step block from `Basis (envPow stepEnv m)`. -/
def getStep {stepEnv : Ports} (e₀ : Basis stepEnv) :
    (m : Nat) → Nat → Basis (envPow stepEnv m) → Basis stepEnv
  | 0, _, _ => e₀
  | m + 1, k, h =>
    if k = m then (Basis.split h).2
    else getStep e₀ m k (Basis.split h).1

/-- Test equality of all step blocks EXCEPT block `k`. -/
def eqExcept {stepEnv : Ports} :
    (m : Nat) → Nat → Basis (envPow stepEnv m) → Basis (envPow stepEnv m) → Bool
  | 0, _, _, _ => true
  | m + 1, k, h', h =>
    let p' := (Basis.split h').1
    let s' := (Basis.split h').2
    let p := (Basis.split h).1
    let s := (Basis.split h).2
    if k = m then p' == p
    else (s' == s) && eqExcept m k p' p

theorem eqExcept_getStep {stepEnv : Ports} (e₀ : Basis stepEnv) :
    ∀ (m k i : Nat) (h' h : Basis (envPow stepEnv m)),
      eqExcept m k h' h = true → i ≠ k → getStep e₀ m i h' = getStep e₀ m i h
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, k, i, h', h, heq, hik => by
    simp only [eqExcept] at heq
    simp only [getStep]
    by_cases hkm : k = m
    · subst hkm
      simp only [ite_true] at heq
      have him : i ≠ k := hik
      simp only [him, ite_false]
      have hp : (Basis.split h').1 = (Basis.split h).1 := eq_of_beq heq
      rw [hp]
    · simp only [hkm, ite_false, Bool.and_eq_true] at heq
      by_cases him : i = m
      · subst him
        simp only [ite_true]
        exact eq_of_beq heq.1
      · simp only [him, ite_false]
        exact eqExcept_getStep e₀ m k i _ _ heq.2 hik

/-- Conjunction of continuation bits `0 .. k - 1` in `Basis (envPow stepEnv m)`. -/
def allContPrefix {stepEnv : Ports} (isC : Basis stepEnv → Bool) (e₀ : Basis stepEnv) :
    Nat → (m : Nat) → Basis (envPow stepEnv m) → Bool
  | 0, _, _ => true
  | k + 1, m, h => allContPrefix isC e₀ k m h && isC (getStep e₀ m k h)

theorem allContPrefix_mono {stepEnv : Ports} (isC : Basis stepEnv → Bool) (e₀ : Basis stepEnv)
    {k₁ k₂ m : Nat} (hle : k₁ ≤ k₂) (h : Basis (envPow stepEnv m)) :
    allContPrefix isC e₀ k₂ m h = true → allContPrefix isC e₀ k₁ m h = true := by
  intro h2
  induction hle with
  | refl => exact h2
  | step _ ih =>
    simp only [allContPrefix, Bool.and_eq_true] at h2
    exact ih h2.1

/-- Lift single-step unitary `U` to act on `(data, block k)` inside `data ++ envPow stepEnv M`,
leaving all blocks `i ≠ k` strictly untouched. -/
def stepGate (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (M k : Nat) :
    Mat K (data ++ envPow (stepEnv auxEnv) M) (data ++ envPow (stepEnv auxEnv) M) :=
  fun dh' dh =>
    if eqExcept M k (Basis.split dh').2 (Basis.split dh).2 then
      U (Basis.append (Basis.split dh').1 (getStep e₀ M k (Basis.split dh').2))
        (Basis.append (Basis.split dh).1 (getStep e₀ M k (Basis.split dh).2))
    else 0

/-- Guard on `data ++ envPow (stepEnv auxEnv) M` checking continuation bits `0 .. k - 1`. -/
def stepGuard (e₀ : Basis (stepEnv auxEnv)) (M k : Nat) :
    Basis (data ++ envPow (stepEnv auxEnv) M) → Bool :=
  fun dh => allContPrefix isContBit e₀ k M (Basis.split dh).2

theorem stepGate_respects_stepGuard (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (M k : Nat) :
    RespectsGuard (stepGate e₀ U M k) (stepGuard e₀ M k) := by
  intro dh' dh hne
  simp only [stepGate]
  by_cases heq : eqExcept M k (Basis.split dh').2 (Basis.split dh).2 = true
  · exfalso; apply hne
    have hagree : ∀ j, j < k →
        allContPrefix isContBit e₀ j M (Basis.split dh').2 =
        allContPrefix isContBit e₀ j M (Basis.split dh).2 := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j' ihj =>
        simp only [allContPrefix]
        rw [ihj (Nat.lt_of_succ_lt hj)]
        have hjne : j' ≠ k := Nat.ne_of_lt (Nat.lt_of_succ_lt hj)
        rw [eqExcept_getStep e₀ M k j' _ _ heq hjne]
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [stepGuard, allContPrefix]
      rw [hagree k' (Nat.lt_succ_self k'),
          eqExcept_getStep e₀ M (k' + 1) k' _ _ heq (Nat.ne_of_lt (Nat.lt_succ_self k'))]
  · simp [heq]

/-- Unfolded instruction prefix of length `m` (`0 ≤ m ≤ N + 1`) on `posPorts (N + 1) ++ (data ++ envPow ... (N + 1))`. -/
def loopChainPrefix (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N : Nat) :
    (m : Nat) → m ≤ N + 1 → List (ClockInstr K (N + 1) (data ++ envPow (stepEnv auxEnv) (N + 1)))
  | 0, _ => []
  | m + 1, hm =>
    let site : Fin (N + 2) := ⟨m + 1, by omega⟩
    have hsite : site ≠ 0 := by intro e; have := congrArg Fin.val e; simp [site] at this
    loopChainPrefix e₀ U N m (Nat.le_of_succ_le hm) ++
      [ .gate (guardGate (stepGate e₀ U (N + 1) m) (stepGuard e₀ (N + 1) m))
      , .wait site hsite (stepGuard e₀ (N + 1) (m + 1)) ]

/-- Continuing and exiting polynomial factor matrices at degree `m` / `r`. -/
def contPolyMat (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N : Nat) :
    Nat → Mat K (data ++ envPow (stepEnv auxEnv) (N + 1)) (data ++ envPow (stepEnv auxEnv) (N + 1))
  | 0 => Mat.id _
  | m + 1 => guardProj (stepGuard e₀ (N + 1) (m + 1)) ⬝
      stepGate e₀ U (N + 1) m ⬝ contPolyMat e₀ U N m

def exitPolyMat (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N r : Nat) :
    Mat K (data ++ envPow (stepEnv auxEnv) (N + 1)) (data ++ envPow (stepEnv auxEnv) (N + 1)) :=
  guardNotProj (stepGuard e₀ (N + 1) (r + 1)) ⬝
    stepGate e₀ U (N + 1) r ⬝ contPolyMat e₀ U N r

private theorem guardProj_mono_left {d : Ports} {g₁ g₂ : Basis d → Bool}
    (hle : ∀ x, g₁ x = true → g₂ x = true) :
    guardProj (K := K) g₁ ⬝ guardProj g₂ = guardProj g₁ := by
  unfold guardProj
  rw [Mat.diag_mul_diag]
  refine Mat.diag_congr fun x => ?_
  by_cases h1 : g₁ x = true
  · simp [h1, hle x h1]
  · simp [h1]

private theorem guardProj_mono_mul_guardNot {d : Ports} {g₁ g₂ : Basis d → Bool}
    (hle : ∀ x, g₁ x = true → g₂ x = true) :
    guardProj (K := K) g₁ ⬝ guardNotProj g₂ = Mat.zero := by
  unfold guardProj guardNotProj
  rw [Mat.diag_mul_diag, ← Mat.diag_zero]
  refine Mat.diag_congr fun x => ?_
  by_cases h1 : g₁ x = true
  · simp [h1, hle x h1]
  · simp [h1]

private theorem guardGate_mul_guardProj {d : Ports} (G : Mat K d d) (g : Basis d → Bool)
    (_hR : RespectsGuard G g) :
    guardGate G g ⬝ guardProj g = guardProj g ⬝ G ⬝ guardProj g := by
  ext y x
  simp only [Mat.mul_apply, guardProj, Mat.diag_apply, guardGate]
  have hL : (bsum d fun b =>
      (if g b = true ∧ g y = true then G y b else if g b = false ∧ y = b then 1 else 0) *
      if x = b then if g x = true then (1 : K) else 0 else 0) =
      if g x = true then
        if g y = true then G y x else 0
      else 0 := by
    have hf : ∀ b : Basis d,
        (if g b = true ∧ g y = true then G y b else if g b = false ∧ y = b then 1 else 0) *
        (if x = b then if g x = true then (1 : K) else 0 else 0) =
        if b = x then (if g x = true then if g y = true then G y x else 0 else 0) else 0 := by
      intro b
      by_cases hb : b = x
      · subst b; by_cases hx : g x = true <;> by_cases hy : g y = true <;> simp [hx, hy]
      · have hxb : x ≠ b := fun e => hb e.symm
        simp [hb, hxb]
    rw [bsum_congr hf, bsum_ite_eq]
  have hR' : (bsum d fun b =>
      (bsum d fun b_1 => (if b_1 = y then if g b_1 = true then (1 : K) else 0 else 0) * G b_1 b) *
      if x = b then if g x = true then (1 : K) else 0 else 0) =
      if g x = true then if g y = true then G y x else 0 else 0 := by
    have hf1 : ∀ b : Basis d,
        (bsum d fun b_1 => (if b_1 = y then if g b_1 = true then (1 : K) else 0 else 0) * G b_1 b) =
        if g y = true then G y b else 0 := by
      intro b
      have hff : ∀ b_1 : Basis d,
          (if b_1 = y then if g b_1 = true then (1 : K) else 0 else 0) * G b_1 b =
          if b_1 = y then (if g y = true then G y b else 0) else 0 := by
        intro b_1; by_cases h : b_1 = y
        · subst h; by_cases hy : g b_1 = true <;> simp [hy]
        · simp [h]
      rw [bsum_congr hff, bsum_ite_eq]
    refine (bsum_congr fun b => by rw [hf1 b]).trans ?_
    have hf2 : ∀ b : Basis d,
        (if g y = true then G y b else 0) *
          (if x = b then if g x = true then (1 : K) else 0 else 0) =
        if b = x then (if g x = true then if g y = true then G y x else 0 else 0) else 0 := by
      intro b; by_cases hb : b = x
      · subst b; by_cases hx : g x = true <;> by_cases hy : g y = true <;> simp [hx, hy]
      · have hxb : x ≠ b := fun e => hb e.symm
        simp [hb, hxb]
    rw [bsum_congr hf2, bsum_ite_eq]
  exact hL.trans hR'.symm

private theorem guardProj_stepGate_eq {d : Ports} (G : Mat K d d) (g : Basis d → Bool)
    (hR : RespectsGuard G g) :
    guardProj g ⬝ G ⬝ guardProj g = G ⬝ guardProj g := by
  ext y x
  simp only [Mat.mul_apply, guardProj, Mat.diag_apply]
  have hfL : ∀ b : Basis d,
      (bsum d fun b_1 => (if b_1 = y then if g b_1 = true then (1 : K) else 0 else 0) * G b_1 b) =
      if g y = true then G y b else 0 := by
    intro b
    have hff : ∀ b_1 : Basis d,
        (if b_1 = y then if g b_1 = true then (1 : K) else 0 else 0) * G b_1 b =
        if b_1 = y then (if g y = true then G y b else 0) else 0 := by
      intro b_1; by_cases h : b_1 = y
      · subst h; by_cases hy : g b_1 = true <;> simp [hy]
      · simp [h]
    rw [bsum_congr hff, bsum_ite_eq]
  have h1 : (bsum d fun b => (if g y = true then G y b else 0) *
      if x = b then if g x = true then (1 : K) else 0 else 0) =
      if g x = true then if g y = true then G y x else 0 else 0 := by
    have hf : ∀ b : Basis d,
        (if g y = true then G y b else 0) * (if x = b then if g x = true then (1 : K) else 0 else 0) =
        if b = x then (if g x = true then if g y = true then G y x else 0 else 0) else 0 := by
      intro b; by_cases hb : b = x
      · subst b; by_cases hx : g x = true <;> by_cases hy : g y = true <;> simp [hx, hy]
      · have hxb : x ≠ b := fun e => hb e.symm
        simp [hb, hxb]
    rw [bsum_congr hf, bsum_ite_eq]
  have h2 : (bsum d fun b => G y b * if x = b then if g x = true then (1 : K) else 0 else 0) =
      if g x = true then G y x else 0 := by
    have hf : ∀ b : Basis d,
        G y b * (if x = b then if g x = true then (1 : K) else 0 else 0) =
        if b = x then (if g x = true then G y x else 0) else 0 := by
      intro b; by_cases hb : b = x
      · subst b; by_cases hx : g x = true <;> simp [hx]
      · have hxb : x ≠ b := fun e => hb e.symm
        simp [hb, hxb]
    rw [bsum_congr hf, bsum_ite_eq]
  have hLHS :
      (bsum d fun b =>
        (bsum d fun b_1 => (if b_1 = y then if g b_1 = true then (1 : K) else 0 else 0) * G b_1 b) *
          if x = b then if g x = true then (1 : K) else 0 else 0) =
      if g x = true then if g y = true then G y x else 0 else 0 := by
    calc (bsum d fun b =>
          (bsum d fun b_1 => (if b_1 = y then if g b_1 = true then (1 : K) else 0 else 0) * G b_1 b) *
            if x = b then if g x = true then (1 : K) else 0 else 0)
        = bsum d fun b =>
            (if g y = true then G y b else 0) *
              if x = b then if g x = true then (1 : K) else 0 else 0 :=
          bsum_congr fun b => by rw [hfL b]
      _ = if g x = true then if g y = true then G y x else 0 else 0 := h1
  rw [hLHS, h2]
  by_cases hx : g x = true
  · by_cases hy : g y = true
    · simp [hx, hy]
    · simp only [hx, hy, ite_true]
      exact (hR y x (by simp [hx, hy])).symm
  · simp [hx]

private theorem guardGate_mul_offGuard_mat {d : Ports} (G : Mat K d d) (g : Basis d → Bool)
    {A : Mat K d d} (hA : guardProj g ⬝ A = Mat.zero) :
    guardGate G g ⬝ A = A := by
  ext y x
  simp only [Mat.mul_apply]
  have hA0 : ∀ b, g b = true → A b x = 0 := by
    intro b hb
    have h := congrArg (fun m : Mat K d d => m b x) hA
    rw [Mat.mul_apply, Mat.zero_apply] at h
    have hf : ∀ z : Basis d, guardProj (K := K) g b z * A z x =
        if z = b then A b x else 0 := by
      intro z; simp only [guardProj, Mat.diag_apply]
      by_cases hz : z = b
      · subst hz; simp [hb]
      · simp [hz]
    rw [bsum_congr hf, bsum_ite_eq] at h
    exact h
  have hf : ∀ b : Basis d, guardGate G g y b * A b x = if b = y then A y x else 0 := by
    intro b
    by_cases hb : g b = true
    · rw [hA0 b hb, K_mul_zero]
      by_cases hby : b = y
      · subst hby; simp [hA0 b hb]
      · simp [hby]
    · have hbf : g b = false := Bool.eq_false_iff.mpr hb
      simp only [guardGate, hbf, Bool.false_eq_true, false_and, ite_false, true_and]
      by_cases hby : b = y
      · subst hby; simp
      · have hyb : y ≠ b := fun e => hby e.symm
        simp [hby, hyb]
  rw [bsum_congr hf, bsum_ite_eq]

private theorem contPolyMat_guard (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N m : Nat) :
    guardProj (stepGuard e₀ (N + 1) m) ⬝ contPolyMat e₀ U N m = contPolyMat e₀ U N m := by
  cases m with
  | zero =>
    unfold contPolyMat stepGuard allContPrefix
    rw [Mat.mul_id]
    ext y x
    simp only [guardProj, Mat.diag_apply, Mat.id_apply]
    by_cases h : y = x
    · subst h; simp
    · have h' : x ≠ y := fun e => h e.symm
      simp [h, h']
  | succ m' =>
    simp only [contPolyMat, ← Mat.mul_assoc, guardProj_mul_guardProj]

private theorem exitPolyMat_off_guard (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N r k : Nat)
    (hrk : r < k) :
    guardProj (stepGuard e₀ (N + 1) k) ⬝ exitPolyMat e₀ U N r = Mat.zero := by
  simp only [exitPolyMat, ← Mat.mul_assoc]
  have hle : ∀ dh, stepGuard (data := data) e₀ (N + 1) k dh = true →
      stepGuard (data := data) e₀ (N + 1) (r + 1) dh = true := by
    intro dh hk
    exact allContPrefix_mono isContBit e₀ (by omega) _ hk
  rw [guardProj_mono_mul_guardNot hle, Mat.zero_mul, Mat.zero_mul]

/-- Exact transfer polynomial formula for `loopChainPrefix U N m`:
- for `r < m`: `exitPolyMat U N r`
- for `r = m`: `contPolyMat U N m`
- for `r > m`: `0`. -/
theorem transferPoly_loopChainPrefix (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N m : Nat)
    (hm : m ≤ N + 1) :
    ∀ r, ClockInstr.transferPoly (loopChainPrefix e₀ U N m hm) r =
      if r < m then exitPolyMat e₀ U N r
      else if r = m then contPolyMat e₀ U N m
      else Mat.zero := by
  induction m with
  | zero =>
    intro r
    cases r with
    | zero => rfl
    | succ r' => rfl
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hm)
    intro r
    simp only [loopChainPrefix]
    let site : Fin (N + 2) := ⟨m + 1, by omega⟩
    have hsite : site ≠ 0 := by intro e; have := congrArg Fin.val e; simp [site] at this
    let gInstr : ClockInstr K (N + 1) (data ++ envPow (stepEnv auxEnv) (N + 1)) :=
      .gate (guardGate (stepGate e₀ U (N + 1) m) (stepGuard e₀ (N + 1) m))
    let wInstr : ClockInstr K (N + 1) (data ++ envPow (stepEnv auxEnv) (N + 1)) :=
      .wait site hsite (stepGuard e₀ (N + 1) (m + 1))
    change ClockInstr.transferPoly (loopChainPrefix e₀ U N m (Nat.le_of_succ_le hm) ++ [gInstr, wInstr]) r = _
    have hcons : loopChainPrefix e₀ U N m (Nat.le_of_succ_le hm) ++ [gInstr, wInstr] =
        (loopChainPrefix e₀ U N m (Nat.le_of_succ_le hm) ++ [gInstr]) ++ [wInstr] := by
      simp [List.append_assoc]
    rw [hcons, ClockInstr.transferPoly_append]
    have hsingleW : ∀ k, ClockInstr.transferPoly [wInstr] k = ClockInstr.instrPoly wInstr k :=
      fun k => ClockInstr.polyMul_id_left _ k
    have hsingleG : ∀ k, ClockInstr.transferPoly [gInstr] k = ClockInstr.instrPoly gInstr k :=
      fun k => ClockInstr.polyMul_id_left _ k
    have hpW : ∀ Q, ClockInstr.polyMul (ClockInstr.transferPoly [wInstr]) Q r =
        ClockInstr.polyMul (ClockInstr.instrPoly wInstr) Q r := by
      intro Q; simp only [ClockInstr.polyMul]; exact Mat.msum_congr fun i => by rw [hsingleW i.val]
    have hpG : ∀ r', ClockInstr.transferPoly (loopChainPrefix e₀ U N m (Nat.le_of_succ_le hm) ++ [gInstr]) r' =
        ClockInstr.polyMul (ClockInstr.instrPoly gInstr)
          (ClockInstr.transferPoly (loopChainPrefix e₀ U N m (Nat.le_of_succ_le hm))) r' := by
      intro r'
      rw [ClockInstr.transferPoly_append]
      simp only [ClockInstr.polyMul]
      exact Mat.msum_congr fun i => by rw [hsingleG i.val]
    rw [hpW]
    have hwait := ClockInstr.polyMul_wait_right
      (ClockInstr.transferPoly (loopChainPrefix e₀ U N m (Nat.le_of_succ_le hm) ++ [gInstr]))
      site hsite (stepGuard e₀ (N + 1) (m + 1))
    have hgate : ∀ r',
        ClockInstr.transferPoly (loopChainPrefix e₀ U N m (Nat.le_of_succ_le hm) ++ [gInstr]) r' =
        if r' < m then exitPolyMat e₀ U N r'
        else if r' = m then stepGate e₀ U (N + 1) m ⬝ contPolyMat e₀ U N m
        else Mat.zero := by
      intro r'
      rw [hpG r', ClockInstr.polyMul_gate_right, ih']
      by_cases hr1 : r' < m
      · simp only [hr1, ite_true]
        exact guardGate_mul_offGuard_mat _ _ (exitPolyMat_off_guard e₀ U N r' m hr1)
      · by_cases hr2 : r' = m
        · subst hr2
          simp only [hr1, ite_false, ite_true]
          rw [← contPolyMat_guard e₀ U N r', ← Mat.mul_assoc,
              guardGate_mul_guardProj _ _ (stepGate_respects_stepGuard e₀ U (N + 1) r'),
              guardProj_stepGate_eq _ _ (stepGate_respects_stepGuard e₀ U (N + 1) r'),
              Mat.mul_assoc, contPolyMat_guard]
        · simp only [hr1, hr2, ite_false, Mat.mul_zero]
    cases r with
    | zero =>
      rw [hwait.1, hgate 0]
      cases m with
      | zero =>
        simp only [Nat.lt_irrefl, ite_false, Nat.zero_lt_succ, ite_true]
        rw [← Mat.mul_assoc]; rfl
      | succ m' =>
        simp only [Nat.zero_lt_succ, ite_true,
            guardNotProj_eq_sub, Mat.add_mul, Mat.id_mul, Mat.smul_mul,
            exitPolyMat_off_guard e₀ U N 0 (m' + 2) (by omega)]
        apply Mat.ext; intro y x; simp [Mat.add_apply, Mat.smul_apply]
    | succ r' =>
      rw [hwait.2 r', hgate (r' + 1), hgate r']
      by_cases hlt_m : r' + 1 < m
      · have hlt_m' : r' < m := Nat.lt_trans (Nat.lt_succ_self r') hlt_m
        have hlt_sm : r' + 1 < m + 1 := Nat.lt_trans hlt_m (Nat.lt_succ_self m)
        simp only [hlt_m, hlt_m', hlt_sm, ite_true,
            exitPolyMat_off_guard e₀ U N r' (m + 1) (by omega), Mat.add_zero,
            guardNotProj_eq_sub, Mat.add_mul, Mat.id_mul, Mat.smul_mul,
            exitPolyMat_off_guard e₀ U N (r' + 1) (m + 1) (by omega)]
        apply Mat.ext; intro y x; simp [Mat.add_apply, Mat.smul_apply]
      · by_cases heq_m : r' + 1 = m
        · subst heq_m
          have hlt_m' : r' < r' + 1 := Nat.lt_succ_self r'
          have hlt_sm : r' + 1 < r' + 1 + 1 := Nat.lt_succ_self (r' + 1)
          simp only [hlt_m, ite_false, ite_true, hlt_m', hlt_sm,
              exitPolyMat_off_guard e₀ U N r' (r' + 1 + 1) (by omega), Mat.add_zero]
          rw [← Mat.mul_assoc]; rfl
        · by_cases heq_sm : r' + 1 = m + 1
          · have hrm : r' = m := by omega
            subst hrm
            simp only [hlt_m, heq_m, Nat.lt_irrefl, ite_false, ite_true,
                Mat.mul_zero, Mat.zero_add]
            rw [← Mat.mul_assoc]; rfl
          · have hlt_r' : ¬ r' < m := by omega
            have hne_r' : r' ≠ m := by omega
            have hlt_sm : ¬ r' + 1 < m + 1 := by omega
            simp only [hlt_m, heq_m, hlt_r', hne_r', hlt_sm, heq_sm, ite_false,
                Mat.mul_zero, Mat.zero_add]

/-- Complete unfolded clock program of depth `N` for the single first-order loop `U`. -/
abbrev loopChain (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N : Nat) :
    List (ClockInstr K (N + 1) (data ++ envPow (stepEnv auxEnv) (N + 1))) :=
  loopChainPrefix e₀ U N (N + 1) (Nat.le_refl _)

theorem loopChain_distinctSites (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N : Nat) :
    ClockInstr.DistinctSites (loopChain e₀ U N) := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ N + 1),
      ClockInstr.DistinctSites (loopChainPrefix e₀ U N m hm) ∧
      ∀ k ∈ ClockInstr.waitSites (loopChainPrefix e₀ U N m hm),
        1 ≤ k.val ∧ k.val ≤ m := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨by simp [loopChainPrefix, ClockInstr.DistinctSites], fun k hk => by
        simp [loopChainPrefix] at hk⟩
    | succ m ih =>
      intro hm
      obtain ⟨hnod, hrange⟩ := ih (Nat.le_of_succ_le hm)
      simp only [loopChainPrefix, ClockInstr.DistinctSites, ClockInstr.waitSites_append,
        ClockInstr.waitSites_gate, ClockInstr.waitSites_wait, ClockInstr.waitSites_nil]
      constructor
      · refine List.nodup_append.mpr ⟨hnod, by simp, fun k hk k' hk' => ?_⟩
        simp only [List.mem_singleton] at hk'
        subst hk'
        have hb := (hrange k hk).2
        intro e; rw [e] at hb
        simp at hb
        omega
      · intro k hk
        simp only [List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · have hb := hrange k hk; exact ⟨hb.1, Nat.le_trans hb.2 (Nat.le_succ _)⟩
        · exact ⟨Nat.succ_pos m, Nat.le_refl _⟩
  exact (hprefix (N + 1) (Nat.le_refl _)).1

private def replaceStep {E : Ports} :
    (M : Nat) → Nat → Basis (envPow E M) → Basis E → Basis (envPow E M)
  | 0, _, h, _ => h
  | M + 1, k, h, s =>
    if k = M then Basis.append (Basis.split h).1 s
    else Basis.append (replaceStep M k (Basis.split h).1 s) (Basis.split h).2

private theorem getStep_e₀Pow {E : Ports} (e₀ : Basis E) :
    ∀ (M i : Nat), i < M → getStep e₀ M i (e₀Pow E e₀ M) = e₀
  | 0, _, hi => by omega
  | M + 1, i, hi => by
    simp only [getStep, e₀Pow]
    by_cases him : i = M
    · subst him; simp
    · simp only [him, ite_false, Basis.split_append]
      exact getStep_e₀Pow e₀ M i (by omega)

private theorem getStep_replaceStep {E : Ports} (e₀ : Basis E) :
    ∀ (M k : Nat) (h : Basis (envPow E M)) (s : Basis E),
      k < M → getStep e₀ M k (replaceStep M k h s) = s
  | 0, _, _, _, hk => by omega
  | M + 1, k, h, s, hk => by
    simp only [replaceStep, getStep]
    by_cases hkm : k = M
    · subst hkm; simp
    · simp [hkm]
      exact getStep_replaceStep e₀ M k (Basis.split h).1 s (by omega)

private theorem getStep_replaceStep_ne {E : Ports} (e₀ : Basis E) :
    ∀ (M k i : Nat) (h : Basis (envPow E M)) (s : Basis E),
      i ≠ k → getStep e₀ M i (replaceStep M k h s) = getStep e₀ M i h
  | 0, _, _, _, _, _ => rfl
  | M + 1, k, i, h, s, hik => by
    simp only [replaceStep, getStep]
    by_cases hkm : k = M
    · subst hkm
      have him : i ≠ k := hik
      simp [him]
    · by_cases him : i = M
      · subst him; simp [hkm]
      · simp [hkm, him]
        exact getStep_replaceStep_ne e₀ M k i (Basis.split h).1 s hik

private theorem eqExcept_replaceStep {E : Ports} :
    ∀ (M k : Nat) (h : Basis (envPow E M)) (s : Basis E),
      eqExcept M k h (replaceStep M k h s) = true
  | 0, _, _, _ => rfl
  | M + 1, k, h, s => by
    simp only [replaceStep, eqExcept]
    by_cases hkm : k = M
    · subst hkm; simp
    · simp [hkm]
      exact eqExcept_replaceStep M k (Basis.split h).1 s

private theorem eqExcept_iff_eq_replaceStep {E : Ports} (e₀ : Basis E) :
    ∀ (M k : Nat) (h' h : Basis (envPow E M)) (s : Basis E),
      k < M → getStep e₀ M k h = s →
      (eqExcept M k h' h = true ↔ h = replaceStep M k h' s)
  | 0, _, _, _, _, hk, _ => by omega
  | M + 1, k, h', h, s, hk, hget => by
    simp only [eqExcept, replaceStep]
    simp only [getStep] at hget
    by_cases hkm : k = M
    · simp [hkm] at hget ⊢
      constructor
      · intro hp
        rw [← Basis.append_split h, ← hp, ← hget]
      · intro heq
        rw [heq]; simp
    · simp [hkm] at hget ⊢
      have ih := eqExcept_iff_eq_replaceStep e₀ M k (Basis.split h').1 (Basis.split h).1 s
        (by omega) hget
      constructor
      · rintro ⟨hs, hp⟩
        have hp' : (Basis.split h).1 = replaceStep M k (Basis.split h').1 s := ih.mp hp
        rw [← Basis.append_split h, hp', ← hs]
      · intro heq
        rw [heq]; simp [eqExcept_replaceStep]

private theorem allContPrefix_replaceStep {E : Ports} (isC : Basis E → Bool) (e₀ : Basis E) :
    ∀ (j M m : Nat) (h : Basis (envPow E M)) (s : Basis E),
      j ≤ m → allContPrefix isC e₀ j M (replaceStep M m h s) = allContPrefix isC e₀ j M h
  | 0, _, _, _, _, _ => rfl
  | j + 1, M, m, h, s, hj => by
    simp only [allContPrefix]
    rw [allContPrefix_replaceStep isC e₀ j M m h s (Nat.le_of_succ_le hj),
        getStep_replaceStep_ne e₀ M m j h s (by omega)]

private theorem bsum_envPow_split {K : Type} [Lean.Grind.CommRing K] {E : Ports} (e₀ : Basis E) :
    ∀ (m M : Nat), m < M → ∀ (g : Basis (envPow E M) → Basis E → K),
      bsum (envPow E M) (fun h' => g (replaceStep M m h' e₀) (getStep e₀ M m h')) =
      bsum (envPow E M) (fun h₀ =>
        if getStep e₀ M m h₀ = e₀ then bsum E (fun s' => g h₀ s') else 0)
  | _, 0, hm, _ => by omega
  | m, M + 1, hm, g => by
    simp only [envPow, bsum_append, replaceStep, getStep]
    by_cases hmm : m = M
    · subst hmm
      simp only [ite_true, Basis.split_append]
      apply bsum_congr; intro p
      have hsub : ∀ s₀ : Basis E,
          (if s₀ = e₀ then bsum E (fun s' => g (Basis.append p s₀) s') else 0) =
          if s₀ = e₀ then bsum E (fun s' => g (Basis.append p e₀) s') else 0 := by
        intro s₀; by_cases hs : s₀ = e₀
        · subst hs; rfl
        · simp [hs]
      rw [bsum_congr hsub, bsum_ite_eq]
    · simp only [hmm, ite_false, Basis.split_append]
      rw [bsum_comm (envPow E M) E, bsum_comm (envPow E M) E]
      apply bsum_congr; intro s'
      exact bsum_envPow_split e₀ m M (by omega) (fun p₀ s_m => g (Basis.append p₀ s') s_m)

private theorem star_bsum {K : Type} [Scalar K] (xs : Ports) (f : Basis xs → K) :
    star (bsum xs f) = bsum xs (fun x => star (f x)) := by
  unfold bsum; exact lsum_star (Basis.all xs) f

private theorem stepGate_apply_vec (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (M m : Nat) (hm : m < M)
    (v : Vec K (data ++ envPow (stepEnv auxEnv) M))
    (hv_fresh : ∀ d h, getStep e₀ M m h ≠ e₀ → v (Basis.append d h) () = 0)
    (d' : Basis data) (h' : Basis (envPow (stepEnv auxEnv) M)) :
    (stepGate e₀ U M m ⬝ v) (Basis.append d' h') () =
      bsum data (fun d => U (Basis.append d' (getStep e₀ M m h')) (Basis.append d e₀) *
        v (Basis.append d (replaceStep M m h' e₀)) ()) := by
  simp only [Mat.mul_apply, bsum_append]
  apply bsum_congr; intro d
  have hf : ∀ h : Basis (envPow (stepEnv auxEnv) M),
      stepGate e₀ U M m (Basis.append d' h') (Basis.append d h) * v (Basis.append d h) () =
      if h = replaceStep M m h' e₀ then
        U (Basis.append d' (getStep e₀ M m h')) (Basis.append d e₀) *
          v (Basis.append d (replaceStep M m h' e₀)) ()
      else 0 := by
    intro h
    by_cases he : h = replaceStep M m h' e₀
    · subst he
      simp only [stepGate, Basis.split_append, eqExcept_replaceStep, ite_true,
        getStep_replaceStep e₀ M m h' e₀ hm]
    · by_cases hg : getStep e₀ M m h = e₀
      · have hneq : eqExcept M m h' h = false :=
          Bool.eq_false_iff.mpr fun ht =>
            he ((eqExcept_iff_eq_replaceStep e₀ M m h' h e₀ hm hg).mp ht)
        simp [stepGate, hneq, he]
      · simp [hv_fresh d h hg, he, K_mul_zero]
  rw [bsum_congr hf, bsum_ite_eq]

private theorem diag_stepGate_apply_vec (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (M m : Nat) (hm : m < M)
    (q : Bool → K) (v : Vec K (data ++ envPow (stepEnv auxEnv) M))
    (hv_guard : ∀ d h, allContPrefix isContBit e₀ m M h = false → v (Basis.append d h) () = 0)
    (hv_fresh : ∀ d h, getStep e₀ M m h ≠ e₀ → v (Basis.append d h) () = 0)
    (d' : Basis data) (h' : Basis (envPow (stepEnv auxEnv) M)) :
    ((Mat.diag (fun dh => q (stepGuard e₀ M (m + 1) dh)) ⬝ stepGate e₀ U M m) ⬝ v)
        (Basis.append d' h') () =
      bsum data (fun d =>
        ((Mat.diag (fun ds => q (isContBit (Basis.split ds).2)) ⬝ U)
          (Basis.append d' (getStep e₀ M m h')) (Basis.append d e₀)) *
          v (Basis.append d (replaceStep M m h' e₀)) ()) := by
  rw [Mat.mul_assoc]
  conv => lhs; rw [Mat.mul_apply]
  have hf1 : ∀ x : Basis (data ++ envPow (stepEnv auxEnv) M),
      Mat.diag (fun dh => q (stepGuard e₀ M (m + 1) dh)) (Basis.append d' h') x *
        (stepGate e₀ U M m ⬝ v) x () =
      if x = Basis.append d' h' then
        q (stepGuard e₀ M (m + 1) (Basis.append d' h')) *
          (stepGate e₀ U M m ⬝ v) (Basis.append d' h') ()
      else 0 := by
    intro x; simp only [Mat.diag_apply]
    by_cases hx : x = Basis.append d' h'
    · subst hx; simp
    · simp [hx]
  have hcongr1 :
      (bsum (data ++ envPow (stepEnv auxEnv) M) fun x =>
        Mat.diag (fun dh => q (stepGuard e₀ M (m + 1) dh)) (Basis.append d' h') x *
          (stepGate e₀ U M m ⬝ v) x ()) =
      q (stepGuard e₀ M (m + 1) (Basis.append d' h')) *
        (stepGate e₀ U M m ⬝ v) (Basis.append d' h') () :=
    (bsum_congr fun x => hf1 x).trans (bsum_ite_eq _ _ _)
  rw [hcongr1, stepGate_apply_vec e₀ U M m hm v hv_fresh d' h', bsum_mul_left]
  apply bsum_congr; intro d
  have hdiag : ∀ s' : Basis (stepEnv auxEnv),
      (Mat.diag (fun ds => q (isContBit (Basis.split ds).2)) ⬝ U)
        (Basis.append d' s') (Basis.append d e₀) =
      q (isContBit s') * U (Basis.append d' s') (Basis.append d e₀) := by
    intro s'
    simp only [Mat.mul_apply, Mat.diag_apply]
    have hf : ∀ y : Basis (data ++ stepEnv auxEnv),
        (if y = Basis.append d' s' then q (isContBit (Basis.split y).2) else 0) *
          U y (Basis.append d e₀) =
        if y = Basis.append d' s' then q (isContBit s') * U (Basis.append d' s') (Basis.append d e₀)
        else 0 := by
      intro y; by_cases hy : y = Basis.append d' s'
      · subst hy; simp
      · simp [hy]
    rw [bsum_congr hf, bsum_ite_eq]
  rw [hdiag (getStep e₀ M m h')]
  by_cases hg : allContPrefix isContBit e₀ m M (replaceStep M m h' e₀) = true
  · have hg' : allContPrefix isContBit e₀ m M h' = true := by
      rwa [← allContPrefix_replaceStep isContBit e₀ m M m h' e₀ (Nat.le_refl m)]
    have hsg : stepGuard (data := data) e₀ M (m + 1) (Basis.append d' h') =
        isContBit (getStep e₀ M m h') := by
      simp [stepGuard, allContPrefix, hg']
    rw [hsg]; grind
  · have hgf : allContPrefix isContBit e₀ m M (replaceStep M m h' e₀) = false :=
      Bool.eq_false_iff.mpr hg
    rw [hv_guard d (replaceStep M m h' e₀) hgf]
    simp [K_mul_zero]

private theorem ptraceR_step_bridge (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (M m : Nat) (hm : m < M)
    (q : Bool → K) (v₁ v₂ : Vec K (data ++ envPow (stepEnv auxEnv) M))
    (hv₁_guard : ∀ d h, allContPrefix isContBit e₀ m M h = false → v₁ (Basis.append d h) () = 0)
    (hv₁_fresh : ∀ d h, getStep e₀ M m h ≠ e₀ → v₁ (Basis.append d h) () = 0)
    (hv₂_guard : ∀ d h, allContPrefix isContBit e₀ m M h = false → v₂ (Basis.append d h) () = 0)
    (hv₂_fresh : ∀ d h, getStep e₀ M m h ≠ e₀ → v₂ (Basis.append d h) () = 0) :
    Mat.ptraceR data (envPow (stepEnv auxEnv) M)
        (((Mat.diag (fun dh => q (stepGuard e₀ M (m + 1) dh)) ⬝ stepGate e₀ U M m) ⬝ v₁) ⬝
          ((Mat.diag (fun dh => q (stepGuard e₀ M (m + 1) dh)) ⬝ stepGate e₀ U M m) ⬝ v₂)†) =
      (traceEnvAdjoin e₀ (Mat.diag (fun ds => q (isContBit (Basis.split ds).2)) ⬝ U)).apply
        (Mat.ptraceR data (envPow (stepEnv auxEnv) M) (v₁ ⬝ v₂†)) := by
  let P := Mat.diag (fun ds : Basis (data ++ stepEnv auxEnv) => q (isContBit (Basis.split ds).2)) ⬝ U
  ext d' d
  have hLHS : Mat.ptraceR data (envPow (stepEnv auxEnv) M)
      (((Mat.diag (fun dh => q (stepGuard e₀ M (m + 1) dh)) ⬝ stepGate e₀ U M m) ⬝ v₁) ⬝
        ((Mat.diag (fun dh => q (stepGuard e₀ M (m + 1) dh)) ⬝ stepGate e₀ U M m) ⬝ v₂)†) d' d =
      bsum (stepEnv auxEnv) (fun s' => bsum data (fun d₁ => bsum data (fun d₂ =>
        P (Basis.append d' s') (Basis.append d₁ e₀) *
          (bsum (envPow (stepEnv auxEnv) M) (fun h₀ =>
            v₁ (Basis.append d₁ h₀) () * star (v₂ (Basis.append d₂ h₀) ()))) *
          star (P (Basis.append d s') (Basis.append d₂ e₀))))) := by
    let w₁ := (Mat.diag (fun dh => q (stepGuard e₀ M (m + 1) dh)) ⬝ stepGate e₀ U M m) ⬝ v₁
    let w₂ := (Mat.diag (fun dh => q (stepGuard e₀ M (m + 1) dh)) ⬝ stepGate e₀ U M m) ⬝ v₂
    change Mat.ptraceR data (envPow (stepEnv auxEnv) M) (w₁ ⬝ w₂†) d' d = _
    have hmul : ∀ h' : Basis (envPow (stepEnv auxEnv) M),
        (w₁ ⬝ w₂†) (Basis.append d' h') (Basis.append d h') =
          (bsum data fun d₁ => P (Basis.append d' (getStep e₀ M m h')) (Basis.append d₁ e₀) *
            v₁ (Basis.append d₁ (replaceStep M m h' e₀)) ()) *
          star (bsum data fun d₂ => P (Basis.append d (getStep e₀ M m h')) (Basis.append d₂ e₀) *
            v₂ (Basis.append d₂ (replaceStep M m h' e₀)) ()) := by
      intro h'
      simp only [Mat.mul_apply, bsum_nil, Mat.adj_apply]
      dsimp only [w₁, w₂]
      rw [diag_stepGate_apply_vec e₀ U M m hm q v₁ hv₁_guard hv₁_fresh d' h',
          diag_stepGate_apply_vec e₀ U M m hm q v₂ hv₂_guard hv₂_fresh d h']
    have hcongr : Mat.ptraceR data (envPow (stepEnv auxEnv) M) (w₁ ⬝ w₂†) d' d =
        bsum (envPow (stepEnv auxEnv) M) fun h' =>
          (bsum data fun d₁ => P (Basis.append d' (getStep e₀ M m h')) (Basis.append d₁ e₀) *
            v₁ (Basis.append d₁ (replaceStep M m h' e₀)) ()) *
          star (bsum data fun d₂ => P (Basis.append d (getStep e₀ M m h')) (Basis.append d₂ e₀) *
            v₂ (Basis.append d₂ (replaceStep M m h' e₀)) ()) :=
      bsum_congr fun h' => hmul h'
    rw [hcongr]
    rw [bsum_envPow_split e₀ m M hm (fun h₀ s' =>
      (bsum data fun d₁ => P (Basis.append d' s') (Basis.append d₁ e₀) * v₁ (Basis.append d₁ h₀) ()) *
      star (bsum data fun d₂ => P (Basis.append d s') (Basis.append d₂ e₀) * v₂ (Basis.append d₂ h₀) ()))]
    have hdrop : (bsum (envPow (stepEnv auxEnv) M) fun h₀ =>
        if getStep e₀ M m h₀ = e₀ then
          bsum (stepEnv auxEnv) fun s' =>
            (bsum data fun d₁ => P (Basis.append d' s') (Basis.append d₁ e₀) * v₁ (Basis.append d₁ h₀) ()) *
            star (bsum data fun d₂ => P (Basis.append d s') (Basis.append d₂ e₀) * v₂ (Basis.append d₂ h₀) ())
        else 0) =
        bsum (envPow (stepEnv auxEnv) M) fun h₀ =>
          bsum (stepEnv auxEnv) fun s' =>
            (bsum data fun d₁ => P (Basis.append d' s') (Basis.append d₁ e₀) * v₁ (Basis.append d₁ h₀) ()) *
            star (bsum data fun d₂ => P (Basis.append d s') (Basis.append d₂ e₀) * v₂ (Basis.append d₂ h₀) ()) := by
      apply bsum_congr; intro h₀
      by_cases hg : getStep e₀ M m h₀ = e₀
      · simp [hg]
      · simp only [hg, ite_false]
        have hzero : ∀ s' : Basis (stepEnv auxEnv),
            (bsum data fun d₁ => P (Basis.append d' s') (Basis.append d₁ e₀) * v₁ (Basis.append d₁ h₀) ()) *
            star (bsum data fun d₂ => P (Basis.append d s') (Basis.append d₂ e₀) * v₂ (Basis.append d₂ h₀) ()) = 0 := by
          intro s'
          have h1 : (bsum data fun d₁ => P (Basis.append d' s') (Basis.append d₁ e₀) * v₁ (Basis.append d₁ h₀) ()) = 0 :=
            (bsum_congr (fun d₁ => by rw [hv₁_fresh d₁ h₀ hg, K_mul_zero])).trans (bsum_zero data)
          rw [h1, K_zero_mul]
        exact (bsum_congr hzero).trans (bsum_zero (stepEnv auxEnv)) |>.symm
    rw [hdrop, bsum_comm (envPow (stepEnv auxEnv) M) (stepEnv auxEnv)]
    apply bsum_congr; intro s'
    have hinner : ∀ h₀ : Basis (envPow (stepEnv auxEnv) M),
        (bsum data fun d₁ => P (Basis.append d' s') (Basis.append d₁ e₀) * v₁ (Basis.append d₁ h₀) ()) *
        star (bsum data fun d₂ => P (Basis.append d s') (Basis.append d₂ e₀) * v₂ (Basis.append d₂ h₀) ()) =
        bsum data fun d₁ => bsum data fun d₂ =>
          (P (Basis.append d' s') (Basis.append d₁ e₀) *
            (v₁ (Basis.append d₁ h₀) () * star (v₂ (Basis.append d₂ h₀) ()))) *
          star (P (Basis.append d s') (Basis.append d₂ e₀)) := by
      intro h₀
      rw [star_bsum, bsum_mul_right]
      apply bsum_congr; intro d₁
      rw [bsum_mul_left]
      apply bsum_congr; intro d₂
      rw [star_mul']; grind
    rw [bsum_congr hinner, bsum_comm (envPow (stepEnv auxEnv) M) data]
    apply bsum_congr; intro d₁
    rw [bsum_comm (envPow (stepEnv auxEnv) M) data]
    apply bsum_congr; intro d₂
    rw [← bsum_mul_right, ← bsum_mul_left]
  have hRHS : (traceEnvAdjoin e₀ P).apply (Mat.ptraceR data (envPow (stepEnv auxEnv) M) (v₁ ⬝ v₂†)) d' d =
      bsum (stepEnv auxEnv) (fun s' => bsum data (fun d₁ => bsum data (fun d₂ =>
        P (Basis.append d' s') (Basis.append d₁ e₀) *
          (bsum (envPow (stepEnv auxEnv) M) (fun h₀ =>
            v₁ (Basis.append d₁ h₀) () * star (v₂ (Basis.append d₂ h₀) ()))) *
          star (P (Basis.append d s') (Basis.append d₂ e₀))))) := by
    simp only [traceEnvAdjoin, Mat.ptraceR, adjoinMat, Mat.mul_apply, Mat.adj_apply, bsum_nil,
      bsum_append (xs := data) (ys := stepEnv auxEnv),
      Mat.kron_apply_append (xs := data) (ys := data) (us := stepEnv auxEnv) (vs := stepEnv auxEnv),
      Mat.ket_apply]
    apply bsum_congr; intro s'
    have h2 : ∀ d₂ : Basis data,
        (bsum (stepEnv auxEnv) fun e₂ =>
          (bsum data fun d₁ => bsum (stepEnv auxEnv) fun e₁ =>
            P (Basis.append d' s') (Basis.append d₁ e₁) *
              ((bsum (envPow (stepEnv auxEnv) M) fun h₀ =>
                v₁ (Basis.append d₁ h₀) () * star (v₂ (Basis.append d₂ h₀) ())) *
               ((if e₁ = e₀ then (1 : K) else 0) * star (if e₂ = e₀ then (1 : K) else 0)))) *
          star (P (Basis.append d s') (Basis.append d₂ e₂))) =
        bsum data fun d₁ =>
          P (Basis.append d' s') (Basis.append d₁ e₀) *
            (bsum (envPow (stepEnv auxEnv) M) fun h₀ =>
              v₁ (Basis.append d₁ h₀) () * star (v₂ (Basis.append d₂ h₀) ())) *
            star (P (Basis.append d s') (Basis.append d₂ e₀)) := by
      intro d₂
      have he2 : ∀ e₂ : Basis (stepEnv auxEnv),
          (bsum data fun d₁ => bsum (stepEnv auxEnv) fun e₁ =>
            P (Basis.append d' s') (Basis.append d₁ e₁) *
              ((bsum (envPow (stepEnv auxEnv) M) fun h₀ =>
                v₁ (Basis.append d₁ h₀) () * star (v₂ (Basis.append d₂ h₀) ())) *
               ((if e₁ = e₀ then (1 : K) else 0) * star (if e₂ = e₀ then (1 : K) else 0)))) *
          star (P (Basis.append d s') (Basis.append d₂ e₂)) =
          if e₂ = e₀ then
            bsum data fun d₁ =>
              P (Basis.append d' s') (Basis.append d₁ e₀) *
                (bsum (envPow (stepEnv auxEnv) M) fun h₀ =>
                  v₁ (Basis.append d₁ h₀) () * star (v₂ (Basis.append d₂ h₀) ())) *
                star (P (Basis.append d s') (Basis.append d₂ e₀))
          else 0 := by
        intro e₂
        by_cases hb2 : e₂ = e₀
        · subst hb2
          simp only [ite_true, star_one', K_mul_one]
          rw [bsum_mul_right]
          apply bsum_congr; intro d₁
          congr 1
          have hmul1 : ∀ e₁ : Basis (stepEnv auxEnv),
              P (Basis.append d' s') (Basis.append d₁ e₁) *
                ((bsum (envPow (stepEnv auxEnv) M) fun h₀ =>
                  v₁ (Basis.append d₁ h₀) () * star (v₂ (Basis.append d₂ h₀) ())) *
                 (if e₁ = e₂ then (1 : K) else 0)) =
              if e₁ = e₂ then
                P (Basis.append d' s') (Basis.append d₁ e₂) *
                  (bsum (envPow (stepEnv auxEnv) M) fun h₀ =>
                    v₁ (Basis.append d₁ h₀) () * star (v₂ (Basis.append d₂ h₀) ()))
              else 0 := by
            intro e₁
            by_cases hb1 : e₁ = e₂
            · subst hb1; simp
            · simp [hb1]
          exact (bsum_congr hmul1).trans (bsum_ite_eq _ _ _)
        · simp only [hb2, ite_false, star_zero, K_mul_zero]
          have h0 : ∀ d₁ : Basis data,
              (bsum (stepEnv auxEnv) fun e₁ => (0 : K)) = 0 := fun _ => bsum_zero (stepEnv auxEnv)
          rw [bsum_congr h0, bsum_zero, K_zero_mul]
      rw [bsum_congr he2, bsum_ite_eq]
    rw [bsum_congr h2, bsum_comm data data]
  exact hLHS.trans hRHS.symm

private theorem contPolyMat_props (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N m : Nat) (hm : m ≤ N + 1) :
    (∀ (y : Basis data) (d : Basis data) (h : Basis (envPow (stepEnv auxEnv) (N + 1))),
      allContPrefix isContBit e₀ m (N + 1) h = false →
      (contPolyMat e₀ U N m ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))
        (Basis.append d h) () = 0) ∧
    (∀ (y : Basis data) (d : Basis data) (h : Basis (envPow (stepEnv auxEnv) (N + 1))) (i : Nat),
      m ≤ i → i < N + 1 → getStep e₀ (N + 1) i h ≠ e₀ →
      (contPolyMat e₀ U N m ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))
        (Basis.append d h) () = 0) ∧
    (∀ (y x : Basis data),
      Mat.ptraceR data (envPow (stepEnv auxEnv) (N + 1))
          ((contPolyMat e₀ U N m ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1)))) ⬝
            (contPolyMat e₀ U N m ⬝ (Mat.ket x ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))†) =
        ((loopContOp U e₀).pow m).apply (Mat.ket y ⬝ (Mat.ket x)†)) := by
  induction m with
  | zero =>
    have hvec : ∀ (y d : Basis data) (h : Basis (envPow (stepEnv auxEnv) (N + 1))),
        (contPolyMat e₀ U N 0 ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))
          (Basis.append d h) () =
        (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))) (Basis.append d h) () := by
      intro y d h; simp [contPolyMat]
    refine ⟨?_, ?_, ?_⟩
    · intro y d h hf; simp [allContPrefix] at hf
    · intro y d h i _ hi hne
      rw [hvec]
      have hne_pow : h ≠ e₀Pow (stepEnv auxEnv) e₀ (N + 1) := by
        intro e; subst e; exact hne (getStep_e₀Pow e₀ (N + 1) i hi)
      have hket : (Mat.ket (K := K) (e₀Pow (stepEnv auxEnv) e₀ (N + 1))) h () = 0 := by
        rw [Mat.ket_apply]
        split <;> rename_i heq
        · exact absurd heq hne_pow
        · rfl
      rw [Mat.kron_apply, Basis.split_append, Basis.split_nil_left, hket, K_mul_zero]
    · intro y x
      simp only [contPolyMat, Mat.id_mul, SuperOp.pow_zero, SuperOp.id_apply]
      exact ptraceR_ketBra_outer (Mat.ket y) (Mat.ket x) (e₀Pow (stepEnv auxEnv) e₀ (N + 1))
  | succ m ih =>
    obtain ⟨ih_g, ih_f, ih_p⟩ := ih (Nat.le_of_succ_le hm)
    refine ⟨?_, ?_, ?_⟩
    · intro y d h hf
      let v₀ : Vec K (data ++ envPow (stepEnv auxEnv) (N + 1)) :=
        Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))
      have h0 := congrArg (fun M : Vec K _ => M (Basis.append d h) ())
        (congrArg (· ⬝ v₀) (contPolyMat_guard e₀ U N (m + 1)))
      rw [Mat.mul_assoc] at h0
      rw [← h0]
      conv => lhs; rw [Mat.mul_apply]
      have hz : ∀ x : Basis (data ++ envPow (stepEnv auxEnv) (N + 1)),
          guardProj (stepGuard e₀ (N + 1) (m + 1)) (Basis.append d h) x *
            (contPolyMat e₀ U N (m + 1) ⬝ v₀) x () = 0 := by
        intro x; simp only [guardProj, Mat.diag_apply]
        by_cases hx : x = Basis.append d h
        · subst hx; simp [stepGuard, hf]
        · simp [hx]
      exact (bsum_congr hz).trans (bsum_zero _)
    · intro y d h i hmi hi hne
      let v₀ : Vec K (data ++ envPow (stepEnv auxEnv) (N + 1)) :=
        Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))
      change (contPolyMat e₀ U N (m + 1) ⬝ v₀) (Basis.append d h) () = 0
      simp only [contPolyMat]
      rw [Mat.mul_assoc, Mat.mul_assoc]
      conv => lhs; rw [Mat.mul_apply]
      have hstep : ∀ x : Basis (data ++ envPow (stepEnv auxEnv) (N + 1)),
          guardProj (stepGuard e₀ (N + 1) (m + 1)) (Basis.append d h) x *
            (stepGate e₀ U (N + 1) m ⬝ (contPolyMat e₀ U N m ⬝ v₀)) x () = 0 := by
        intro x; simp only [guardProj, Mat.diag_apply]
        by_cases hx : x = Basis.append d h
        · subst hx
          simp only [ite_true]
          conv => lhs; rhs; rw [Mat.mul_apply]
          have hzero : ∀ dh : Basis (data ++ envPow (stepEnv auxEnv) (N + 1)),
              stepGate e₀ U (N + 1) m (Basis.append d h) dh *
                (contPolyMat e₀ U N m ⬝ v₀) dh () = 0 := by
            intro dh
            rw [← Basis.append_split dh]
            simp only [stepGate, Basis.split_append]
            by_cases heq : eqExcept (N + 1) m h (Basis.split dh).2 = true
            · have him : i ≠ m := by omega
              have hne' : getStep e₀ (N + 1) i (Basis.split dh).2 ≠ e₀ := by
                rw [← eqExcept_getStep e₀ (N + 1) m i _ _ heq him]; exact hne
              rw [ih_f y (Basis.split dh).1 (Basis.split dh).2 i (by omega) hi hne', K_mul_zero]
            · simp [heq]
          rw [(bsum_congr hzero).trans (bsum_zero _), K_mul_zero]
        · simp [hx]
      exact (bsum_congr hstep).trans (bsum_zero _)
    · intro y x
      have hLHS :
          ((contPolyMat e₀ U N (m + 1) ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1)))) ⬝
            (contPolyMat e₀ U N (m + 1) ⬝ (Mat.ket x ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))†) =
          (((Mat.diag fun dh => if stepGuard e₀ (N + 1) (m + 1) dh = true then (1 : K) else 0) ⬝
              stepGate e₀ U (N + 1) m) ⬝
              (contPolyMat e₀ U N m ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))) ⬝
            (((Mat.diag fun dh => if stepGuard e₀ (N + 1) (m + 1) dh = true then (1 : K) else 0) ⬝
              stepGate e₀ U (N + 1) m) ⬝
              (contPolyMat e₀ U N m ⬝ (Mat.ket x ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1)))))† := by
        simp only [contPolyMat, guardProj, Mat.mul_assoc]
      rw [hLHS]
      have hbr := ptraceR_step_bridge e₀ U (N + 1) m hm
        (fun b => if b then (1 : K) else 0)
        (contPolyMat e₀ U N m ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))
        (contPolyMat e₀ U N m ⬝ (Mat.ket x ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))
        (ih_g y) (fun d h => ih_f y d h m (Nat.le_refl m) hm)
        (ih_g x) (fun d h => ih_f x d h m (Nat.le_refl m) hm)
      change Mat.ptraceR data (envPow (stepEnv auxEnv) (N + 1))
          (((Mat.diag fun dh => (fun b => if b then (1 : K) else 0) (stepGuard e₀ (N + 1) (m + 1) dh)) ⬝
              stepGate e₀ U (N + 1) m) ⬝
              (contPolyMat e₀ U N m ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1)))) ⬝
            ((Mat.diag fun dh => (fun b => if b then (1 : K) else 0) (stepGuard e₀ (N + 1) (m + 1) dh)) ⬝
              stepGate e₀ U (N + 1) m ⬝
              (contPolyMat e₀ U N m ⬝ (Mat.ket x ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1)))))†) = _
      rw [hbr]
      have hP : (Mat.diag fun ds : Basis (data ++ stepEnv auxEnv) =>
          (fun b => if b then (1 : K) else 0) (isContBit (Basis.split ds).2)) =
          stepContProj := rfl
      rw [hP]
      change (loopContOp U e₀).apply (Mat.ptraceR data _ _) = _
      rw [ih_p y x, SuperOp.pow_succ, SuperOp.comp_apply]

private theorem traceEnvAdjoin_contPolyMat (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N m : Nat)
    (hm : m ≤ N + 1) :
    traceEnvAdjoin (e₀Pow (stepEnv auxEnv) e₀ (N + 1)) (contPolyMat e₀ U N m) =
      (loopContOp U e₀).pow m := by
  refine superOp_eq_of_ket_bra fun y x => ?_
  have h1 : (traceEnvAdjoin (e₀Pow (stepEnv auxEnv) e₀ (N + 1)) (contPolyMat e₀ U N m)).apply
      (Mat.ket y ⬝ (Mat.ket x)†) =
      Mat.ptraceR data (envPow (stepEnv auxEnv) (N + 1))
        ((contPolyMat e₀ U N m ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1)))) ⬝
          (contPolyMat e₀ U N m ⬝ (Mat.ket x ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))†) := by
    simp only [traceEnvAdjoin, adjoinMat, kron_ketBra_outer_vw, Mat.adj_mul, Mat.mul_assoc]
  rw [h1]
  exact (contPolyMat_props e₀ U N m hm).2.2 y x

private theorem traceEnvAdjoin_exitPolyMat (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N r : Nat)
    (hr : r ≤ N) :
    traceEnvAdjoin (e₀Pow (stepEnv auxEnv) e₀ (N + 1)) (exitPolyMat e₀ U N r) =
      loopExitOp U e₀ ∘ₛ (loopContOp U e₀).pow r := by
  refine superOp_eq_of_ket_bra fun y x => ?_
  have h1 : (traceEnvAdjoin (e₀Pow (stepEnv auxEnv) e₀ (N + 1)) (exitPolyMat e₀ U N r)).apply
      (Mat.ket y ⬝ (Mat.ket x)†) =
      Mat.ptraceR data (envPow (stepEnv auxEnv) (N + 1))
        (((guardNotProj (stepGuard e₀ (N + 1) (r + 1)) ⬝ stepGate e₀ U (N + 1) r) ⬝
            (contPolyMat e₀ U N r ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))) ⬝
          ((guardNotProj (stepGuard e₀ (N + 1) (r + 1)) ⬝ stepGate e₀ U (N + 1) r) ⬝
            (contPolyMat e₀ U N r ⬝ (Mat.ket x ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1)))))†) := by
    simp only [traceEnvAdjoin, adjoinMat, exitPolyMat, kron_ketBra_outer_vw, Mat.adj_mul, Mat.mul_assoc]
  rw [h1]
  have hdiag_q : guardNotProj (stepGuard e₀ (N + 1) (r + 1)) =
      Mat.diag (fun dh => (fun b => if b then (0 : K) else 1) (stepGuard (data := data) e₀ (N + 1) (r + 1) dh)) := rfl
  have hdiag_P : stepExitProj (K := K) (data := data) (auxEnv := auxEnv) =
      Mat.diag (fun ds => (fun b => if b then (0 : K) else 1) (isContBit (Basis.split ds).2)) := rfl
  rw [hdiag_q]
  have ⟨ih_g, ih_f, ih_p⟩ := contPolyMat_props e₀ U N r (Nat.le_succ_of_le hr)
  have hrlt : r < N + 1 := Nat.lt_succ_of_le hr
  have hbr := ptraceR_step_bridge e₀ U (N + 1) r hrlt
    (fun b => if b then (0 : K) else 1)
    (contPolyMat e₀ U N r ⬝ (Mat.ket y ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))
    (contPolyMat e₀ U N r ⬝ (Mat.ket x ⊗ₖ Mat.ket (e₀Pow (stepEnv auxEnv) e₀ (N + 1))))
    (ih_g y) (fun d h => ih_f y d h r (Nat.le_refl r) hrlt)
    (ih_g x) (fun d h => ih_f x d h r (Nat.le_refl r) hrlt)
  rw [hbr, ← hdiag_P]
  change (loopExitOp U e₀).apply (Mat.ptraceR data _ _) = _
  rw [ih_p y x, SuperOp.comp_apply]

/-- **Round-by-Round Graded Loop Correspondence**:
For every round `r ≤ N`, the operational clock channel of `loopChain e₀ U N` equals
the `(r + 1)`-th graded coefficient `whileLoop (gConst B₀) (gConst D₀) (r + 1) = B₀ ∘ₛ D₀^r`. -/
theorem loopChain_roundChannel_eq_whileLoop (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N r : Nat) (hr : r ≤ N) :
    roundChannel (loopChain e₀ U N) (e₀Pow (stepEnv auxEnv) e₀ (N + 1)) r =
      Graded.whileLoop (Graded.gConst (loopExitOp U e₀)) (Graded.gConst (loopContOp U e₀)) (r + 1) := by
  rw [marked_dilation_channel _ (loopChain_distinctSites e₀ U N),
      transferPoly_loopChainPrefix]
  simp only [Nat.lt_succ_of_le hr, ite_true]
  rw [traceEnvAdjoin_exitPolyMat e₀ U N r hr, Graded.whileLoop_const]

/-- **`returnLe_eq_gradedSum` ($\operatorname{Return}_{\le n}(M) = \sum_{k=0}^{n+1} W_k$)**:
The cumulative operational returned channel of `loopChain e₀ U N` over rounds `0 .. n` (`n ≤ N`)
equals the graded CP semantics partial return sum `Graded.returnLe (gConst B₀) (gConst D₀) (n + 1)`. -/
theorem returnLe_eq_gradedSum (e₀ : Basis (stepEnv auxEnv))
    (U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)) (N n : Nat) (hn : n ≤ N) :
    cumulativeChannel (loopChain e₀ U N) (e₀Pow (stepEnv auxEnv) e₀ (N + 1)) (n + 1) =
      Graded.returnLe (Graded.gConst (loopExitOp U e₀)) (Graded.gConst (loopContOp U e₀)) (n + 1) := by
  rw [Graded.returnLe_const, cumulativeChannel_eq_sum]
  refine SuperOp.sum_congr fun i => ?_
  have hi : i.val ≤ N := Nat.le_trans (Nat.le_of_lt_succ i.isLt) hn
  have h := loopChain_roundChannel_eq_whileLoop e₀ U N i.val hi
  rwa [Graded.whileLoop_const] at h

/-- **Operational Trace Telescoping (`docs/operational-semantics.tex` §5.4)**:
For any unitary step `U`, the trace of the cumulative operational return through round `n`
plus the remaining pending mass `Tr(D₀^{n+1}(ρ))` equals `Tr(ρ)`. -/
theorem operational_trace_telescoping (e₀ : Basis (stepEnv auxEnv))
    {U : Mat K (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)} (hU : U.Unitary)
    (N n : Nat) (hn : n ≤ N) (ρ : Mat K data data) :
    Mat.trace ((cumulativeChannel (loopChain e₀ U N) (e₀Pow (stepEnv auxEnv) e₀ (N + 1)) (n + 1)).apply ρ) +
      Mat.trace (((loopContOp U e₀).pow (n + 1)).apply ρ) = Mat.trace ρ := by
  rw [returnLe_eq_gradedSum e₀ U N n hn, Graded.returnLe_const, SuperOp.trace_sum]
  exact telescoping_eq (loopExitOp U e₀) (loopContOp U e₀)
    (loopStep_trace_preserving hU e₀) (n + 1) ρ

end FirstOrderAdequacy

/-! ## 5. Löwner PSD Cone, Monotonicity & Least Pre-Fixpoint (`returnInf_leastFixpoint`) over `QOmega` -/

section LoewnerFixpoint
variable {xs ys : Ports}

private def matSub (A B : Mat QOmega xs ys) : Mat QOmega xs ys :=
  fun y x => A y x - B y x

local infixl:65 " -ₘ " => matSub

@[simp] private theorem matSub_apply (A B : Mat QOmega xs ys) (y : Basis ys) (x : Basis xs) :
    (A -ₘ B) y x = A y x - B y x := rfl

/-- A matrix `ρ : Mat QOmega xs xs` is positive semidefinite (`Mat.PSD`) iff `⟨w, ρ w⟩ ≥ 0`
in `QOmega.Nonneg` for every vector `w`. -/
def Mat.PSD (ρ : Mat QOmega xs xs) : Prop :=
  ∀ w : Vec QOmega xs, ((w† ⬝ ρ ⬝ w) () ()).Nonneg

/-- Löwner order `A ≤_L B` iff `B -ₘ A` is positive semidefinite. -/
def Mat.LoewnerLe (A B : Mat QOmega xs xs) : Prop :=
  Mat.PSD (B -ₘ A)

infixl:50 " ≤_L " => Mat.LoewnerLe

theorem loewnerLe_refl (A : Mat QOmega xs xs) : A ≤_L A := by
  intro w
  have hz : A -ₘ A = Mat.zero := by
    apply Mat.ext; intro y x; simp only [matSub_apply, Mat.zero_apply]; qo
  rw [hz, Mat.mul_zero, Mat.zero_mul]
  exact QOmega.nonneg_zero

theorem loewnerLe_trans {A B C : Mat QOmega xs xs} (h₁ : A ≤_L B) (h₂ : B ≤_L C) :
    A ≤_L C := by
  intro w
  have hdecomp : C -ₘ A = (C -ₘ B) + (B -ₘ A) := by
    apply Mat.ext; intro y x; simp only [matSub_apply, Mat.add_apply]; qo
  rw [hdecomp, Mat.mul_add, Mat.add_mul, Mat.add_apply]
  exact QOmega.nonneg_add (h₂ w) (h₁ w)

theorem psd_add {A B : Mat QOmega xs xs} (hA : Mat.PSD A) (hB : Mat.PSD B) :
    Mat.PSD (A + B) := by
  intro w
  rw [Mat.mul_add, Mat.add_mul, Mat.add_apply]
  exact QOmega.nonneg_add (hA w) (hB w)

theorem loewnerLe_add_left (C : Mat QOmega xs xs) {A B : Mat QOmega xs xs} (h : A ≤_L B) :
    (C + A) ≤_L (C + B) := by
  intro w
  have hd : (C + B) -ₘ (C + A) = B -ₘ A := by
    apply Mat.ext; intro y x; simp only [matSub_apply, Mat.add_apply]; qo
  rw [hd]
  exact h w

theorem psd_iff_zero_le (ρ : Mat QOmega xs xs) : Mat.PSD ρ ↔ Mat.zero ≤_L ρ := by
  have hz : ρ -ₘ Mat.zero = ρ := by
    apply Mat.ext; intro y x; simp only [matSub_apply, Mat.zero_apply]; qo
  simp [Mat.LoewnerLe, hz]

private theorem ket_quadForm_eq (ρ : Mat QOmega xs xs) (x : Basis xs) :
    ((Mat.ket x)† ⬝ ρ ⬝ Mat.ket x) () () = ρ x x := by
  simp only [Mat.mul_apply, Mat.adj_apply, Mat.ket_apply]
  have hf : ∀ b : Basis xs,
      (bsum xs fun a => star (if a = x then (1 : QOmega) else 0) * ρ a b) *
        (if b = x then (1 : QOmega) else 0) =
      if b = x then ρ x b else 0 := by
    intro b
    have hinner : ∀ a : Basis xs,
        star (if a = x then (1 : QOmega) else 0) * ρ a b =
        if a = x then ρ x b else 0 := by
      intro a; by_cases ha : a = x <;> simp [ha, star_one', star_zero]
    rw [bsum_congr hinner, bsum_ite_eq]
    by_cases hb : b = x <;> simp [hb]
  rw [bsum_congr hf, bsum_ite_eq]

private theorem lsum_nonneg {α : Type} (l : List α) (f : α → QOmega)
    (hf : ∀ a ∈ l, (f a).Nonneg) : (lsum l f).Nonneg := by
  induction l with
  | nil => exact QOmega.nonneg_zero
  | cons a l ih =>
    simp only [lsum_cons]
    exact QOmega.nonneg_add (hf a List.mem_cons_self)
      (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

/-- Every PSD matrix over `QOmega` has nonnegative trace (`(Mat.trace ρ).Nonneg`). -/
theorem trace_nonneg_of_psd {ρ : Mat QOmega xs xs} (hρ : Mat.PSD ρ) :
    (Mat.trace ρ).Nonneg := by
  refine lsum_nonneg (Basis.all xs) (fun x => ρ x x) fun x _ => ?_
  rw [← ket_quadForm_eq ρ x]
  exact hρ (Mat.ket x)

/-- Löwner monotonicity implies trace monotonicity (`TraceOrder.le (Tr A) (Tr B)`). -/
theorem loewnerLe_imp_trace_le {A B : Mat QOmega xs xs} (h : A ≤_L B) :
    TraceOrder.le (Mat.trace A) (Mat.trace B) := by
  change (Mat.trace B - Mat.trace A).Nonneg
  have htr : Mat.trace B - Mat.trace A = Mat.trace (B -ₘ A) := by
    simp only [Mat.trace, matSub_apply]
    calc bsum xs (fun x => B x x) - bsum xs (fun x => A x x)
        = bsum xs (fun x => B x x) + -bsum xs (fun x => A x x) := by qo
      _ = bsum xs (fun x => B x x) + bsum xs (fun x => -A x x) := by
          unfold bsum; rw [lsum_neg]
      _ = bsum xs (fun x => B x x - A x x) := by
          rw [← bsum_add]
          apply bsum_congr; intro x; qo
  rw [htr]
  exact trace_nonneg_of_psd h

theorem psd_adjoin (M : Mat QOmega xs ys) {ρ : Mat QOmega xs xs} (hρ : Mat.PSD ρ) :
    Mat.PSD (adjoinMat M ρ) := by
  intro w
  have heq : (w† ⬝ adjoinMat M ρ ⬝ w) () () = ((M† ⬝ w)† ⬝ ρ ⬝ (M† ⬝ w)) () () := by
    unfold adjoinMat
    rw [Mat.adj_mul, Mat.adj_adj]
    simp only [Mat.mul_assoc]
  rw [heq]
  exact hρ (M† ⬝ w)

theorem psd_ptraceR {env : Ports} {ρ : Mat QOmega (xs ++ env) (xs ++ env)} (hρ : Mat.PSD ρ) :
    Mat.PSD (Mat.ptraceR xs env ρ) := by
  intro w
  have heq : (w† ⬝ Mat.ptraceR xs env ρ ⬝ w) () () =
      lsum (Basis.all env) (fun e => ((w ⊗ₖ Mat.ket e)† ⬝ ρ ⬝ (w ⊗ₖ Mat.ket e)) () ()) := by
    have hkv : ∀ (u : Vec QOmega xs) (e : Basis env) (x : Basis xs) (y : Basis env),
        (u ⊗ₖ Mat.ket e) (Basis.append x y) () = u x () * (if y = e then 1 else 0) := by
      intro u e x y
      have h0 : () = Basis.append (xs := []) (ys := []) () () := rfl
      conv => lhs; rw [h0]; simp only [Mat.kron_apply_append, Mat.ket_apply]
    have hL : (w† ⬝ Mat.ptraceR xs env ρ ⬝ w) () () =
        bsum xs (fun x' => bsum xs (fun x => bsum env (fun e =>
          star (w x' ()) * ρ (Basis.append x' e) (Basis.append x e) * w x ()))) := by
      simp only [Mat.mul_apply, Mat.adj_apply, Mat.ptraceR]
      rw [bsum_comm (xs := xs) (ys := xs)]
      apply bsum_congr; intro x'
      rw [bsum_mul_right]
      apply bsum_congr; intro x
      rw [bsum_mul_left, bsum_mul_right]
    have hL2 : (w† ⬝ Mat.ptraceR xs env ρ ⬝ w) () () =
        bsum env (fun e => bsum xs (fun x => bsum xs (fun x' =>
          star (w x' ()) * ρ (Basis.append x' e) (Basis.append x e) * w x ()))) := by
      rw [hL]
      have h1 : (bsum xs fun x' => bsum xs fun x => bsum env fun e =>
          star (w x' ()) * ρ (Basis.append x' e) (Basis.append x e) * w x ()) =
          bsum xs fun x' => bsum env fun e => bsum xs fun x =>
          star (w x' ()) * ρ (Basis.append x' e) (Basis.append x e) * w x () := by
        apply bsum_congr; intro x'; exact bsum_comm xs env _
      rw [h1, bsum_comm xs env]
      apply bsum_congr; intro e
      exact bsum_comm xs xs _
    rw [hL2]
    unfold bsum
    apply lsum_congr; intro e _
    simp only [Mat.mul_apply, Mat.adj_apply, bsum_append, hkv]
    apply bsum_congr; intro x
    have hinner : (bsum xs fun x' => bsum env fun e' =>
        star (w x' () * if e' = e then 1 else 0) * ρ (x'.append e') (x.append e)) *
        (w x () * if e = e then 1 else 0) =
        bsum xs (fun x' => star (w x' ()) * ρ (x'.append e) (x.append e) * w x ()) := by
      have hsub : ∀ x' : Basis xs,
          (bsum env fun e' =>
            star (w x' () * if e' = e then (1 : QOmega) else 0) *
              ρ (Basis.append x' e') (Basis.append x e)) =
          star (w x' ()) * ρ (Basis.append x' e) (Basis.append x e) := by
        intro x'
        have hf : ∀ e' : Basis env,
            star (w x' () * if e' = e then (1 : QOmega) else 0) *
              ρ (Basis.append x' e') (Basis.append x e) =
            if e' = e then star (w x' ()) * ρ (Basis.append x' e) (Basis.append x e) else 0 := by
          intro e'
          by_cases he' : e' = e <;> simp [he', star_zero]
        rw [bsum_congr hf, bsum_ite_eq]
      rw [bsum_congr hsub, bsum_mul_right]
      apply bsum_congr; intro x'; simp
    have hsum : ∀ x_1 : Basis env,
        (bsum xs fun x' => bsum env fun e' =>
          star (w x' () * if e' = e then 1 else 0) * ρ (x'.append e') (x.append x_1)) *
          (w x () * if x_1 = e then 1 else 0) =
        if x_1 = e then
          bsum xs (fun x' => star (w x' ()) * ρ (x'.append e) (x.append e) * w x ())
        else 0 := by
      intro x_1
      by_cases hx1 : x_1 = e
      · subst x_1; simp only [ite_true]; simpa only [ite_true] using hinner
      · simp [hx1]
    exact ((bsum_congr hsum).trans (bsum_ite_eq env e _)).symm
  rw [heq]
  exact lsum_nonneg _ _ fun e _ => hρ (w ⊗ₖ Mat.ket e)

theorem psd_kron_ketBra {env : Ports} (e₀ : Basis env) {ρ : Mat QOmega xs xs} (hρ : Mat.PSD ρ) :
    Mat.PSD (ρ ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) := by
  intro w
  let v : Vec QOmega xs := fun x u => w (Basis.append x e₀) u
  have heq : (w† ⬝ (ρ ⊗ₖ (Mat.ket e₀ ⬝ (Mat.ket e₀)†)) ⬝ w) () () = (v† ⬝ ρ ⬝ v) () () := by
    simp only [Mat.mul_apply, Mat.adj_apply, bsum_append, Mat.kron_apply_append, bsum_nil,
      Mat.ket_apply]
    have houter : ∀ x : Basis xs, ∀ e : Basis env,
        (bsum xs fun x' => bsum env fun e' =>
          star (w (x'.append e') ()) *
            (ρ x' x * ((if e' = e₀ then 1 else 0) * star (if e = e₀ then 1 else 0)))) *
          w (x.append e) () =
        if e = e₀ then (bsum xs fun x' => star (v x' ()) * ρ x' x) * v x () else 0 := by
      intro x e
      by_cases he : e = e₀
      · subst he
        simp only [ite_true, star_one', K_mul_one]
        congr 1
        apply bsum_congr; intro x'
        have hf : ∀ e' : Basis env,
            star (w (Basis.append x' e') ()) * (ρ x' x * if e' = e then (1 : QOmega) else 0) =
            if e' = e then star (v x' ()) * ρ x' x else 0 := by
          intro e'
          by_cases he' : e' = e
          · subst he'; simp [v]
          · simp [he']
        rw [bsum_congr hf, bsum_ite_eq]
      · simp only [he, ite_false, star_zero, K_mul_zero]
        have hzero : ∀ x' : Basis xs, (bsum env fun _ => (0 : QOmega)) = 0 :=
          fun _ => bsum_zero env
        rw [bsum_congr hzero, bsum_zero, K_zero_mul]
    rw [bsum_congr (fun x => bsum_congr (houter x))]
    apply bsum_congr; intro x
    exact bsum_ite_eq env e₀ _
  rw [heq]
  exact hρ v

theorem traceEnvAdjoin_preserves_psd {env : Ports} (e₀ : Basis env)
    (V : Mat QOmega (xs ++ env) (xs ++ env)) {ρ : Mat QOmega xs xs} (hρ : Mat.PSD ρ) :
    Mat.PSD ((traceEnvAdjoin e₀ V).apply ρ) :=
  psd_ptraceR (psd_adjoin V (psd_kron_ketBra e₀ hρ))

theorem traceEnvAdjoin_monotone {env : Ports} (e₀ : Basis env)
    (V : Mat QOmega (xs ++ env) (xs ++ env)) {A B : Mat QOmega xs xs} (h : A ≤_L B) :
    (traceEnvAdjoin e₀ V).apply A ≤_L (traceEnvAdjoin e₀ V).apply B := by
  have hd : (traceEnvAdjoin e₀ V).apply B -ₘ (traceEnvAdjoin e₀ V).apply A =
      (traceEnvAdjoin e₀ V).apply (B -ₘ A) := by
    apply Mat.ext; intro y x
    have hsum : (traceEnvAdjoin e₀ V).apply B =
        (traceEnvAdjoin e₀ V).apply (B -ₘ A) + (traceEnvAdjoin e₀ V).apply A := by
      have hB : B = (B -ₘ A) + A := by
        apply Mat.ext; intro i j; simp only [matSub_apply, Mat.add_apply]; qo
      conv => lhs; rw [hB, (traceEnvAdjoin e₀ V).map_add]
    rw [hsum]
    simp only [matSub_apply, Mat.add_apply]; qo
  rw [Mat.LoewnerLe, hd]
  exact traceEnvAdjoin_preserves_psd e₀ V h

private theorem loopContOp_preserves_psd {data auxEnv : Ports}
    (e₀ : Basis (stepEnv auxEnv))
    (U : Mat QOmega (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv))
    {ρ : Mat QOmega data data} (hρ : Mat.PSD ρ) :
    Mat.PSD ((loopContOp U e₀).apply ρ) :=
  traceEnvAdjoin_preserves_psd e₀ (stepContProj ⬝ U) hρ

private theorem loopExitOp_preserves_psd {data auxEnv : Ports}
    (e₀ : Basis (stepEnv auxEnv))
    (U : Mat QOmega (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv))
    {ρ : Mat QOmega data data} (hρ : Mat.PSD ρ) :
    Mat.PSD ((loopExitOp U e₀).apply ρ) :=
  traceEnvAdjoin_preserves_psd e₀ (stepExitProj ⬝ U) hρ

private theorem loopContOp_pow_preserves_psd {data auxEnv : Ports}
    (e₀ : Basis (stepEnv auxEnv))
    (U : Mat QOmega (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv))
    (m : Nat) {ρ : Mat QOmega data data} (hρ : Mat.PSD ρ) :
    Mat.PSD (((loopContOp U e₀).pow m).apply ρ) := by
  induction m with
  | zero => exact hρ
  | succ m ihm => exact loopContOp_preserves_psd e₀ U ihm

/-- Partial return sum monotonicity (`S_n ρ ≤_L S_{n+1} ρ` and `Tr(S_n ρ) ≤ Tr(S_{n+1} ρ)`
and `Tr(S_n ρ) ≤ Tr(ρ)`) for `loopExitOp` / `loopContOp` over `QOmega`. -/
theorem returnLe_monotone_loewner {data auxEnv : Ports}
    (e₀ : Basis (stepEnv auxEnv))
    (U : Mat QOmega (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv))
    (n : Nat) {ρ : Mat QOmega data data} (hρ : Mat.PSD ρ) :
    (Graded.returnLe (Graded.gConst (loopExitOp U e₀)) (Graded.gConst (loopContOp U e₀)) n).apply ρ ≤_L
      (Graded.returnLe (Graded.gConst (loopExitOp U e₀)) (Graded.gConst (loopContOp U e₀)) (n + 1)).apply ρ := by
  have hB_D : Mat.PSD (((loopExitOp U e₀) ∘ₛ (loopContOp U e₀).pow n).apply ρ) :=
    loopExitOp_preserves_psd e₀ U (loopContOp_pow_preserves_psd e₀ U n hρ)
  rw [Mat.LoewnerLe]
  cases n with
  | zero =>
    rw [Graded.returnLe_zero, Graded.returnLe_const, SuperOp.sum_succ', SuperOp.sum_zero_dim,
        SuperOp.zero_add, SuperOp.zero_apply]
    have hz : ((loopExitOp U e₀ ∘ₛ (loopContOp U e₀).pow (Fin.last 0).val).apply ρ) -ₘ Mat.zero =
        (loopExitOp U e₀).apply ρ := by
      simp only [Fin.val_last, SuperOp.pow_zero, SuperOp.comp_id]
      apply Mat.ext; intro y x; simp only [matSub_apply, Mat.zero_apply]; qo
    rw [hz]
    exact loopExitOp_preserves_psd e₀ U hρ
  | succ m =>
    have hdiff :
        (Graded.returnLe (Graded.gConst (loopExitOp U e₀)) (Graded.gConst (loopContOp U e₀)) (m + 2)).apply ρ -ₘ
          (Graded.returnLe (Graded.gConst (loopExitOp U e₀)) (Graded.gConst (loopContOp U e₀)) (m + 1)).apply ρ =
          ((loopExitOp U e₀) ∘ₛ (loopContOp U e₀).pow (m + 1)).apply ρ := by
      rw [Graded.returnLe_const, Graded.returnLe_const, SuperOp.sum_succ', SuperOp.add_apply]
      apply Mat.ext; intro y x; simp only [matSub_apply, Mat.add_apply]; qo
    rw [hdiff]
    exact hB_D

theorem returnLe_trace_le {data auxEnv : Ports}
    (e₀ : Basis (stepEnv auxEnv))
    {U : Mat QOmega (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv)} (hU : U.Unitary)
    (n : Nat) {ρ : Mat QOmega data data} (hρ : Mat.PSD ρ) :
    TraceOrder.le
      (Mat.trace ((Graded.returnLe (Graded.gConst (loopExitOp U e₀))
        (Graded.gConst (loopContOp U e₀)) n).apply ρ))
      (Mat.trace ρ) := by
  change (Mat.trace ρ - Mat.trace ((Graded.returnLe (Graded.gConst (loopExitOp U e₀))
    (Graded.gConst (loopContOp U e₀)) n).apply ρ)).Nonneg
  cases n with
  | zero =>
    rw [Graded.returnLe_zero, SuperOp.zero_apply]
    have htr0 : Mat.trace (Mat.zero : Mat QOmega data data) = 0 := by simp [Mat.trace]
    rw [htr0]
    have hsub : Mat.trace ρ - (0 : QOmega) = Mat.trace ρ := by qo
    rw [hsub]
    exact trace_nonneg_of_psd hρ
  | succ m =>
    have htel := telescoping_eq (loopExitOp U e₀) (loopContOp U e₀)
      (loopStep_trace_preserving hU e₀) (m + 1) ρ
    rw [Graded.returnLe_const, SuperOp.trace_sum]
    have hsub :
        Mat.trace ρ - fsum (m + 1) (fun r => Mat.trace ((loopExitOp U e₀ ∘ₛ (loopContOp U e₀).pow r.val).apply ρ)) =
          Mat.trace (((loopContOp U e₀).pow (m + 1)).apply ρ) := by
      rw [← htel]; qo
    rw [hsub]
    exact trace_nonneg_of_psd (loopContOp_pow_preserves_psd e₀ U (m + 1) hρ)

/-- **`returnInf_leastFixpoint` — Least Pre-Fixpoint Adequacy**:
1. At the graded power-series level, `W := Graded.whileLoop (gConst B₀) (gConst D₀)` is the
   **unique** graded fixpoint of `W = gShift B₀ + gShift (W ∘_g D₀)`, and each finite cutoff satisfies
   `S_{n+1} = B₀ + S_n ∘ D₀`.
2. In the Löwner PSD order over `QOmega = ℚ(ζ₈)`, **every** positive monotone pre-fixpoint
   `F : SuperOp QOmega data data` satisfying `B₀(σ) + F(D₀(σ)) ≤_L F(σ)` for all `PSD σ`
   upper-bounds **every** partial return sum `S_n(ρ) ≤_L F(ρ)` (and `Tr(S_n(ρ)) ≤ Tr(F(ρ))`),
   characterizing `⟦M⟧_CPM = ∑_k C_{M, k}` as the least fixpoint. -/
theorem returnInf_leastFixpoint {data auxEnv : Ports}
    (e₀ : Basis (stepEnv auxEnv))
    (U : Mat QOmega (data ++ stepEnv auxEnv) (data ++ stepEnv auxEnv))
    (F : SuperOp QOmega data data)
    (hF_pos : ∀ σ, Mat.PSD σ → Mat.PSD (F.apply σ))
    (_hF_mono : ∀ {A B}, A ≤_L B → F.apply A ≤_L F.apply B)
    (hF_pre : ∀ σ, Mat.PSD σ →
      ((loopExitOp U e₀).apply σ + F.apply ((loopContOp U e₀).apply σ)) ≤_L F.apply σ) :
    (Graded.whileLoop (Graded.gConst (loopExitOp U e₀)) (Graded.gConst (loopContOp U e₀)) =
      Graded.gAdd
        (Graded.gShift (Graded.gConst (loopExitOp U e₀)))
        (Graded.gShift (Graded.gComp
          (Graded.whileLoop (Graded.gConst (loopExitOp U e₀)) (Graded.gConst (loopContOp U e₀)))
          (Graded.gConst (loopContOp U e₀))))) ∧
    (∀ n : Nat, ∀ ρ : Mat QOmega data data, Mat.PSD ρ →
      (Graded.returnLe (Graded.gConst (loopExitOp U e₀))
        (Graded.gConst (loopContOp U e₀)) n).apply ρ ≤_L F.apply ρ ∧
      TraceOrder.le
        (Mat.trace ((Graded.returnLe (Graded.gConst (loopExitOp U e₀))
          (Graded.gConst (loopContOp U e₀)) n).apply ρ))
        (Mat.trace (F.apply ρ))) := by
  refine ⟨Graded.whileLoop_fixpoint _ _, ?_⟩
  intro n
  induction n with
  | zero =>
    intro ρ hρ
    have hle : (Graded.returnLe (Graded.gConst (loopExitOp U e₀))
        (Graded.gConst (loopContOp U e₀)) 0).apply ρ ≤_L F.apply ρ := by
      rw [Graded.returnLe_zero, SuperOp.zero_apply, ← psd_iff_zero_le]
      exact hF_pos ρ hρ
    exact ⟨hle, loewnerLe_imp_trace_le hle⟩
  | succ n ih =>
    intro ρ hρ
    have hDρ : Mat.PSD ((loopContOp U e₀).apply ρ) :=
      loopContOp_preserves_psd e₀ U hρ
    have hstep1 :
        ((loopExitOp U e₀) +
          Graded.returnLe (Graded.gConst (loopExitOp U e₀))
            (Graded.gConst (loopContOp U e₀)) n ∘ₛ loopContOp U e₀).apply ρ ≤_L
        ((loopExitOp U e₀).apply ρ + F.apply ((loopContOp U e₀).apply ρ)) :=
      loewnerLe_add_left _ (ih _ hDρ).1
    have hle :
        (Graded.returnLe (Graded.gConst (loopExitOp U e₀))
          (Graded.gConst (loopContOp U e₀)) (n + 1)).apply ρ ≤_L F.apply ρ := by
      rw [Graded.returnLe_const_fixpoint]
      exact loewnerLe_trans hstep1 (hF_pre ρ hρ)
    exact ⟨hle, loewnerLe_imp_trace_le hle⟩

end LoewnerFixpoint

end While
end Qif
