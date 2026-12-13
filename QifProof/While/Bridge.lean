import Qif.While.Clock
import QifProof.While.Adequacy
import QifProof.Machine.DaggerFree

/-!
# Bridge from `Qif/While` (`Template`, `Clock`) to `QifProof/While`

Connects the executable `while` compiler and clock unfolder (`Qif/While/Template.lean`,
`Qif/While/Clock.lean`) to the formal SWAP-clock and marked-dilation theorems
(`QifProof/While/Clock.lean`, `QifProof/While/Adequacy.lean`, `QifProof/Machine/Root.lean`):

1. **Unconditional site well-formedness and distinctness (`unfold_sites_bound`, `unfold_sites_nodup`)**:
   for every compiled `WProgram` `w` and every unfolding round `n`, every wait site in
   `unfold w n` satisfies `1 ≤ j ≤ (unfold w n).nSites` and the sites `(unfold w n).sites` are
   pairwise distinct.
2. **Translation to `ClockInstr` (`unfoldToClockInstrs`)**: converts any `unfold w n` into a
   `List (ClockInstr K (unfold w n).nSites (qubits nQ))`, proves `DistinctSites` unconditionally,
   and transfers `applyList_preserves_oneHot`, `roundReturned_eq_transferPoly`, and
   `marked_dilation_channel` directly to the executable unfolder's lists.
3. **Template compilation bridge (`compileStep_pipeline`, `compileWhile_root_pipeline`)**:
   connects `compileStep` and `compileWhile` directly to `Qif.pipeline`, `Qif.lower`,
   `Qif.pipeline_lower_adequate`, and `Qif.pipeline_gates`.
-/

open scoped Qif.Mat

namespace Qif
namespace While

/-! ## 1. Site bounds and distinctness for `emitGates`, `rewrite`, `initial`, `extend`, `unfold` -/

/-- Every wait site in `is` lies in `[lo, hi)`. -/
def SitesInRange (is : List CInstr) (lo hi : Nat) : Prop :=
  ∀ j ∈ is.filterMap CInstr.site?, lo ≤ j ∧ j < hi

theorem sitesInRange_mono {is : List CInstr} {lo₁ lo₂ hi₁ hi₂ : Nat}
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) (h : SitesInRange is lo₁ hi₁) :
    SitesInRange is lo₂ hi₂ :=
  fun j hj => let ⟨h₁, h₂⟩ := h j hj; ⟨Nat.le_trans hlo h₁, Nat.lt_of_lt_of_le h₂ hhi⟩

theorem sitesInRange_append {is₁ is₂ : List CInstr} {lo hi : Nat}
    (h₁ : SitesInRange is₁ lo hi) (h₂ : SitesInRange is₂ lo hi) :
    SitesInRange (is₁ ++ is₂) lo hi := by
  intro j hj
  simp only [List.filterMap_append, List.mem_append] at hj
  exact hj.elim (h₁ j) (h₂ j)

theorem nodup_append {α : Type} {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (hdisj : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at hx ⊢
    exact ⟨⟨hx.1, hdisj x List.mem_cons_self⟩,
      ih hx.2 (fun a ha => hdisj a (List.mem_cons_of_mem _ ha))⟩

theorem nodup_of_map {α β : Type} (f : α → β) {xs : List α} (h : (xs.map f).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

theorem emitGates_sites (qmap : Nat → Nat) (guard : List (Nat × Bool)) (addr : List Nat)
    (children : List (Nat × Nat)) (gs : List FlatGate) (site₀ : Nat) :
    let r := emitGates qmap guard addr children gs site₀
    site₀ ≤ r.2 ∧ SitesInRange r.1 site₀ r.2 ∧ (r.1.filterMap CInstr.site?).Nodup := by
  induction gs generalizing site₀ with
  | nil =>
    simp [emitGates, SitesInRange]
  | cons g gs ih =>
    dsimp only
    cases hgate : g.gate with
    | call i k =>
      have ih' := ih (site₀ + 1)
      rcases ih' with ⟨hs, hrange, hnod⟩
      simp only [emitGates, hgate]
      refine ⟨Nat.le_trans (Nat.le_succ site₀) hs, ?_, ?_⟩
      · intro j hj
        simp only [List.filterMap_cons, CInstr.site?, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hs⟩
        · exact sitesInRange_mono (Nat.le_succ site₀) (Nat.le_refl _) hrange j hj
      · simp only [List.filterMap_cons, CInstr.site?, List.nodup_cons]
        refine ⟨fun hmem => ?_, hnod⟩
        have hb := hrange site₀ hmem
        omega
    | x | y | z | h | s | sdg | t | tdg | cx | cz | swap | ccx =>
      have ih' := ih site₀
      simp only [emitGates, hgate]
      refine ⟨ih'.1, ?_, ?_⟩
      · intro j hj
        dsimp only [List.filterMap, CInstr.site?] at hj
        exact ih'.2.1 j hj
      · dsimp only [List.filterMap, CInstr.site?]
        exact ih'.2.2

theorem initial_sites_bound (w : WProgram) :
    SitesInRange (initial w).instrs 1 ((initial w).nSites + 1) := by
  have hs := (emitGates_sites id [] [] w.root.children w.root.flat.gates 1).2.1
  simp only [initial] at hs ⊢
  intro j hj
  have := hs j hj
  omega

theorem initial_sites_nodup (w : WProgram) : (initial w).sites.Nodup :=
  (emitGates_sites id [] [] w.root.children w.root.flat.gates 1).2.2

theorem rewrite_sites (codes : List TCode) (blocks : List Block) (is : List CInstr) (site₀ : Nat)
    (hs : SitesInRange is 1 site₀) (hnod : (is.filterMap CInstr.site?).Nodup) :
    let r := rewrite codes blocks is site₀
    site₀ ≤ r.2 ∧
    SitesInRange r.1 1 r.2 ∧
    (r.1.filterMap CInstr.site?).Nodup ∧
    (∀ k ∈ r.1.filterMap CInstr.site?, k ∈ is.filterMap CInstr.site? ∨ site₀ ≤ k) := by
  induction is generalizing site₀ with
  | nil =>
    simp [rewrite, SitesInRange]
  | cons instr is ih =>
    cases instr with
    | gate g =>
      have hnod_tail : (is.filterMap CInstr.site?).Nodup := by
        simpa [List.filterMap, CInstr.site?] using hnod
      have hs_tail : SitesInRange is 1 site₀ := fun k hk => by
        apply hs k
        simpa [List.filterMap, CInstr.site?] using hk
      obtain ⟨hs', hrange', hnod', hmem'⟩ := ih site₀ hs_tail hnod_tail
      refine ⟨hs', ?_, ?_, ?_⟩
      · intro k hk
        dsimp only [rewrite, List.filterMap, CInstr.site?] at hk
        exact hrange' k hk
      · dsimp only [rewrite, List.filterMap, CInstr.site?]
        exact hnod'
      · intro k hk
        dsimp only [rewrite, List.filterMap, CInstr.site?] at hk ⊢
        exact hmem' k hk
    | wait j g front =>
      dsimp only [List.filterMap, CInstr.site?] at hnod
      rw [List.nodup_cons] at hnod
      have hj_not_tail : j ∉ is.filterMap CInstr.site? := hnod.1
      have hnod_tail : (is.filterMap CInstr.site?).Nodup := hnod.2
      have hj_bounds : 1 ≤ j ∧ j < site₀ := hs j (by simp [List.filterMap, CInstr.site?])
      have hs_tail : SitesInRange is 1 site₀ := fun k hk =>
        hs k (by simp [List.filterMap, CInstr.site?, hk])
      cases front with
      | none =>
        obtain ⟨hs', hrange', hnod', hmem'⟩ := ih site₀ hs_tail hnod_tail
        refine ⟨hs', ?_, ?_, ?_⟩
        · intro k hk
          dsimp only [rewrite, List.filterMap, CInstr.site?] at hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact ⟨hj_bounds.1, Nat.lt_of_lt_of_le hj_bounds.2 hs'⟩
          · exact hrange' k hk
        · dsimp only [rewrite, List.filterMap, CInstr.site?]
          rw [List.nodup_cons]
          refine ⟨fun hmem => ?_, hnod'⟩
          rcases hmem' j hmem with hj_in | hge
          · exact hj_not_tail hj_in
          · omega
        · intro k hk
          dsimp only [rewrite, List.filterMap, CInstr.site?] at hk ⊢
          rcases List.mem_cons.mp hk with rfl | hk
          · exact Or.inl (List.mem_cons_self)
          · rcases hmem' k hk with hk_in | hge
            · exact Or.inl (List.mem_cons_of_mem _ hk_in)
            · exact Or.inr hge
      | some f =>
        dsimp only
        simp only [rewrite]
        split
        · rename_i c b _ _
          have hbody := emitGates_sites (instQubit c f.data b.base) g f.addr c.children c.gates site₀
          rcases hbody with ⟨hs_body, hrange_body, hnod_body⟩
          have hs_tail' : SitesInRange is 1
              (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).2 :=
            sitesInRange_mono (Nat.le_refl 1) hs_body hs_tail
          obtain ⟨hs', hrange', hnod', hmem'⟩ :=
            ih (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).2 hs_tail' hnod_tail
          have hs_tot : site₀ ≤
              (rewrite codes blocks is
                (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).2).2 :=
            Nat.le_trans hs_body hs'
          have hbody_range : SitesInRange
              (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).1 1
              (rewrite codes blocks is
                (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).2).2 :=
            sitesInRange_mono (by omega) hs' hrange_body
          have h_rest_range : SitesInRange
              ((emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).1 ++
                (rewrite codes blocks is
                  (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).2).1) 1
              (rewrite codes blocks is
                (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).2).2 :=
            sitesInRange_append hbody_range hrange'
          have hdisj_body_rest : ∀ k ∈
              (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).1.filterMap CInstr.site?,
              k ∉ (rewrite codes blocks is
                (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).2).1.filterMap CInstr.site? := by
            intro k hk_body hk_rest
            have hk_b := hrange_body k hk_body
            rcases hmem' k hk_rest with hk_is | hk_ge
            · have hk_old := hs_tail k hk_is
              omega
            · omega
          have hnod_rest :
              (((emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).1 ++
                (rewrite codes blocks is
                  (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).2).1).filterMap
                  CInstr.site?).Nodup := by
            rw [List.filterMap_append]
            exact nodup_append hnod_body hnod' hdisj_body_rest
          have hj_not_rest : j ∉
              ((emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).1 ++
                (rewrite codes blocks is
                  (emitGates (instQubit c f.data b.base) g f.addr c.children c.gates site₀).2).1).filterMap
                  CInstr.site? := by
            simp only [List.filterMap_append, List.mem_append, not_or]
            refine ⟨fun hk => ?_, fun hk => ?_⟩
            · have := hrange_body j hk; omega
            · rcases hmem' j hk with hj_in | hge
              · exact hj_not_tail hj_in
              · omega
          refine ⟨hs_tot, ?_, ?_, ?_⟩
          · intro k hk
            change k ∈ j :: List.filterMap CInstr.site? (_ ++ _) at hk
            rcases List.mem_cons.mp hk with rfl | hk
            · exact ⟨hj_bounds.1, Nat.lt_of_lt_of_le hj_bounds.2 hs_tot⟩
            · exact h_rest_range k hk
          · change (j :: List.filterMap CInstr.site? (_ ++ _)).Nodup
            rw [List.nodup_cons]
            exact ⟨hj_not_rest, hnod_rest⟩
          · intro k hk
            change k ∈ j :: List.filterMap CInstr.site? (_ ++ _) at hk
            change k ∈ j :: List.filterMap CInstr.site? is ∨ site₀ ≤ k
            rw [List.mem_cons, List.filterMap_append, List.mem_append] at hk
            rcases hk with rfl | hk_body | hk_tail
            · exact Or.inl List.mem_cons_self
            · exact Or.inr (hrange_body k hk_body).1
            · rcases hmem' k hk_tail with hk_in | hge
              · exact Or.inl (List.mem_cons_of_mem _ hk_in)
              · exact Or.inr (Nat.le_trans hs_body hge)
        · obtain ⟨hs', hrange', hnod', hmem'⟩ := ih site₀ hs_tail hnod_tail
          refine ⟨hs', ?_, ?_, ?_⟩
          · intro k hk
            dsimp only [List.filterMap, CInstr.site?] at hk
            rcases List.mem_cons.mp hk with rfl | hk
            · exact ⟨hj_bounds.1, Nat.lt_of_lt_of_le hj_bounds.2 hs'⟩
            · exact hrange' k hk
          · dsimp only [List.filterMap, CInstr.site?]
            rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hnod'⟩
            rcases hmem' j hmem with hj_in | hge
            · exact hj_not_tail hj_in
            · omega
          · intro k hk
            dsimp only [List.filterMap, CInstr.site?] at hk ⊢
            rcases List.mem_cons.mp hk with rfl | hk
            · exact Or.inl List.mem_cons_self
            · rcases hmem' k hk with hk_in | hge
              · exact Or.inl (List.mem_cons_of_mem _ hk_in)
              · exact Or.inr hge

theorem extend_sites (w : WProgram) (L : ClockList)
    (hb : SitesInRange L.instrs 1 (L.nSites + 1)) (hnod : L.sites.Nodup) :
    SitesInRange (extend w L).instrs 1 ((extend w L).nSites + 1) ∧
    (extend w L).sites.Nodup := by
  have hr := rewrite_sites w.codes (L.blocks ++ (allocate w.codes (L.depth + 1)
    (frontierAddrs L.instrs) L.nQ).1) L.instrs (L.nSites + 1) hb hnod
  rcases hr with ⟨hs, hrange, hnod', _⟩
  simp only [extend, ClockList.sites]
  refine ⟨?_, hnod'⟩
  intro j hj
  have := hrange j hj
  omega

theorem unfold_sites_inv (w : WProgram) (n : Nat) :
    SitesInRange (unfold w n).instrs 1 ((unfold w n).nSites + 1) ∧
    (unfold w n).sites.Nodup := by
  induction n with
  | zero => exact ⟨initial_sites_bound w, initial_sites_nodup w⟩
  | succ n ih => exact extend_sites w (unfold w n) ih.1 ih.2

/-- **Unconditional site bounds**: every wait site `j` in `unfold w n` satisfies
`1 ≤ j ≤ (unfold w n).nSites`. -/
theorem unfold_sites_bound (w : WProgram) (n : Nat) :
    ∀ j ∈ (unfold w n).sites, 1 ≤ j ∧ j ≤ (unfold w n).nSites := by
  intro j hj
  have h := (unfold_sites_inv w n).1 j hj
  omega

/-- **Unconditional site distinctness**: for every compiled program `w` and every round `n`,
the wait sites of `unfold w n` are pairwise distinct. -/
theorem unfold_sites_nodup (w : WProgram) (n : Nat) : (unfold w n).sites.Nodup :=
  (unfold_sites_inv w n).2

/-! ## 2. Translation from `ClockList` to `ClockInstr` -/

section Translate

/-- Guard predicate on `Basis (qubits nQ)` checking a list of `(qubit, polarity)` controls. -/
def guardFn (nQ : Nat) (cs : List (Nat × Bool)) (d : Basis (qubits nQ)) : Bool :=
  cs.all fun c => FlatCircuit.cfgOf nQ d c.1 == c.2

/-- Matrix of a flat gate on `qubits nQ`, defined directly from `FlatGate.act`. -/
def flatGateMat (K : Type) [Scalar K] [CliffordT K] (nQ : Nat) (g : FlatGate) :
    Mat K (qubits nQ) (qubits nQ) :=
  fun y x => g.act (fun σ => if readQ nQ (List.range nQ) σ = x then 1 else 0)
    (FlatCircuit.cfgOf nQ y)

/-- Convert an instruction list `is` whose wait sites lie in `[1, J]` to `ClockInstr K J (qubits nQ)`. -/
def instrsToClock (K : Type) [Scalar K] [CliffordT K] (J nQ : Nat) :
    (is : List CInstr) → SitesInRange is 1 (J + 1) → List (ClockInstr K J (qubits nQ))
  | [], _ => []
  | .gate g :: is, h =>
    .gate (flatGateMat K nQ g) :: instrsToClock K J nQ is (fun j hj => h j (by simpa [CInstr.site?] using hj))
  | .wait j cs _ :: is, h =>
    have hj : 1 ≤ j ∧ j < J + 1 := h j (by simp [CInstr.site?])
    let site : Fin (J + 1) := ⟨j, hj.2⟩
    have hne : site ≠ 0 := by intro e; have hv := congrArg Fin.val e; simp [site] at hv; omega
    .wait site hne (guardFn nQ cs) ::
      instrsToClock K J nQ is (fun k hk => h k (by simp [CInstr.site?, hk]))

/-- Translate `unfold w n` into a `List (ClockInstr K (unfold w n).nSites (qubits nQ))`. -/
def unfoldToClockInstrs (K : Type) [Scalar K] [CliffordT K] (w : WProgram) (n nQ : Nat) :
    List (ClockInstr K (unfold w n).nSites (qubits nQ)) :=
  instrsToClock K (unfold w n).nSites nQ (unfold w n).instrs (unfold_sites_inv w n).1

theorem instrsToClock_waitSites (K : Type) [Scalar K] [CliffordT K] (J nQ : Nat)
    (is : List CInstr) (h : SitesInRange is 1 (J + 1)) :
    (ClockInstr.waitSites (instrsToClock K J nQ is h)).map Fin.val =
      is.filterMap CInstr.site? := by
  induction is with
  | nil => rfl
  | cons instr is ih =>
    cases instr with
    | gate g =>
      dsimp only [instrsToClock, List.filterMap, CInstr.site?]
      rw [ClockInstr.waitSites_gate]
      exact ih _
    | wait j cs front =>
      dsimp only [instrsToClock, List.filterMap, CInstr.site?]
      rw [ClockInstr.waitSites_wait]
      simp only [List.map_cons]
      congr 1
      exact ih _

theorem instrsToClock_distinctSites (K : Type) [Scalar K] [CliffordT K] (J nQ : Nat)
    (is : List CInstr) (h : SitesInRange is 1 (J + 1))
    (hnod : (is.filterMap CInstr.site?).Nodup) :
    ClockInstr.DistinctSites (instrsToClock K J nQ is h) := by
  unfold ClockInstr.DistinctSites
  have hmap := instrsToClock_waitSites K J nQ is h
  rw [← hmap] at hnod
  exact nodup_of_map Fin.val hnod

/-- **Distinct wait sites for every compiled `while` program**: `unfoldToClockInstrs K w n nQ`
satisfies `ClockInstr.DistinctSites` for every `w` and every round `n`. -/
theorem unfoldToClockInstrs_distinctSites (K : Type) [Scalar K] [CliffordT K]
    (w : WProgram) (n nQ : Nat) :
    ClockInstr.DistinctSites (unfoldToClockInstrs K w n nQ) :=
  instrsToClock_distinctSites K (unfold w n).nSites nQ (unfold w n).instrs
    (unfold_sites_inv w n).1 (unfold_sites_nodup w n)

/-- Every compiled and unfolded `while` program preserves the one-hot position subspace. -/
theorem unfoldToClockInstrs_preserves_oneHot (K : Type) [Scalar K] [CliffordT K]
    (w : WProgram) (n nQ : Nat) {v : Vec K (posPorts (unfold w n).nSites ++ qubits nQ)}
    (hv : InOneHot v) :
    InOneHot (ClockInstr.applyList (unfoldToClockInstrs K w n nQ) v) :=
  ClockInstr.applyList_preserves_oneHot (unfoldToClockInstrs K w n nQ) hv

/-- Every compiled and unfolded `while` program obeys the transfer polynomial identity
`roundReturned L v₀ r = (transferPoly L r) ⬝ v₀`. -/
theorem unfoldToClockInstrs_roundReturned_eq_transferPoly (K : Type) [Scalar K] [CliffordT K]
    (w : WProgram) (n nQ : Nat) (v₀ : Vec K (qubits nQ)) (r : Nat) :
    ClockInstr.roundReturned (unfoldToClockInstrs K w n nQ) v₀ r =
      ClockInstr.transferPoly (unfoldToClockInstrs K w n nQ) r ⬝ v₀ :=
  ClockInstr.roundReturned_eq_transferPoly (unfoldToClockInstrs K w n nQ)
    (unfoldToClockInstrs_distinctSites K w n nQ) v₀ r

theorem distinctSites_cast {K : Type} [Lean.Grind.CommRing K] {J : Nat} {d₁ d₂ : Ports}
    (h : d₁ = d₂) (L : List (ClockInstr K J d₁)) (hnd : ClockInstr.DistinctSites L) :
    ClockInstr.DistinctSites (h ▸ L) := by
  subst h; exact hnd

/-- Every compiled and unfolded `while` program satisfies the marked-dilation channel theorem
(`while-progress.tex` eqs. (7) and (10)). -/
theorem unfoldToClockInstrs_marked_dilation (K : Type) [Scalar K] [CliffordT K]
    (w : WProgram) (n nQ : Nat) (r : Nat) :
    let L : List (ClockInstr K (unfold w n).nSites (qubits nQ ++ [])) :=
      (List.append_nil (qubits nQ)).symm ▸ unfoldToClockInstrs K w n nQ
    roundChannel (K := K) (data := qubits nQ) (env := []) L () r =
      traceEnvAdjoin (data := qubits nQ) (env := []) () (ClockInstr.transferPoly L r) := by
  intro L
  apply marked_dilation_channel
  exact distinctSites_cast (List.append_nil (qubits nQ)).symm (unfoldToClockInstrs K w n nQ)
    (unfoldToClockInstrs_distinctSites K w n nQ)

end Translate

/-! ## 3. Template compilation bridge (`compileStep` and `compileWhile` to `Qif.pipeline`) -/

section Templates

/-- Every successfully compiled loop template `compileStep opts L` compiles the one-step
derivation `stepTerm L.X L.hfo (Term.renum L.body 1).1 L.body` through `Qif.pipeline` and
`Qif.lower`, so `pipeline_lower_adequate` and `pipeline_gates` apply to it directly. -/
theorem compileStep_pipeline {opts : Options} {L : LoopDef} {c : TCode} {kids : List LoopDef}
    (h : compileStep opts L = .ok (c, kids)) :
    let r := Term.renum L.body 1
    let t := stepTerm L.X L.hfo r.1 L.body
    ∃ art f, pipeline opts t = .ok art ∧ lower art.compiled.circ = .ok f ∧
      kids = r.2 ∧ c.gates = f.gates ++ homeFixup art.nIn (L.X.eraseBit.pos) art.compiled.z f.outputs := by
  unfold compileStep at h
  dsimp only at h
  cases hp : pipeline opts (stepTerm L.X L.hfo (Term.renum L.body 1).1 L.body) with
  | error e => simp [hp, bind, Except.bind] at h
  | ok art =>
    simp only [hp, bind, Except.bind] at h
    cases hl : lowerCompiled art with
    | error e => simp [hl] at h
    | ok f =>
      simp only [hl] at h
      split at h
      · cases h
      · split at h
        · cases h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          unfold lowerCompiled at hl
          cases hl' : lower art.compiled.circ with
          | error e => simp [hl'] at hl
          | ok f' =>
            simp only [hl', Except.ok.injEq] at hl
            subst hl
            exact ⟨art, f', hp, hl', rfl, rfl⟩

/-- The root of every `compileWhile` program compiles `(Term.renum p.main 1).1` through
`Qif.pipeline` and `Qif.lower`, so `pipeline_lower_adequate` and `pipeline_gates` apply to the
root template directly. -/
theorem compileWhile_root_pipeline {p : Program} {opts : Options} {names : List String} {w : WProgram}
    (h : compileWhile p opts names = .ok w) :
    ∃ art, pipeline opts (Term.renum p.main 1).1 = .ok art ∧
      lower art.compiled.circ = .ok w.root.flat := by
  unfold compileWhile at h
  dsimp only at h
  split at h
  · cases h
  · cases hp : pipeline opts (Term.renum p.main 1).1 with
    | error e => simp [hp, bind, Except.bind] at h
    | ok art =>
      simp only [hp, bind, Except.bind] at h
      cases hl : lowerCompiled art with
      | error e => simp [hl] at h
      | ok f =>
        simp only [hl] at h
        cases hf : compileForest opts (p.main.size + 1) (Term.renum p.main 1).2 0 with
        | error e => simp [hf] at h
        | ok res =>
          simp only [hf] at h
          split at h
          · cases h
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            unfold lowerCompiled at hl
            cases hl' : lower art.compiled.circ with
            | error e => simp [hl'] at hl
            | ok f' =>
              simp only [hl', Except.ok.injEq] at hl
              subst hl
              exact ⟨art, rfl, hl'⟩

end Templates

end While
end Qif
