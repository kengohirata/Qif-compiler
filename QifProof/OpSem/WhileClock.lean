import Qif.OpSem.WhileClock
import QifProof.While.Bridge

/-!
# Syntactic online SWAP-clock transition system (`docs/operational-semantics.tex` §5)

Replaces the external `RoundStrategy` oracle with a syntactic small-step operational
transition system directly over `W : WProgram` and `L : ClockList`, advancing across
rounds via `Clock.extend W L`:

* `OnlinePhase K L` (`scan`, `test`, `extend`) and `OnlineConfig K W` (`running`, `done`).
* `OnlineStep`: six explicit inference rules (`scanGate`, `scanWait`, `scanEnd`,
  `testHalt`, `testCont`, `extendLayer`).
* `online_deterministic`, `online_progress`, `online_round_reaches_test`, and
  `online_unfold_reachable`.
-/

open scoped Qif.Mat

namespace Qif
namespace While

/-! ## Layout helpers and `Clock.extend` invariants -/

/-- Port list of a `ClockList`: `p₀, …, p_nSites` followed by `nQ` data/environment qubits. -/
@[reducible] def layoutPorts (L : ClockList) : Ports :=
  posPorts L.nSites ++ qubits L.nQ

theorem rewrite_sites_le (codes : List TCode) (blocks : List Block)
    (is : List CInstr) (s₀ : Nat) : s₀ ≤ (rewrite codes blocks is s₀).2 := by
  induction is generalizing s₀ with
  | nil => simp [rewrite]
  | cons instr rest ih =>
    cases instr with
    | gate _ => exact ih s₀
    | wait j g front =>
      cases front with
      | none => exact ih s₀
      | some f =>
        simp only [rewrite]
        split
        · rename_i c b _ _
          have h1 := (emitGates_sites (instQubit c f.data b.base) g f.addr c.children c.gates s₀).1
          exact Nat.le_trans h1 (ih _)
        · exact ih s₀

/-- `Clock.extend` never decreases `nSites`. -/
theorem extend_nSites_le (W : WProgram) (L : ClockList) : L.nSites ≤ (extend W L).nSites := by
  unfold extend
  dsimp only
  have h := rewrite_sites_le W.codes
    (L.blocks ++ (allocate W.codes (L.depth + 1) (frontierAddrs L.instrs) L.nQ).1)
    L.instrs (L.nSites + 1)
  omega

/-- Cast a matrix along a port equality on both sides. -/
def matCastSq {K : Type} {xs ys : Ports} (h : xs = ys) (A : Mat K xs xs) : Mat K ys ys :=
  h ▸ A

@[simp] theorem matCastSq_rfl {K : Type} {xs : Ports} (A : Mat K xs xs) :
    matCastSq rfl A = A := rfl

theorem trace_matCastSq {K : Type} [Lean.Grind.CommRing K] {xs ys : Ports} (h : xs = ys)
    (A : Mat K xs xs) : Mat.trace (matCastSq h A) = Mat.trace A := by
  subst h; rfl

theorem inOneHotMat_matCastSq {K : Type} [Scalar K] {J₁ J₂ : Nat} {d₁ d₂ : Ports}
    (hJ : J₁ = J₂) (hd : d₁ = d₂)
    {ρ : Mat K (posPorts J₁ ++ d₁) (posPorts J₁ ++ d₁)} (hρ : InOneHotMat ρ) :
    InOneHotMat (matCastSq (by rw [hJ, hd]) ρ) := by
  subst hJ; subst hd; exact hρ

private theorem portsAppendEq {a₁ a₂ b₁ b₂ : Ports} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    a₁ ++ b₁ = a₂ ++ b₂ := by
  subst ha; subst hb; rfl

/-- Build the basis state of `qubits ΔQ` initializing fresh `α` qubits to `|1⟩` and
fresh `z` qubits to `|0⟩`. -/
def freshEnvBasis (base : Nat) (alphas : List Nat) : (k : Nat) → Basis (qubits k)
  | 0 => ()
  | k + 1 => ((if alphas.contains (base + k) then (1 : Fin 2) else 0), freshEnvBasis base alphas k)

/-- Wait-gate transition matrix for `.wait j g _` on `L`'s layout. -/
def onlineWaitMat (K : Type) [Scalar K] [CliffordT K] (L : ClockList)
    (j : Nat) (hj : 1 ≤ j ∧ j ≤ L.nSites) (g : List (Nat × Bool)) :
    Mat K (layoutPorts L) (layoutPorts L) :=
  waitGate ⟨j, by omega⟩ (guardFn L.nQ g)

/-- Data-gate transition matrix for `.gate g` on `L`'s layout (controlled on `p₀ = 1`). -/
def onlineGateMat (K : Type) [Scalar K] [CliffordT K] (L : ClockList) (g : FlatGate) :
    Mat K (layoutPorts L) (layoutPorts L) :=
  ctrlRun (flatGateMat K L.nQ g)

/-- Projective `p₀ = 1` halting extraction tracing out `posPorts L.nSites` and all
auxiliary/environment qubits beyond `W.root.nQ`. -/
def haltExtract {K : Type} [Scalar K] (W : WProgram) (L : ClockList) (hwf : W.root.nQ ≤ L.nQ)
    (ρ : Mat K (layoutPorts L) (layoutPorts L)) :
    Mat K (qubits W.root.nQ) (qubits W.root.nQ) :=
  have hq : qubits L.nQ = qubits W.root.nQ ++ qubits (L.nQ - W.root.nQ) := by
    rw [← qs_add, Nat.add_sub_cancel' hwf]
  haltReturn (matCastSq (congrArg (posPorts L.nSites ++ ·) hq) ρ)

/-- Projective `p₀ = 0` pending state on `L`'s layout. -/
def contProject {K : Type} [Scalar K] (L : ClockList)
    (ρ : Mat K (layoutPorts L) (layoutPorts L)) :
    Mat K (layoutPorts L) (layoutPorts L) :=
  pendingMat ⬝ ρ ⬝ (pendingMat (J := L.nSites) (data := qubits L.nQ))†

private theorem trace_haltReturn_add_contPending {K : Type} [Scalar K] {J : Nat}
    (data₁ data₂ data : Ports) (hq : data = data₁ ++ data₂)
    (ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)) :
    Mat.trace (haltReturn (matCastSq (congrArg (posPorts J ++ ·) hq) ρ)) +
      Mat.trace (pendingMat ⬝ ρ ⬝ (pendingMat (J := J) (data := data))†) =
      Mat.trace ρ := by
  subst hq
  exact trace_haltReturn_add_contState ρ

theorem contProject_inOneHotMat {K : Type} [Scalar K] (L : ClockList)
    {ρ : Mat K (layoutPorts L) (layoutPorts L)} (hρ : InOneHotMat ρ) :
    InOneHotMat (contProject L ρ) := by
  refine inOneHotMat_adjoin_of_block (pendingMat (J := L.nSites) (data := qubits L.nQ)) ?_ hρ
  intro p' d' q c hp' hq
  simp only [pendingMat, Mat.diag_apply]
  have hne : Basis.append q c ≠ Basis.append p' d' := fun e =>
    hp' ((Basis.append_inj.mp e.symm).1 ▸ hq)
  simp [hne]

theorem trace_haltExtract_add_contProject {K : Type} [Scalar K] (W : WProgram) (L : ClockList)
    (hwf : W.root.nQ ≤ L.nQ) (ρ : Mat K (layoutPorts L) (layoutPorts L)) :
    Mat.trace (haltExtract W L hwf ρ) + Mat.trace (contProject L ρ) = Mat.trace ρ := by
  have hq : qubits L.nQ = qubits W.root.nQ ++ qubits (L.nQ - W.root.nQ) := by
    rw [← qs_add, Nat.add_sub_cancel' hwf]
  exact trace_haltReturn_add_contPending (qubits W.root.nQ) (qubits (L.nQ - W.root.nQ))
    (qubits L.nQ) hq ρ

/-- Embed the `p₀ = 0` pending density matrix from `L` into `Clock.extend W L`,
padding fresh position bits with `|0⟩` and fresh environment blocks with their
initial basis states. -/
def embedFresh {K : Type} [Scalar K] (W : WProgram) (L : ClockList)
    (ρ₀ : Mat K (layoutPorts L) (layoutPorts L)) :
    Mat K (layoutPorts (extend W L)) (layoutPorts (extend W L)) :=
  let L' := extend W L
  let ΔJ := L'.nSites - L.nSites
  let ΔQ := L'.nQ - L.nQ
  let e₀ := freshEnvBasis L.nQ (L'.newAlphas (L.depth + 1)) ΔQ
  have hJ : L.nSites + ΔJ = L'.nSites := Nat.add_sub_cancel' (extend_nSites_le W L)
  have hQ : qubits L.nQ ++ qubits ΔQ = qubits L'.nQ := by
    rw [← qs_add, Nat.add_sub_cancel' (extend_nQ_le W L)]
  matCastSq (portsAppendEq (congrArg posPorts hJ) hQ) (embedMat ΔJ e₀ ρ₀)

theorem trace_embedFresh {K : Type} [Scalar K] (W : WProgram) (L : ClockList)
    (ρ₀ : Mat K (layoutPorts L) (layoutPorts L)) :
    Mat.trace (embedFresh W L ρ₀) = Mat.trace ρ₀ := by
  unfold embedFresh
  rw [trace_matCastSq, trace_embedMat]

/-! ## Online SWAP-clock configurations and transitions (`docs/operational-semantics.tex` §5.2) -/

/-- Phase of the syntactic online SWAP-clock machine at a fixed `ClockList`. -/
inductive OnlinePhase (K : Type) (L : ClockList) where
  | scan (pc : List CInstr) (ρ : Mat K (layoutPorts L) (layoutPorts L))
  | test (ρ : Mat K (layoutPorts L) (layoutPorts L))
  | extend (ρ₀ : Mat K (layoutPorts L) (layoutPorts L))

/-- Syntactic online SWAP-clock configuration over `W : WProgram` and `ClockList`. -/
inductive OnlineConfig (K : Type) (W : WProgram) where
  | running (r : Nat) (L : ClockList) (phase : OnlinePhase K L)
  | done (out : Mat K (qubits W.root.nQ) (qubits W.root.nQ))

/-- Initial round-`0` online configuration on `ρ₀ : Mat K (qubits W.root.nQ) (qubits W.root.nQ)`. -/
def onlineInit (K : Type) [Scalar K] (W : WProgram)
    (ρ₀ : Mat K (qubits W.root.nQ) (qubits W.root.nQ)) : OnlineConfig K W :=
  .running 0 (initial W) (.scan (initial W).instrs (initMat ρ₀))

/-- Sequential matrix application of a `List CInstr` on `L`'s layout. -/
def applyOnlineList (K : Type) [Scalar K] [CliffordT K] (L : ClockList) :
    (pc : List CInstr) → SitesInRange pc 1 (L.nSites + 1) →
    Mat K (layoutPorts L) (layoutPorts L) → Mat K (layoutPorts L) (layoutPorts L)
  | [], _, ρ => ρ
  | .gate g :: rest, hs, ρ =>
    applyOnlineList K L rest (fun k hk => hs k (by simpa [CInstr.site?] using hk))
      (adjoinMat (onlineGateMat K L g) ρ)
  | .wait j g _ :: rest, hs, ρ =>
    have hj : 1 ≤ j ∧ j < L.nSites + 1 := hs j (by simp [CInstr.site?])
    applyOnlineList K L rest (fun k hk => hs k (by simp [CInstr.site?, hk]))
      (adjoinMat (onlineWaitMat K L j ⟨hj.1, Nat.le_of_lt_succ hj.2⟩ g) ρ)

/-- Small-step transition relation of the syntactic online SWAP-clock machine. -/
inductive OnlineStep (K : Type) [Scalar K] [CliffordT K] (W : WProgram) :
    OnlineStepLabel → OnlineConfig K W → OnlineConfig K W → Prop where
  | scanGate {r : Nat} {L : ClockList} {g : FlatGate} {rest : List CInstr}
      {ρ : Mat K (layoutPorts L) (layoutPorts L)} :
      OnlineStep K W .det
        (.running r L (.scan (.gate g :: rest) ρ))
        (.running r L (.scan rest (adjoinMat (onlineGateMat K L g) ρ)))
  | scanWait {r : Nat} {L : ClockList} {j : Nat} {g : List (Nat × Bool)} {f : Option Frontier}
      {rest : List CInstr} {ρ : Mat K (layoutPorts L) (layoutPorts L)}
      (hj : 1 ≤ j ∧ j ≤ L.nSites) :
      OnlineStep K W .det
        (.running r L (.scan (.wait j g f :: rest) ρ))
        (.running r L (.scan rest (adjoinMat (onlineWaitMat K L j hj g) ρ)))
  | scanEnd {r : Nat} {L : ClockList} {ρ : Mat K (layoutPorts L) (layoutPorts L)} :
      OnlineStep K W .det (.running r L (.scan [] ρ)) (.running r L (.test ρ))
  | testHalt {r : Nat} {L : ClockList} {ρ : Mat K (layoutPorts L) (layoutPorts L)}
      (hwf : W.root.nQ ≤ L.nQ) :
      OnlineStep K W (.meas true)
        (.running r L (.test ρ))
        (.done (haltExtract W L hwf ρ))
  | testCont {r : Nat} {L : ClockList} {ρ : Mat K (layoutPorts L) (layoutPorts L)} :
      OnlineStep K W (.meas false)
        (.running r L (.test ρ))
        (.running r L (.extend (contProject L ρ)))
  | extendLayer {r : Nat} {L : ClockList} {ρ₀ : Mat K (layoutPorts L) (layoutPorts L)} :
      OnlineStep K W .det
        (.running r L (.extend ρ₀))
        (.running (r + 1) (extend W L) (.scan (extend W L).instrs (embedFresh W L ρ₀)))

/-- Multi-step deterministic transitions within or across `extendLayer`. -/
inductive OnlineDetStar (K : Type) [Scalar K] [CliffordT K] (W : WProgram) :
    OnlineConfig K W → OnlineConfig K W → Prop where
  | refl (c : OnlineConfig K W) : OnlineDetStar K W c c
  | step {c₁ c₂ c₃ : OnlineConfig K W} :
      OnlineStep K W .det c₁ c₂ → OnlineDetStar K W c₂ c₃ → OnlineDetStar K W c₁ c₃

/-- Multi-step continuing run (deterministic steps and `.meas false` continuations). -/
inductive OnlineContStar (K : Type) [Scalar K] [CliffordT K] (W : WProgram) :
    OnlineConfig K W → OnlineConfig K W → Prop where
  | refl (c : OnlineConfig K W) : OnlineContStar K W c c
  | step {lbl : OnlineStepLabel} {c₁ c₂ c₃ : OnlineConfig K W} (hlbl : lbl ≠ .meas true) :
      OnlineStep K W lbl c₁ c₂ → OnlineContStar K W c₂ c₃ → OnlineContStar K W c₁ c₃

theorem OnlineContStar.trans {K : Type} [Scalar K] [CliffordT K] {W : WProgram}
    {c₁ c₂ c₃ : OnlineConfig K W} (h₁ : OnlineContStar K W c₁ c₂)
    (h₂ : OnlineContStar K W c₂ c₃) : OnlineContStar K W c₁ c₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hlbl hs _ ih => exact .step hlbl hs (ih h₂)

/-- Bounded-step deterministic closure of `OnlineStep .det`. -/
inductive OnlineDetSteps (K : Type) [Scalar K] [CliffordT K] (W : WProgram) :
    Nat → OnlineConfig K W → OnlineConfig K W → Prop where
  | zero (c : OnlineConfig K W) : OnlineDetSteps K W 0 c c
  | succ {n : Nat} {c₁ c₂ c₃ : OnlineConfig K W} :
      OnlineStep K W .det c₁ c₂ → OnlineDetSteps K W n c₂ c₃ → OnlineDetSteps K W (n + 1) c₁ c₃

theorem OnlineDetSteps.toContStar {K : Type} [Scalar K] [CliffordT K] {W : WProgram}
    {n : Nat} {c₁ c₂ : OnlineConfig K W} (h : OnlineDetSteps K W n c₁ c₂) :
    OnlineContStar K W c₁ c₂ := by
  induction h with
  | zero _ => exact .refl _
  | succ hs _ ih => exact .step (by simp) hs ih

namespace OnlineConfig

/-- Well-formedness invariant on syntactic online configurations:
`L` has valid distinct wait sites and `W.root.nQ ≤ L.nQ`, remaining `pc` sites are in range,
and the density matrix lies in the one-hot position subspace `InOneHotMat`. -/
def WF {K : Type} [Scalar K] {W : WProgram} : OnlineConfig K W → Prop
  | .done _ => True
  | .running _ L (.scan pc ρ) =>
    W.root.nQ ≤ L.nQ ∧ SitesInRange L.instrs 1 (L.nSites + 1) ∧ L.sites.Nodup ∧
      SitesInRange pc 1 (L.nSites + 1) ∧ InOneHotMat ρ
  | .running _ L (.test ρ) =>
    W.root.nQ ≤ L.nQ ∧ SitesInRange L.instrs 1 (L.nSites + 1) ∧ L.sites.Nodup ∧ InOneHotMat ρ
  | .running _ L (.extend ρ₀) =>
    W.root.nQ ≤ L.nQ ∧ SitesInRange L.instrs 1 (L.nSites + 1) ∧ L.sites.Nodup ∧ InOneHotMat ρ₀

end OnlineConfig

theorem onlineInit_wf {K : Type} [Scalar K] (W : WProgram)
    (ρ₀ : Mat K (qubits W.root.nQ) (qubits W.root.nQ)) :
    (onlineInit K W ρ₀).WF := by
  refine ⟨Nat.le_refl _, initial_sites_bound W, initial_sites_nodup W,
    initial_sites_bound W, initMat_inOneHotMat ρ₀⟩

/-- **Syntactic determinism**: for any fixed label (`.det`, `.meas true`, `.meas false`),
every configuration has at most one successor under `OnlineStep`. -/
theorem online_deterministic {K : Type} [Scalar K] [CliffordT K] (W : WProgram)
    {lbl : OnlineStepLabel} {c c₁ c₂ : OnlineConfig K W}
    (h₁ : OnlineStep K W lbl c c₁) (h₂ : OnlineStep K W lbl c c₂) : c₁ = c₂ := by
  cases h₁ <;> cases h₂ <;> rfl

/-- Preservation of `OnlineConfig.WF` across every `OnlineStep`. -/
theorem onlineStep_preserves_wf {K : Type} [Scalar K] [CliffordT K] (W : WProgram)
    {lbl : OnlineStepLabel} {c₁ c₂ : OnlineConfig K W}
    (hwf : c₁.WF) (hs : OnlineStep K W lbl c₁ c₂) : c₂.WF := by
  cases hs with
  | scanGate =>
    rcases hwf with ⟨hq, hL, hnod, hpc, hρ⟩
    exact ⟨hq, hL, hnod, fun k hk => hpc k (by simpa [CInstr.site?] using hk),
      ctrlRun_inOneHotMat _ hρ⟩
  | scanWait hj =>
    rcases hwf with ⟨hq, hL, hnod, hpc, hρ⟩
    exact ⟨hq, hL, hnod, fun k hk => hpc k (by simp [CInstr.site?, hk]),
      waitGate_inOneHotMat _ _ hρ⟩
  | scanEnd =>
    rcases hwf with ⟨hq, hL, hnod, _, hρ⟩
    exact ⟨hq, hL, hnod, hρ⟩
  | testHalt => trivial
  | testCont =>
    rcases hwf with ⟨hq, hL, hnod, hρ⟩
    exact ⟨hq, hL, hnod, contProject_inOneHotMat _ hρ⟩
  | @extendLayer _ L _ =>
    rcases hwf with ⟨hq, hL, hnod, hρ⟩
    obtain ⟨hL', hnod'⟩ := extend_sites W L hL hnod
    refine ⟨Nat.le_trans hq (extend_nQ_le W L), hL', hnod', hL', ?_⟩
    unfold embedFresh
    have hQ : qubits L.nQ ++ qubits ((extend W L).nQ - L.nQ) = qubits (extend W L).nQ := by
      rw [← qs_add, Nat.add_sub_cancel' (extend_nQ_le W L)]
    exact inOneHotMat_matCastSq (Nat.add_sub_cancel' (extend_nSites_le W L)) hQ
      (embedMat_inOneHotMat _ _ hρ)

/-- **Within-round termination**: every round-`r` `scan` configuration reaches `test`
deterministically in exact `pc.length + 1` forward steps (`pc.length` instruction steps
followed by `scanEnd`). -/
theorem online_round_reaches_test {K : Type} [Scalar K] [CliffordT K] (W : WProgram)
    (r : Nat) (L : ClockList) (pc : List CInstr) (hs : SitesInRange pc 1 (L.nSites + 1))
    (ρ : Mat K (layoutPorts L) (layoutPorts L)) :
    OnlineDetSteps K W (pc.length + 1)
      (.running r L (.scan pc ρ))
      (.running r L (.test (applyOnlineList K L pc hs ρ))) := by
  induction pc generalizing ρ with
  | nil => exact .succ .scanEnd (.zero _)
  | cons instr rest ih =>
    cases instr with
    | gate g =>
      exact .succ .scanGate (ih (fun k hk => hs k (by simpa [CInstr.site?] using hk)) _)
    | wait j g f =>
      have hj : 1 ≤ j ∧ j < L.nSites + 1 := hs j (by simp [CInstr.site?])
      exact .succ (.scanWait ⟨hj.1, Nat.le_of_lt_succ hj.2⟩)
        (ih (fun k hk => hs k (by simp [CInstr.site?, hk])) _)

/-- **Syntactic progress**: every well-formed non-`done` configuration either takes a unique
deterministic step preserving `WF`, or is at `test` where `testHalt` and `testCont` form a
complete trace-preserving binary instrument (`Tr(out) + Tr(cont) = Tr(ρ)`), and `testCont`
advances via `extendLayer` to a well-formed round-`r + 1` configuration. -/
theorem online_progress {K : Type} [Scalar K] [CliffordT K] (W : WProgram)
    {c : OnlineConfig K W} (hwf : c.WF) (hnotDone : ∀ out, c ≠ .done out) :
    (∃ c', OnlineStep K W .det c c' ∧ c'.WF ∧ ∀ c'', OnlineStep K W .det c c'' → c'' = c') ∨
    (∃ r L ρ out nextCfg,
      c = .running r L (.test ρ) ∧
      OnlineStep K W (.meas true) c (.done out) ∧
      OnlineStep K W (.meas false) c (.running r L (.extend (contProject L ρ))) ∧
      OnlineStep K W .det (.running r L (.extend (contProject L ρ))) nextCfg ∧
      nextCfg.WF ∧
      Mat.trace out + Mat.trace (contProject L ρ) = Mat.trace ρ) := by
  cases c with
  | done out => exact absurd rfl (hnotDone out)
  | running r L phase =>
    cases phase with
    | scan pc ρ =>
      cases pc with
      | nil =>
        left
        refine ⟨.running r L (.test ρ), .scanEnd, onlineStep_preserves_wf W hwf .scanEnd,
          fun c'' hc'' => online_deterministic W hc'' .scanEnd⟩
      | cons instr rest =>
        cases instr with
        | gate g =>
          left
          refine ⟨_, .scanGate, onlineStep_preserves_wf W hwf .scanGate,
            fun c'' hc'' => online_deterministic W hc'' .scanGate⟩
        | wait j g f =>
          have hj : 1 ≤ j ∧ j < L.nSites + 1 := hwf.2.2.2.1 j (by simp [CInstr.site?])
          have hj' : 1 ≤ j ∧ j ≤ L.nSites := ⟨hj.1, Nat.le_of_lt_succ hj.2⟩
          left
          refine ⟨_, .scanWait hj', onlineStep_preserves_wf W hwf (.scanWait hj'),
            fun c'' hc'' => online_deterministic W hc'' (.scanWait hj')⟩
    | extend pending =>
      left
      refine ⟨_, .extendLayer, onlineStep_preserves_wf W hwf .extendLayer,
        fun c'' hc'' => online_deterministic W hc'' .extendLayer⟩
    | test ρ =>
      right
      have hq : W.root.nQ ≤ L.nQ := hwf.1
      have hs1 : OnlineStep K W (.meas true) (.running r L (.test ρ))
          (.done (haltExtract W L hq ρ)) := .testHalt hq
      have hs2 : OnlineStep K W (.meas false) (.running r L (.test ρ))
          (.running r L (.extend (contProject L ρ))) := .testCont
      have hwf2 := onlineStep_preserves_wf W hwf hs2
      have hwf3 := onlineStep_preserves_wf W hwf2 .extendLayer
      exact ⟨r, L, ρ, haltExtract W L hq ρ, _, rfl, hs1, hs2, .extendLayer, hwf3,
        trace_haltExtract_add_contProject W L hq ρ⟩

/-- Starting from `onlineInit K W ρ₀`, continuing for `r` rounds reaches a round-`r`
`scan` configuration whose syntactic `ClockList` is literally `unfold W r`. -/
theorem online_unfold_reachable {K : Type} [Scalar K] [CliffordT K] (W : WProgram)
    (ρ₀ : Mat K (qubits W.root.nQ) (qubits W.root.nQ)) (r : Nat) :
    ∃ ρ, OnlineContStar K W (onlineInit K W ρ₀)
      (.running r (unfold W r) (.scan (unfold W r).instrs ρ)) := by
  induction r with
  | zero => exact ⟨initMat ρ₀, .refl _⟩
  | succ r ih =>
    obtain ⟨ρ, hreach⟩ := ih
    have hs := (unfold_sites_inv W r).1
    have htest := online_round_reaches_test W r (unfold W r) (unfold W r).instrs hs ρ
    have hcont : OnlineContStar K W (.running r (unfold W r) (.scan (unfold W r).instrs ρ))
        (.running (r + 1) (unfold W (r + 1)) (.scan (unfold W (r + 1)).instrs
          (embedFresh W (unfold W r) (contProject (unfold W r)
            (applyOnlineList K (unfold W r) (unfold W r).instrs hs ρ))))) := by
      have hd : OnlineContStar K W (.running r (unfold W r) (.scan (unfold W r).instrs ρ))
          (.running r (unfold W r) (.test (applyOnlineList K (unfold W r) (unfold W r).instrs hs ρ))) :=
        htest.toContStar
      exact hd.trans (.step (by simp) .testCont (.step (by simp) .extendLayer (.refl _)))
    exact ⟨_, hreach.trans hcont⟩
