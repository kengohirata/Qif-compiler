import Qif.While.Clock
import Qif.While.Sim

/-!
# Syntactic online SWAP-clock machine (`docs/operational-semantics.tex` §5)

Provides the syntactic state space and `ClockList` layout invariants for the
online SWAP-clock operational semantics directly over `W : WProgram` and `L : ClockList`:

* `OnlineStepLabel`: distinguishes deterministic forward/extension transitions (`.det`)
  from the two outcomes of the end-of-round `p₀` projective test (`.meas true` / `.meas false`).
* Syntactic growth lemmas for `Clock.initial` and `Clock.extend` (`extend_nQ_le`,
  `extend_depth`).
* `ClockSimConfig`: executable syntactic online configuration over `WProgram`,
  `ClockList`, and compressed sparse state `CSim.SVec`.
-/

namespace Qif
namespace While

/-- Transition label for the online SWAP-clock operational semantics:
`.det` for deterministic forward scan and layer extension, `.meas b` for the binary
`p₀` projective test (`true` = halt, `false` = continue). -/
inductive OnlineStepLabel : Type where
  | det
  | meas (b : Bool)
  deriving DecidableEq, Repr

theorem initial_nQ (w : WProgram) : (initial w).nQ = w.root.nQ := rfl

theorem initial_depth (w : WProgram) : (initial w).depth = 0 := rfl

theorem allocate_nQ_le (codes : List TCode) (round : Nat)
    (addrs : List (List Nat × Nat)) (n : Nat) :
    n ≤ (allocate codes round addrs n).2 := by
  induction addrs generalizing n with
  | nil => simp [allocate]
  | cons a as ih =>
    simp only [allocate]
    exact Nat.le_trans (Nat.le_add_right n _) (ih _)

/-- Layer extension never shrinks the allocated data+environment qubit count. -/
theorem extend_nQ_le (w : WProgram) (L : ClockList) : L.nQ ≤ (extend w L).nQ :=
  allocate_nQ_le w.codes (L.depth + 1) (frontierAddrs L.instrs) L.nQ

theorem extend_depth (w : WProgram) (L : ClockList) :
    (extend w L).depth = L.depth + 1 := rfl

/-- The fresh environment qubits prepared in `|1⟩` during `extend w L`. -/
def freshEnvAlphas (w : WProgram) (L : ClockList) : List Nat :=
  (extend w L).newAlphas (L.depth + 1)

/-- Phase of the executable syntactic online SWAP-clock machine. -/
inductive ClockSimPhase where
  | scan (pc : List CInstr) (v : CSim.SVec)
  | test (v : CSim.SVec)
  | extend (v : CSim.SVec)
  deriving Repr

/-- Executable syntactic online configuration directly over `WProgram` and `ClockList`. -/
inductive ClockSimConfig (w : WProgram) where
  | running (r : Nat) (L : ClockList) (phase : ClockSimPhase)
  | done (out : CSim.SVec)
  deriving Repr

namespace ClockSimConfig

/-- Initial syntactic configuration for `w` on initial sparse vector `ψ`. -/
def init (w : WProgram) (ψ : List (Nat × QOmega)) : ClockSimConfig w :=
  .running 0 (initial w) (.scan (initial w).instrs (CSim.initVec w ψ))

/-- Executable single-step transition (`continueOnMeas` chooses branch at `test` for tracing). -/
def step (haltOnTest : Bool := false) {w : WProgram} :
    ClockSimConfig w → Option (ClockSimConfig w)
  | .done _ => none
  | .running r L (.scan (instr :: rest) v) =>
    some (.running r L (.scan rest (CSim.step v instr)))
  | .running r L (.scan [] v) =>
    some (.running r L (.test v))
  | .running r L (.test v) =>
    let (halted, pending) := CSim.test v
    if haltOnTest then some (.done halted)
    else some (.running r L (.extend pending))
  | .running r L (.extend v) =>
    let L' := extend w L
    let v' := CSim.prepAlphas (L'.newAlphas (L.depth + 1)) v
    some (.running (r + 1) L' (.scan L'.instrs v'))

end ClockSimConfig

end While
end Qif
