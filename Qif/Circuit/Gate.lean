/-!
# Primitive gates (executable, symbolic)

Gates are **uninterpreted forward names**.  The compiler only reads a gate's arity: it never
inspects a matrix and never asks for an inverse or an adjoint (there is no `Gate.adj`).  A
meaning is supplied separately on the proof side by an arbitrary interpretation
(`GateInterp`, `QifProof/Circuit/Gate.lean`); the standard Clifford+T matrices are one instance.
See `docs/architecture-plan.md` §3.
-/

namespace Qif

/-- A wire list. Each entry is a wire dimension. Basis states are big-endian. -/
abbrev Ports := List Nat

/-- `k` qubit wires. -/
abbrev qs (k : Nat) : Ports := List.replicate k 2

/-- Primitive gates: named forward qubit gates.  `sdg` and `tdg` are ordinary named basis
gates of the Clifford+T set (no compiler pass produces them).

`call i k` is an **opaque slot symbol** on `k` qubits: the `i`-th loop call of a finite
template (`docs/while-progress.tex` p. 4, `V_i : X_i♯ → X_i♯`).  It is produced only by the
dilation of a measured `while` (`Term.cwhile`), never by the surface language, and it is never
executed as a gate: the `while` back end (`Qif/While/Clock.lean`) replaces every occurrence by a
guarded wait `wait_j^g` and later inserts the compiled loop body behind it.  Like every other
gate it is an uninterpreted name for the proofs (an arbitrary `GateInterp`). -/
inductive Gate where
  | x | y | z | h | s | sdg | t | tdg
  | cx | cz | swap
  | ccx
  | call (id arity : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Gate

/-- Number of qubits the gate acts on. -/
def arity : Gate → Nat
  | x | y | z | h | s | sdg | t | tdg => 1
  | cx | cz | swap => 2
  | ccx => 3
  | call _ k => k

/-- The wires a gate acts on (inputs = outputs). Reducible, so that instance resolution sees
`Gate.ports .x` as `[2]`. -/
@[reducible] def ports : Gate → Ports
  | x | y | z | h | s | sdg | t | tdg => [2]
  | cx | cz | swap => [2, 2]
  | ccx => [2, 2, 2]
  | call _ k => qs k

theorem ports_eq (g : Gate) : g.ports = qs g.arity := by cases g <;> rfl

/-- Single-qubit gates. -/
def IsQubit (g : Gate) : Prop := g.ports = [2]

instance (g : Gate) : Decidable g.IsQubit := inferInstanceAs (Decidable (_ = _))

/-- The OpenQASM / printing name. -/
def name : Gate → String
  | x => "x" | y => "y" | z => "z" | h => "h" | s => "s" | sdg => "sdg" | t => "t"
  | tdg => "tdg" | cx => "cx" | cz => "cz" | swap => "swap" | ccx => "ccx"
  | call i _ => s!"call{i}"

/-- Is this an opaque loop slot? -/
def isCall : Gate → Bool
  | call .. => true
  | _ => false

end Gate

end Qif
