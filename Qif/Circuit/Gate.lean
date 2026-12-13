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
gates of the Clifford+T set (no compiler pass produces them). -/
inductive Gate where
  | x | y | z | h | s | sdg | t | tdg
  | cx | cz | swap
  | ccx
  deriving DecidableEq, Repr, Inhabited

namespace Gate

/-- Number of qubits the gate acts on. -/
def arity : Gate → Nat
  | x | y | z | h | s | sdg | t | tdg => 1
  | cx | cz | swap => 2
  | ccx => 3

/-- The wires a gate acts on (inputs = outputs). Reducible, so that instance resolution sees
`Gate.ports .x` as `[2]`. -/
@[reducible] def ports : Gate → Ports
  | x | y | z | h | s | sdg | t | tdg => [2]
  | cx | cz | swap => [2, 2]
  | ccx => [2, 2, 2]

theorem ports_eq (g : Gate) : g.ports = qs g.arity := by cases g <;> rfl

/-- Single-qubit gates. -/
def IsQubit (g : Gate) : Prop := g.ports = [2]

instance (g : Gate) : Decidable g.IsQubit := inferInstanceAs (Decidable (_ = _))

/-- The OpenQASM / printing name. -/
def name : Gate → String
  | x => "x" | y => "y" | z => "z" | h => "h" | s => "s" | sdg => "sdg" | t => "t"
  | tdg => "tdg" | cx => "cx" | cz => "cz" | swap => "swap" | ccx => "ccx"

end Gate

end Qif
