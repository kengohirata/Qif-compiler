/-!
# Primitive gates (executable, symbolic)

Gates are symbolic here; their matrices live on the proof side
(`QifProof/Circuit/Gate.lean`).  See `docs/architecture-plan.md` §6.1.
-/

namespace Qif

/-- A wire list. Each entry is a wire dimension. Basis states are big-endian. -/
abbrev Ports := List Nat

/-- Primitive gates. `xd d k` is the qudit shift `|i⟩ ↦ |i + k mod d⟩` on one `d`-level wire. -/
inductive Gate where
  | x | y | z | h | s | sdg | t | tdg
  | cx | cz | swap
  | ccx
  | xd (d : Nat) (k : Fin d)
  deriving DecidableEq, Repr

namespace Gate

/-- The wires a gate acts on (inputs = outputs). Reducible, so that instance resolution sees
`Gate.ports .x` as `[2]`. -/
@[reducible] def ports : Gate → Ports
  | x | y | z | h | s | sdg | t | tdg => [2]
  | cx | cz | swap => [2, 2]
  | ccx => [2, 2, 2]
  | xd d _ => [d]

/-- The inverse gate: `S ↔ S†`, `T ↔ T†`, `Xd k ↦ Xd (−k)`; the others are involutions. -/
def adj : Gate → Gate
  | s => sdg
  | sdg => s
  | t => tdg
  | tdg => t
  | xd d k => xd d (-k)
  | g => g

@[simp] theorem ports_adj (g : Gate) : g.adj.ports = g.ports := by
  cases g <;> rfl

@[simp] theorem adj_adj (g : Gate) : g.adj.adj = g := by
  cases g with
  | xd d k =>
    have : NeZero d := ⟨by have := k.pos; omega⟩
    simp only [adj, xd.injEq, heq_eq_eq, true_and]
    grind
  | _ => rfl

/-- Single-qubit gates. -/
def IsQubit (g : Gate) : Prop := g.ports = [2]

instance (g : Gate) : Decidable g.IsQubit := inferInstanceAs (Decidable (_ = _))

end Gate

end Qif
