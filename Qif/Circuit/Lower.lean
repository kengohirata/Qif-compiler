import Qif.Circuit

/-!
# Flat lowering: structured circuits to multi-controlled qubit gates

`lower c` turns a structured circuit `c : Circuit xs ys` (all wires of power-of-two dimension)
into a `FlatCircuit`: a list of multi-controlled qubit gates on `n` physical qubits
(`xs.prod = 2ⁿ`), together with the physical qubits that carry the input and the output wires.
See `docs/architecture-plan.md` §6.5.

* A wire of dimension `2ᵏ` is `k` qubits, most significant bit first (big-endian, matching
  `Basis.flat`); a wire of dimension `1` has no qubit.  Any other dimension, and the qudit shift
  `Gate.xd`, is reported as an error.
* `id`, `regroup` and `bswap` emit **no gate**: they only relabel qubits (`regroup` keeps the
  big-endian flat index, hence the bit string; `bswap` exchanges two blocks of qubits).
* `comp` concatenates; `par` lowers its two halves on disjoint qubits.
* `adjoint` runs the lowering *backwards* (as `Sim.run c true` does): every gate becomes its
  `Gate.adj` and the order is reversed.
* `mux a₀ a₁` (control = the last wire, qubit `q`) emits arm 0 with an extra negative control on
  `q` and arm 1 with an extra positive control on `q`.  Relabellings inside an arm cost nothing,
  but the two arms may end in different layouts `o₀ ≠ o₁` of the same qubits.  Arm 0 is then
  followed by `fixup o₀ o₁`: SWAPs, **also controlled negatively on `q`**, that move arm 0's
  result into the layout `o₁`.  So a permutation inside a controlled arm is always a controlled
  permutation.

The lowering is total (`Except`, structural recursion).  Its correctness theorem is
`Qif.lower_denote` / `Qif.lower_run` in `QifProof/Circuit/Lower.lean` (T5 of the flat backend):
the flat semantics equals `Circuit.denote c` up to the qubit relabelling.
-/

namespace Qif

/-- The qubit gates: the fragment of `Gate` without the qudit shift `xd`. -/
inductive QGate where
  | x | y | z | h | s | sdg | t | tdg
  | cx | cz | swap
  | ccx
  deriving DecidableEq, Repr, Inhabited

namespace QGate

/-- The structured gate. -/
def toGate : QGate → Gate
  | x => .x
  | y => .y
  | z => .z
  | h => .h
  | s => .s
  | sdg => .sdg
  | t => .t
  | tdg => .tdg
  | cx => .cx
  | cz => .cz
  | swap => .swap
  | ccx => .ccx

/-- Number of qubits the gate acts on. -/
def arity : QGate → Nat
  | x | y | z | h | s | sdg | t | tdg => 1
  | cx | cz | swap => 2
  | ccx => 3

/-- The inverse gate (`S ↔ S†`, `T ↔ T†`, the others are involutions). -/
def adj : QGate → QGate
  | s => sdg
  | sdg => s
  | t => tdg
  | tdg => t
  | g => g

/-- The qubit gate of a structured gate, if any. -/
def ofGate? : Gate → Option QGate
  | .x => some x
  | .y => some y
  | .z => some z
  | .h => some h
  | .s => some s
  | .sdg => some sdg
  | .t => some t
  | .tdg => some tdg
  | .cx => some cx
  | .cz => some cz
  | .swap => some swap
  | .ccx => some ccx
  | .xd _ _ => none

/-- The OpenQASM (`stdgates.inc` / `qelib1.inc`) name. -/
def name : QGate → String
  | x => "x"
  | y => "y"
  | z => "z"
  | h => "h"
  | s => "s"
  | sdg => "sdg"
  | t => "t"
  | tdg => "tdg"
  | cx => "cx"
  | cz => "cz"
  | swap => "swap"
  | ccx => "ccx"

theorem toGate_ports (g : QGate) : g.toGate.ports = List.replicate g.arity 2 := by
  cases g <;> rfl

theorem toGate_adj (g : QGate) : g.adj.toGate = g.toGate.adj := by
  cases g <;> rfl

theorem arity_adj (g : QGate) : g.adj.arity = g.arity := by
  cases g <;> rfl

theorem toGate_ofGate? {g : Gate} {q : QGate} (h : ofGate? g = some q) : q.toGate = g := by
  cases g <;> simp [ofGate?] at h <;> subst h <;> rfl

end QGate

/-- A multi-controlled qubit gate on physical qubits. -/
structure FlatGate where
  gate : QGate
  /-- Controls `(qubit, polarity)`: `true` = active on `|1⟩`, `false` = active on `|0⟩`. -/
  ctrls : List (Nat × Bool)
  /-- Target qubits, in the order of the gate's wires (`cx [c, t]`, `ccx [c₁, c₂, t]`). -/
  targets : List Nat
  deriving DecidableEq, Repr, Inhabited

namespace FlatGate

/-- Add one more control (outermost first). -/
def addCtrl (q : Nat) (p : Bool) (g : FlatGate) : FlatGate :=
  { g with ctrls := (q, p) :: g.ctrls }

/-- An uncontrolled SWAP. -/
def swapGate (a b : Nat) : FlatGate := ⟨.swap, [], [a, b]⟩

/-- All qubits a gate touches: controls, then targets. -/
def support (g : FlatGate) : List Nat := g.ctrls.map Prod.fst ++ g.targets

/-- Human-readable form, e.g. `ctrl(q3) negctrl(q5) cx q1 q2`. -/
def toString (g : FlatGate) : String :=
  let cs := g.ctrls.map fun (q, p) => (if p then "ctrl(q" else "negctrl(q") ++ s!"{q}) "
  String.join cs ++ g.gate.name ++ String.join (g.targets.map fun q => s!" q{q}")

instance : ToString FlatGate := ⟨FlatGate.toString⟩

end FlatGate

/-- A flat circuit on `nQubits` physical qubits `0 … nQubits-1`. -/
structure FlatCircuit where
  nQubits : Nat
  /-- The gates, in execution order. -/
  gates : List FlatGate
  /-- Physical qubits of the input wires, big-endian bit order (always `0 … n-1`). -/
  inputs : List Nat
  /-- Physical qubits of the output wires, big-endian bit order (a permutation of `inputs`). -/
  outputs : List Nat
  /-- Dimensions of the input wires. -/
  inDims : Ports
  /-- Dimensions of the output wires. -/
  outDims : Ports
  deriving DecidableEq, Repr

/-! ## Bit counts -/

/-- `some k` iff `d = 2ᵏ` (bounded search, kernel-friendly). -/
def log2Exact (d : Nat) : Option Nat := go d 0
where
  /-- Try exponents `k, k+1, …` with `fuel` attempts. -/
  go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, k => if 2 ^ k = d then some k else if d < 2 ^ k then none else go fuel (k + 1)

theorem log2Exact.go_spec (d : Nat) : ∀ (fuel k m : Nat), go d fuel k = some m → 2 ^ m = d
  | 0, _, _, h => by simp [go] at h
  | fuel + 1, k, m, h => by
    simp only [go] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; assumption
    · split at h
      · simp at h
      · exact go_spec d fuel (k + 1) m h

theorem log2Exact_spec {d k : Nat} (h : log2Exact d = some k) : 2 ^ k = d :=
  log2Exact.go_spec d d 0 k h

/-- Number of qubits of one wire. -/
def wireBits (d : Nat) : Except String Nat :=
  match log2Exact d with
  | some k => .ok k
  | none => .error s!"lower: a wire of dimension {d} is not a power of two; only qubit \
      registers (dimension 2^k) can be emitted as qubits (programs over other qudits can be \
      simulated exactly with `Qif.Sim`)"

/-- Number of qubits of a wire list. -/
def portBits : Ports → Except String Nat
  | [] => .ok 0
  | d :: ds =>
    match wireBits d, portBits ds with
    | .ok k, .ok m => .ok (k + m)
    | .error e, _ => .error e
    | _, .error e => .error e

theorem wireBits_spec {d k : Nat} (h : wireBits d = .ok k) : d = 2 ^ k := by
  unfold wireBits at h
  split at h
  · rename_i k' hk
    cases h
    exact (log2Exact_spec hk).symm
  · cases h

theorem portBits_spec : ∀ {xs : Ports} {k : Nat}, portBits xs = .ok k → xs.prod = 2 ^ k
  | [], k, h => by
    simp only [portBits, Except.ok.injEq] at h; subst h; rfl
  | d :: ds, k, h => by
    simp only [portBits] at h
    split at h
    · rename_i k₁ k₂ h₁ h₂
      cases h
      rw [List.prod_cons, wireBits_spec h₁, portBits_spec h₂, Nat.pow_add]
    · cases h
    · cases h

/-! ## Restoring a common layout after a `mux` -/

/-- The transposition of two qubit labels. -/
def swapNat (a b i : Nat) : Nat := if i = a then b else if i = b then a else i

/-- SWAPs that move data laid out on `cur` into the layout `tgt` (both orderings of the same
qubits): position by position, swap the qubit holding the next datum into place. -/
def fixup : List Nat → List Nat → List FlatGate
  | c :: cs, t :: ts =>
    if c = t then fixup cs ts
    else FlatGate.swapGate c t :: fixup (cs.map (swapNat c t)) ts
  | _, _ => []

/-! ## The lowering -/

/-- Lower `c` (or `c†` when `adj`) starting from the physical layout `L` of its input wires
(of `xs`, or of `ys` when `adj`).  Returns the gates and the layout of the output wires. -/
def lowerAux : {xs ys : Ports} → Circuit xs ys → Bool → List Nat →
    Except String (List FlatGate × List Nat)
  | _, _, .id _, _, L => .ok ([], L)
  | _, _, .gate g, adj, L =>
    match QGate.ofGate? g with
    | none => .error s!"lower: the qudit gate {repr g} has no qubit lowering (only qubit \
        gates can be emitted; programs over qudits can be simulated exactly with `Qif.Sim`)"
    | some q =>
      if L.length = q.arity then .ok ([⟨if adj then q.adj else q, [], L⟩], L)
      else .error "lower: internal error (gate arity does not match its wires)"
  | _, _, .bswap xs ys, adj, L =>
    match portBits (if adj then ys else xs) with
    | .error e => .error e
    | .ok k =>
      if k ≤ L.length then .ok ([], L.drop k ++ L.take k)
      else .error "lower: internal error (block swap wider than its wires)"
  | _, _, .regroup .., _, L => .ok ([], L)
  | _, _, .comp c₁ c₂, adj, L =>
    if adj then
      match lowerAux c₂ true L with
      | .error e => .error e
      | .ok (g₂, M) =>
        match lowerAux c₁ true M with
        | .error e => .error e
        | .ok (g₁, O) => .ok (g₂ ++ g₁, O)
    else
      match lowerAux c₁ false L with
      | .error e => .error e
      | .ok (g₁, M) =>
        match lowerAux c₂ false M with
        | .error e => .error e
        | .ok (g₂, O) => .ok (g₁ ++ g₂, O)
  | _, _, .par (xs := xs) (ys := ys) c₁ c₂, adj, L =>
    match portBits (if adj then ys else xs) with
    | .error e => .error e
    | .ok k =>
      if k ≤ L.length then
        match lowerAux c₁ adj (L.take k) with
        | .error e => .error e
        | .ok (g₁, A) =>
          match lowerAux c₂ adj (L.drop k) with
          | .error e => .error e
          | .ok (g₂, B) => .ok (g₁ ++ g₂, A ++ B)
      else .error "lower: internal error (parallel block wider than its wires)"
  | _, _, .mux c₀ c₁, adj, L =>
    match L.getLast? with
    | none => .error "lower: internal error (mux without a control qubit)"
    | some q =>
      match lowerAux c₀ adj L.dropLast with
      | .error e => .error e
      | .ok (g₀, o₀) =>
        match lowerAux c₁ adj L.dropLast with
        | .error e => .error e
        | .ok (g₁, o₁) =>
          .ok ((g₀ ++ fixup o₀ o₁).map (FlatGate.addCtrl q false) ++
            g₁.map (FlatGate.addCtrl q true), o₁ ++ [q])
  | _, _, .adjoint c, adj, L => lowerAux c (!adj) L

/-- **Flat lowering.** The input wires are laid out on the qubits `0 … n-1` in big-endian order;
the output layout is whatever the free relabellings produced. -/
def lower {xs ys : Ports} (c : Circuit xs ys) : Except String FlatCircuit :=
  match portBits xs with
  | .error e => .error e
  | .ok n =>
    match portBits ys with
    | .error e => .error e
    | .ok _ =>
      match lowerAux c false (List.range n) with
      | .error e => .error e
      | .ok (gs, out) =>
        .ok { nQubits := n, gates := gs, inputs := List.range n, outputs := out,
              inDims := xs, outDims := ys }

/-- `true` iff both circuits lower successfully to the **same** flat circuit.  By
`Qif.denote_eq_of_sameLowering` (`QifProof/Circuit/Lower.lean`) this certifies that the two
circuits have equal matrices over every scalar type. -/
def sameLowering {xs ys : Ports} (c₁ c₂ : Circuit xs ys) : Bool :=
  match lower c₁, lower c₂ with
  | .ok f₁, .ok f₂ => decide (f₁ = f₂)
  | _, _ => false

/-! ## Statistics and printing -/

namespace FlatCircuit

/-- Number of gates. -/
def gateCount (f : FlatCircuit) : Nat := f.gates.length

/-- The largest number of controls on one gate. -/
def maxCtrls (f : FlatCircuit) : Nat := f.gates.foldl (fun m g => max m g.ctrls.length) 0

/-- `(k, number of gates with exactly k controls)`, for `k = 0 … maxCtrls`. -/
def ctrlHistogram (f : FlatCircuit) : List (Nat × Nat) :=
  (List.range (f.maxCtrls + 1)).map fun k => (k, (f.gates.filter (·.ctrls.length == k)).length)

/-- Number of SWAP gates (including controlled ones). -/
def swapCount (f : FlatCircuit) : Nat := (f.gates.filter (·.gate == .swap)).length

/-- Split a qubit list into the chunks of the given sizes. -/
def chunks : List Nat → List Nat → List (List Nat)
  | [], _ => []
  | k :: ks, qs => qs.take k :: chunks ks (qs.drop k)

/-- Qubits of each wire of a wire list (dimension `2ᵏ` ↦ `k` qubits). -/
def wires (dims : Ports) (qs : List Nat) : List (List Nat) :=
  chunks (dims.map fun d => (log2Exact d).getD 0) qs

/-- Qubits of each input wire. -/
def inputWires (f : FlatCircuit) : List (List Nat) := wires f.inDims f.inputs

/-- Qubits of each output wire. -/
def outputWires (f : FlatCircuit) : List (List Nat) := wires f.outDims f.outputs

/-- One-line summary. -/
def summary (f : FlatCircuit) : String :=
  s!"{f.nQubits} qubits, {f.gateCount} gates ({f.swapCount} swaps), at most {f.maxCtrls} \
    control(s) per gate"

/-- Multi-line listing (`--emit flat`). -/
def toString (f : FlatCircuit) : String :=
  let header := s!"flat circuit: {f.summary}\ninputs  {f.inputs}\noutputs {f.outputs}"
  String.intercalate "\n" (header :: f.gates.map FlatGate.toString)

instance : ToString FlatCircuit := ⟨FlatCircuit.toString⟩

end FlatCircuit

end Qif
