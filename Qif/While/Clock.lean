import Qif.While.Template

/-!
# Unfolding and the SWAP clock (`docs/operational-semantics.tex` §5, `docs/manual.md` §5)

**Lists `L_n`.**  A list is a sequence of instructions: a data gate `G^g` (a flat gate whose
controls include its guard `g`) or a wait `wait_j^g`, where `j ≥ 1` is the **physical site**
(it owns the position bit `p_j`) and `g` the guard.  A wait may carry a suspended call
(a *frontier*): the **logical address** `a` (the word of slot numbers from the root, which owns
an environment block), the template to insert and the data qubits of the slot.

* `L_0` is the root, with every slot gate replaced by a frontier wait (fresh sites in list
  order).
* `L_{n+1} = extend L_n` performs the rewrite (5) once at every current frontier, in list
  order: `wait_j^g{a} ↦ wait_j^g · guard_g(body(a))`.  The body is the compiled template on the
  slot's data qubits and on the environment block of `a`; its own slots become new frontier
  waits (addresses `a ++ [i]`, fresh sites).  One new environment block is allocated per
  logical address of the frontier, in lexicographic address order: all physical copies of one
  logical call share it.  Existing instructions and sites are never changed or renumbered, and
  a frontier inserted by this pass is not expanded by it.

**The sweep (8).**  The round-`r` circuit visits `L_r` once: a data gate `G^g` becomes `G`
controlled on `p_0 = 1` and `g`, and `wait_j^g` becomes `SWAP(p_0, p_j)` controlled on `g`
only.  After the sweep the controller measures `p_0` (`Qif/While/Sim.lean`,
`Qif/While/Emit.lean`).  On the flat qubit numbering used by `sweep`, data qubit `q` is `2q`
and position bit `p_j` is `2j + 1`, so the numbering never changes when later rounds allocate
more qubits.
-/

namespace Qif

namespace While

/-- A suspended call of a frontier wait. -/
structure Frontier where
  /-- Logical address: slot numbers from the root (depth = length). -/
  addr : List Nat
  /-- Template to insert. -/
  tpl : Nat
  /-- Data qubits of the slot (big-endian state register). -/
  data : List Nat
  deriving DecidableEq, Repr

/-- An instruction of a list `L_n`. -/
inductive CInstr where
  /-- A data gate (its controls are the guard and the gate's own controls). -/
  | gate (g : FlatGate)
  /-- `wait_j^g`, with its suspended call while it is a frontier. -/
  | wait (site : Nat) (guard : List (Nat × Bool)) (front : Option Frontier)
  deriving DecidableEq, Repr

namespace CInstr

/-- The site of a wait. -/
def site? : CInstr → Option Nat
  | .wait j _ _ => some j
  | .gate _ => none

/-- The suspended call of a frontier wait. -/
def front? : CInstr → Option Frontier
  | .wait _ _ f => f
  | .gate _ => none

/-- The guard (controls) of an instruction. -/
def ctrls : CInstr → List (Nat × Bool)
  | .gate g => g.ctrls
  | .wait _ g _ => g

end CInstr

/-- An environment block of one logical address. -/
structure Block where
  addr : List Nat
  tpl : Nat
  /-- First physical qubit. -/
  base : Nat
  /-- Number of qubits (`nIn + z` of the template). -/
  size : Nat
  /-- The qubits prepared in `|1⟩` (the template's `α`s). -/
  alphas : List Nat
  /-- The round in which the block is first used (= the depth of the address). -/
  round : Nat
  deriving DecidableEq, Repr

/-- The list `L_n` with its layout. -/
structure ClockList where
  instrs : List CInstr
  /-- Data qubits allocated (`0 … nQ-1`). -/
  nQ : Nat
  /-- Wait sites allocated (`p_1 … p_nSites`; `p_0` is the running bit). -/
  nSites : Nat
  /-- Environment blocks, in allocation order. -/
  blocks : List Block
  /-- `n`. -/
  depth : Nat
  deriving Repr

/-! ## Emitting a compiled template as instructions -/

/-- The instructions of a compiled gate list under the qubit map `qmap` and the guard `guard`,
with the slots as frontier waits (addresses `addr ++ [i]`) numbered from `site`.  Returns the
instructions and the next free site. -/
def emitGates (qmap : Nat → Nat) (guard : List (Nat × Bool)) (addr : List Nat)
    (children : List (Nat × Nat)) : List FlatGate → Nat → List CInstr × Nat
  | [], s => ([], s)
  | g :: gs, s =>
    let cs := guard ++ g.ctrls.map fun c => (qmap c.1, c.2)
    let ts := g.targets.map qmap
    match g.gate with
    | .call i _ =>
      let r := emitGates qmap guard addr children gs (s + 1)
      (.wait s cs (some ⟨addr ++ [i], (children.lookup i).getD 0, ts⟩) :: r.1, r.2)
    | q =>
      let r := emitGates qmap guard addr children gs s
      (.gate ⟨q, cs, ts⟩ :: r.1, r.2)

/-- `L_0`: the root with its slots as frontier waits (sites from `1`). -/
def initial (w : WProgram) : ClockList :=
  let r := emitGates id [] [] w.root.children w.root.flat.gates 1
  ⟨r.1, w.root.nQ, r.2 - 1, [], 0⟩

/-! ## Extension (5) -/

/-- Lexicographic order on addresses. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x < y || (x == y && lexLt xs ys)

/-- Insert into a lexicographically sorted list of addresses without duplicates. -/
def insertAddr (a : List Nat × Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => [a]
  | b :: bs =>
    if a.1 == b.1 then b :: bs
    else if lexLt a.1 b.1 then a :: b :: bs
    else b :: insertAddr a bs

/-- The frontier calls of a list, in list order. -/
def frontiers (is : List CInstr) : List Frontier := is.filterMap CInstr.front?

/-- The distinct addresses of the frontier (with their templates), in lexicographic order. -/
def frontierAddrs (is : List CInstr) : List (List Nat × Nat) :=
  (frontiers is).foldl (fun acc f => insertAddr (f.addr, f.tpl) acc) []

/-- Allocate one environment block per address, consecutively from qubit `nQ`. -/
def allocate (codes : List TCode) (round : Nat) : List (List Nat × Nat) → Nat → List Block × Nat
  | [], n => ([], n)
  | (a, t) :: as, n =>
    let c := codes[t]?
    let size := (c.map TCode.envSize).getD 0
    let alphas := (List.range ((c.map (·.nIn)).getD 0)).map (n + ·)
    let r := allocate codes round as (n + size)
    (⟨a, t, n, size, alphas, round⟩ :: r.1, r.2)

/-- Local qubit `q` of an instance of template `c` with data qubits `data` and environment block
at `base`: `α`s, then the state, then the zero inputs. -/
def instQubit (c : TCode) (data : List Nat) (base : Nat) (q : Nat) : Nat :=
  if q < c.nIn then base + q
  else if q < c.nIn + c.w then data.getD (q - c.nIn) 0
  else base + (q - c.w)

/-- The rewrite (5) at every frontier of the list, in list order, with fresh sites from `s`. -/
def rewrite (codes : List TCode) (blocks : List Block) : List CInstr → Nat → List CInstr × Nat
  | [], s => ([], s)
  | .wait j g (some f) :: is, s =>
    match codes[f.tpl]?, blocks.find? (·.addr == f.addr) with
    | some c, some b =>
      let body := emitGates (instQubit c f.data b.base) g f.addr c.children c.gates s
      let r := rewrite codes blocks is body.2
      (.wait j g none :: body.1 ++ r.1, r.2)
    | _, _ =>
      let r := rewrite codes blocks is s
      (.wait j g (some f) :: r.1, r.2)
  | i :: is, s =>
    let r := rewrite codes blocks is s
    (i :: r.1, r.2)

/-- `L_{n+1}` from `L_n`. -/
def extend (w : WProgram) (L : ClockList) : ClockList :=
  let addrs := frontierAddrs L.instrs
  let (bs, nQ') := allocate w.codes (L.depth + 1) addrs L.nQ
  let blocks := L.blocks ++ bs
  let r := rewrite w.codes blocks L.instrs (L.nSites + 1)
  ⟨r.1, nQ', r.2 - 1, blocks, L.depth + 1⟩

/-- `L_n`. -/
def unfold (w : WProgram) : Nat → ClockList
  | 0 => initial w
  | n + 1 => extend w (unfold w n)

/-- `[L_0, …, L_R]`. -/
def lists (w : WProgram) (R : Nat) : List ClockList :=
  (List.range (R + 1)).map (unfold w)

/-! ## The sweep (8) on a fixed flat numbering -/

/-- Data qubit `q` on the flat numbering of sweeps. -/
def dq (q : Nat) : Nat := 2 * q

/-- Position bit `p_j` on the flat numbering of sweeps. -/
def pq (j : Nat) : Nat := 2 * j + 1

/-- The sweep circuit of one instruction (rule (8)). -/
def CInstr.sweepGate : CInstr → FlatGate
  | .gate g => ⟨g.gate, (pq 0, true) :: g.ctrls.map (fun c => (dq c.1, c.2)), g.targets.map dq⟩
  | .wait j g _ => ⟨.swap, g.map (fun c => (dq c.1, c.2)), [pq 0, pq j]⟩

/-- The round circuit of a list: one sweep. -/
def sweep (L : ClockList) : List FlatGate := L.instrs.map CInstr.sweepGate

/-! ## Statistics -/

namespace ClockList

/-- Number of data gates. -/
def gateCount (L : ClockList) : Nat := (L.instrs.filter fun | .gate _ => true | _ => false).length

/-- Number of waits. -/
def waitCount (L : ClockList) : Nat := (L.instrs.filter fun | .wait .. => true | _ => false).length

/-- Number of frontier waits. -/
def frontierCount (L : ClockList) : Nat := (frontiers L.instrs).length

/-- The wait sites, in list order. -/
def sites (L : ClockList) : List Nat := L.instrs.filterMap CInstr.site?

/-- The data qubits prepared in `|1⟩` by the environment blocks of round `r`. -/
def newAlphas (L : ClockList) (r : Nat) : List Nat :=
  (L.blocks.filter (·.round == r)).flatMap (·.alphas)

end ClockList

end While

end Qif
