import Qif.Compiler
import Qif.Circuit.Lower

/-!
# OpenQASM emission and wire roles (trusted printing, no proof)

Printers from a `FlatCircuit` (the verified flat lowering, `Qif.lower_denote_eq`) to OpenQASM and
to an annotated flat listing.  This module is part of the trusted base: it only prints, and its
output is not verified.

* `emitQasm3` (`OPENQASM 3.0`, `stdgates.inc`): every flat gate is printed as one statement with
  `ctrl @` / `negctrl @` modifiers, so it never fails.  The program wires also get named aliases
  (`let prog_in_c = q[6];`, `let prog_out_ret_1 = q[6];`) for preparing inputs and reading results.
* `emitQasm2` (`OPENQASM 2.0`, `qelib1.inc`): controlled gates are decomposed **exactly** into the
  `qelib1.inc` gate set (`cx cy cz ch ccx cu1 ry`, plus `x` conjugation for negative controls;
  a triply controlled X uses one clean ancilla `anc[0]`, declared only when needed).  Supported:
  every gate with no control; `x y z h s sdg t tdg cx cz swap ccx` with one control;
  `x y z h s sdg t tdg cx cz swap` with two controls; `x z` with three controls.  Any other gate
  is reported as an error suggesting `--emit qasm3`.
* `emitFlat`: the assembly-like flat listing (`--emit flat`), with the role of every qubit.

## Wire roles

The layout annotation (`annot`) follows the wire order of a compiled program:

* inputs  `Γ♯⁺ ++ α₁ … α_nIn ++ a♯⁻ ++ z₀ … z_{p-1}`,
* outputs `Γ♯⁻ ++ ζ₁ … ζ_nOut ++ a♯⁺`.

Every wire has one of four roles:

* `prog`: a program wire (a context variable `x0, x1, …`, a parameter of `main` (named after the
  source when known, else `arg` / `arg.j`), or the result `ret` / `ret.j`).  The user prepares the
  input state on the program inputs and reads the result from the program outputs.
* `alpha`: an environment input, prepared in `|1⟩` (`reset; x`).
* `zeta`: an environment sink, discarded at the end (traced out); never measured or checked.
* `zero`: a preparation qubit `z_k`, prepared in `|0⟩` (`reset`).  These are the zero inputs of
  the register injections (constant kets); the circuit consumes them (they become program or
  sink outputs), so there is no work register to return and no closure ancilla.  The circuit
  meets its specification when they start in `|0⟩` (the verified machine adequacy).

The qubits of a multi-qubit wire are big-endian (most significant first).
-/

namespace Qif

namespace Qasm

/-- The role of a wire of the compiled circuit. -/
inductive Role where
  /-- A program port (context variable, parameter of `main`, or result). -/
  | program
  /-- An environment input `α` (prepared in `|1⟩`). -/
  | envIn
  /-- An environment sink `ζ` (discarded, traced out). -/
  | envOut
  /-- A zero-initialised preparation qubit (consumed by the circuit). -/
  | zero
  deriving DecidableEq, Repr, Inhabited

/-- The short tag of a role (`prog`, `alpha`, `zeta`, `zero`). -/
def Role.tag : Role → String
  | .program => "prog"
  | .envIn => "alpha"
  | .envOut => "zeta"
  | .zero => "zero"

/-- Description of the role of an input wire. -/
def Role.describeIn : Role → String
  | .program => "prog input"
  | .envIn => "alpha: environment input, prepared in |1>"
  | .envOut => "zeta"
  | .zero => "zero: preparation qubit, initialized to |0> (consumed by the circuit)"

/-- Description of the role of an output wire. -/
def Role.describeOut : Role → String
  | .program => "prog output"
  | .envIn => "alpha"
  | .envOut => "zeta: environment sink, discarded (traced out), never measured"
  | .zero => "zero"

/-- One wire of the compiled circuit and its physical qubits (big-endian). -/
structure WireInfo where
  role : Role
  label : String
  qubits : List Nat
  deriving Repr, Inhabited

/-- The layout annotation of a flat circuit: input and output wires in order. -/
structure Annot where
  inputs : List WireInfo
  outputs : List WireInfo
  deriving Repr, Inhabited

/-- Labels for the ports of one value: `base` for a single port, `base.j` otherwise. -/
def portLabels (base : String) (ps : Ports) : List String :=
  match ps with
  | [_] => [base]
  | _ => (List.range ps.length).map fun j => s!"{base}.{j}"

/-- Program labels for the ports of the context variables `x0, x1, …`. -/
def ctxLabels (pos : Bool) : Nat → Ctx → List (Role × String)
  | _, [] => []
  | i, a :: Γ => (portLabels s!"x{i}" (a.ports pos)).map (Role.program, ·) ++
      ctxLabels pos (i + 1) Γ

/-- Labels of the `a♯⁻` ports (the parameters of `main` when `a` is a function type): `names[j]`
when given (source-level parameter names), else `arg` / `arg.j`. -/
def argLabels (a : Ty) (names : List String) : List String :=
  (portLabels "arg" (a.eraseBit.ports false)).zipIdx.map fun (l, j) => names.getD j l

/-- Roles of the input wires `Γ♯⁺ ++ α ++ a♯⁻ ++ z`; `names` are optional labels of the
`a♯⁻` ports (see `argLabels`). -/
def inRoles (art : CompiledProgram Γ a) (names : List String := []) : List (Role × String) :=
  ctxLabels true 0 (Γ.map Ty.eraseBit) ++
    (List.range art.nIn).map (fun k => (Role.envIn, s!"alpha{k}")) ++
    (argLabels a names).map (Role.program, ·) ++
    (List.range art.compiled.z).map (fun k => (Role.zero, s!"z{k}"))

/-- Roles of the output wires `Γ♯⁻ ++ ζ ++ a♯⁺`. -/
def outRoles (art : CompiledProgram Γ a) : List (Role × String) :=
  ctxLabels false 0 (Γ.map Ty.eraseBit) ++
    (List.range art.nOut).map (fun k => (Role.envOut, s!"zeta{k}")) ++
    (portLabels "ret" (a.eraseBit.ports true)).map (Role.program, ·)

/-- Attach the qubits of each wire to its role (extra wires, which do not occur for a lowered
compiled program, are labelled `wire`). -/
def attach : List (Role × String) → List (List Nat) → List WireInfo
  | (r, l) :: rs, q :: qs => ⟨r, l, q⟩ :: attach rs qs
  | [], q :: qs => ⟨.program, "wire", q⟩ :: attach [] qs
  | _, [] => []

/-- **The layout annotation** of `f = lower art.compiled.circ`; `names` are optional labels of
the parameters of `main` (see `argLabels`). -/
def annot (art : CompiledProgram Γ a) (f : FlatCircuit) (names : List String := []) : Annot :=
  { inputs := attach (inRoles art names) f.inputWires,
    outputs := attach (outRoles art) f.outputWires }

/-- A plain annotation (every wire a program wire), for unannotated flat circuits. -/
def plainAnnot (f : FlatCircuit) : Annot :=
  { inputs := attach [] f.inputWires, outputs := attach [] f.outputWires }

/-! ## Per-qubit view of the annotation -/

/-- One physical qubit at the boundary of the circuit: the role of its wire and a per-qubit
label (`label` for a one-qubit wire, `label[j]` for qubit `j` of a wider wire). -/
structure QubitInfo where
  qubit : Nat
  role : Role
  label : String
  deriving Repr, Inhabited

/-- The qubits of one wire. -/
def WireInfo.qubitInfos (w : WireInfo) : List QubitInfo :=
  match w.qubits with
  | [q] => [⟨q, w.role, w.label⟩]
  | qs => qs.zipIdx.map fun (q, j) => ⟨q, w.role, s!"{w.label}[{j}]"⟩

/-- The input qubits, in wire order. -/
def Annot.inQubits (an : Annot) : List QubitInfo := an.inputs.flatMap WireInfo.qubitInfos

/-- The output qubits, in wire order. -/
def Annot.outQubits (an : Annot) : List QubitInfo := an.outputs.flatMap WireInfo.qubitInfos

/-- The boundary information of physical qubit `q`. -/
def lookupQubit (qs : List QubitInfo) (q : Nat) : Option QubitInfo := qs.find? (·.qubit == q)

/-! ## Printing helpers -/

/-- `q[i]`. -/
def qref (i : Nat) : String := s!"q[{i}]"

/-- `q[i], q[j], …`. -/
def qargs (qs : List Nat) : String := ", ".intercalate (qs.map qref)

/-- `qargs`, with a run of at least three consecutive ascending qubits written `q[i]..q[j]`
(used in comments only). -/
def qspan (qs : List Nat) : String :=
  match qs.head?, qs.getLast? with
  | some a, some b =>
    if 3 ≤ qs.length && qs == (List.range qs.length).map (a + ·) then s!"{qref a}..{qref b}"
    else qargs qs
  | _, _ => qargs qs

/-- Qubits of all wires with a given role. -/
def qubitsOf (ws : List WireInfo) (r : Role) : List Nat :=
  (ws.filter (·.role == r)).flatMap (·.qubits)

/-- Pad on the right with spaces to `n` characters. -/
def padRight (s : String) (n : Nat) : String := s.pushn ' ' (n - s.length)

/-- Pad on the left with spaces to `n` characters. -/
def padLeft (s : String) (n : Nat) : String := "".pushn ' ' (n - s.length) ++ s

/-- The largest length of a list of strings. -/
def maxLen (ss : List String) : Nat := ss.foldl (fun m s => max m s.length) 0

/-- The roles that own at least one qubit. -/
def rolesPresent (an : Annot) : List Role :=
  [Role.program, .envIn, .envOut, .zero].filter fun r =>
    !(qubitsOf an.inputs r).isEmpty || !(qubitsOf an.outputs r).isEmpty

/-- The role legend of the header (only the roles that own qubits); `aliases` mentions the
`prog_in_*` / `prog_out_*` aliases of the OpenQASM 3 output. -/
def roleLegend (an : Annot) (aliases : Bool) : List String :=
  let present := rolesPresent an
  let lines : Role → List String
    | .program =>
      ["//   prog   program wires: prepare the input state on the prog inputs and read the",
       "//          result from the prog outputs" ++
         (if aliases then " (aliases prog_in_* / prog_out_* below)." else ".")]
    | .envIn => ["//   alpha  environment inputs: prepared in |1> (reset, then x)."]
    | .envOut => ["//   zeta   environment sinks: discarded at the end (traced out); never measured."]
    | .zero =>
      ["//   zero   preparation qubits: initialized to |0> (reset) and consumed by the circuit",
       "//          (zero inputs of register injections; no work register, no closure ancilla)."]
  if present.isEmpty then [] else
    "// Wire roles (all qubits live in the register q; a multi-qubit wire is big-endian):" ::
      present.flatMap lines

/-- A layout table (`input = true`: input wires). -/
def layoutTable (input : Bool) (ws : List WireInfo) : List String :=
  let qs := ws.map fun w => if w.qubits.isEmpty then "(no qubit)" else qspan w.qubits
  let qW := maxLen qs
  let lW := maxLen (ws.map (·.label))
  (ws.zip qs).map fun (w, q) =>
    s!"//   {padRight q qW}  {padRight w.label lW}  " ++
      (if input then w.role.describeIn else w.role.describeOut)

/-- The common header comment: provenance, title lines, summary, roles and both layouts. -/
def header (f : FlatCircuit) (an : Annot) (title : List String) (aliases : Bool) : List String :=
  ["// Generated by qifc, the Qif compiler, from its verified flat lowering (Qif.lower_denote_eq)."] ++
  title.map ("// " ++ ·) ++
  [s!"// {f.summary}.", "//"] ++ roleLegend an aliases ++
  ["//", "// Input layout:"] ++ layoutTable true an.inputs ++
  ["// Output layout:"] ++ layoutTable false an.outputs

/-- State preparation: `α = |1⟩`, `z = |0⟩`, and where to prepare the program input
(`progRef` names a program wire). -/
def prep (an : Annot) (progRef : WireInfo → String) : List String :=
  let alphas := qubitsOf an.inputs .envIn
  let zeros := qubitsOf an.inputs .zero
  let progs := an.inputs.filter fun w => w.role == .program && !w.qubits.isEmpty
  (if alphas.isEmpty then [] else
    "" :: "// alpha: environment inputs, prepared in |1>." ::
      alphas.flatMap fun i => [s!"reset {qref i};", s!"x {qref i};"]) ++
  (if zeros.isEmpty then [] else
    "" :: "// zero: preparation qubits, initialized to |0> (consumed by the circuit)." ::
      zeros.map fun i => s!"reset {qref i};") ++
  (if progs.isEmpty then [] else
    ["", "// prog inputs: prepare the program input state here, on " ++
      ", ".intercalate (progs.map progRef) ++ "."])

/-- Closing comments: where the outputs are (`progRef` names a program wire). -/
def footer (an : Annot) (progRef : WireInfo → String) : List String :=
  let progs := an.outputs.filter (·.role == .program)
  let zetas := qubitsOf an.outputs .envOut
  ["", "// End of circuit."] ++
  (progs.map fun w => s!"// prog output {w.label}: " ++
      (if w.qubits.isEmpty then "(no qubit)" else progRef w)) ++
  (if zetas.isEmpty then [] else
    [s!"// zeta sinks {qspan zetas}: discarded (traced out); never measured or checked."])

/-! ## OpenQASM 3 -/

/-- An OpenQASM identifier from a label: ASCII letters, digits and `_` (anything else becomes
`_`). -/
def sanitize (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

/-- `n`, or `n_k` for the least `k` such that the name is not in `used`. -/
def uniqueName (used : List String) (n : String) : String :=
  if !used.contains n then n
  else ((List.range (used.length + 1)).map (fun k => s!"{n}_{k}")).find? (!used.contains ·)
    |>.getD n

/-- Make a list of names pairwise distinct (later duplicates get a suffix `_k`). -/
def uniquify (ns : List String) : List String :=
  ns.foldl (fun acc n => acc ++ [uniqueName acc n]) []

/-- An OpenQASM 3 qubit selector: `q[i]`, or the index set `q[{i, j, …}]`. -/
def selector (qs : List Nat) : String :=
  match qs with
  | [i] => qref i
  | _ => "q[{" ++ ", ".intercalate (qs.map toString) ++ "}]"

/-- The program wires that own qubits, paired with their OpenQASM 3 alias names
(`prog_in_<label>`, `prog_out_<label>`). -/
def progAliases (an : Annot) : List (WireInfo × String) × List (WireInfo × String) :=
  let ins := an.inputs.filter fun w => w.role == .program && !w.qubits.isEmpty
  let outs := an.outputs.filter fun w => w.role == .program && !w.qubits.isEmpty
  let names := uniquify (ins.map (fun w => "prog_in_" ++ sanitize w.label) ++
    outs.map (fun w => "prog_out_" ++ sanitize w.label))
  (ins.zip (names.take ins.length), outs.zip (names.drop ins.length))

/-- The alias of a program wire (with its qubits), if any. -/
def aliasRef (as : List (WireInfo × String)) (w : WireInfo) : String :=
  match as.find? (fun (v, _) => v.label == w.label && v.qubits == w.qubits) with
  | some (_, n) => s!"{n} = {qargs w.qubits}"
  | none => qargs w.qubits

/-- One flat gate with `ctrl @` / `negctrl @` modifiers (controls outermost first). -/
def gateLine3 (g : FlatGate) : String :=
  let mods := String.join (g.ctrls.map fun c => if c.2 then "ctrl @ " else "negctrl @ ")
  s!"{mods}{g.gate.name} {qargs (g.ctrls.map Prod.fst ++ g.targets)};"

/-- **OpenQASM 3** (`stdgates.inc`); never fails.  `title` lines are added to the header. -/
def emitQasm3 (f : FlatCircuit) (an : Annot) (title : List String := []) : String :=
  let (inA, outA) := progAliases an
  let decl := if f.nQubits = 0 then [] else ["", s!"qubit[{f.nQubits}] q;"]
  let aliases := if inA.isEmpty && outA.isEmpty then [] else
    "" :: "// Named views of the program wires (aliases of q; the gates below address q)." ::
      (inA ++ outA).map fun (w, n) => s!"let {n} = {selector w.qubits};"
  let hint := match outA with
    | (w, n) :: _ =>
      let ty := if w.qubits.length = 1 then "bit" else s!"bit[{w.qubits.length}]"
      [s!"// To sample the result, measure the prog outputs, e.g. `{ty} r = measure {n};`."]
    | [] => []
  "\n".intercalate (["OPENQASM 3.0;", "include \"stdgates.inc\";", ""] ++
    header f an title true ++ decl ++ aliases ++ prep an (aliasRef inA) ++
    ["", s!"// Gates ({f.gateCount}), in execution order:"] ++ f.gates.map gateLine3 ++
    footer an (aliasRef outA) ++ hint) ++ "\n"

/-! ## OpenQASM 2 -/

/-- `λ` of a phase gate `diag(1, e^{iλ})`. -/
def phase? : QGate → Option (String × String × String)
  | .s => some ("pi/2", "pi/4", "-pi/4")
  | .sdg => some ("-pi/2", "-pi/4", "pi/4")
  | .t => some ("pi/4", "pi/8", "-pi/8")
  | .tdg => some ("-pi/4", "-pi/8", "pi/8")
  | _ => none

/-- Two qubits. -/
def q2 (a b : Nat) : String := qargs [a, b]
/-- Three qubits. -/
def q3 (a b c : Nat) : String := qargs [a, b, c]

/-- The clean ancilla used by `c3x`. -/
def anc : String := "anc[0]"

/-- Triply controlled X through the clean ancilla `anc[0]` (exact; the ancilla starts and ends
in `|0⟩`): `anc ⊕= c₁c₂; t ⊕= c₃·anc; anc ⊕= c₁c₂`. -/
def c3x (c₁ c₂ c₃ t : Nat) : List String :=
  [s!"ccx {q2 c₁ c₂}, {anc};", s!"ccx {qref c₃}, {anc}, {qref t};", s!"ccx {q2 c₁ c₂}, {anc};"]

/-- Exact `qelib1.inc` statements for a gate with **positive** controls `cs` and targets `ts`;
the flag is `true` when the clean ancilla `anc[0]` is used. -/
def core2 (g : QGate) (cs ts : List Nat) : Option (List String × Bool) :=
  match cs, g, ts with
  -- uncontrolled
  | [], .swap, [a, b] => some ([s!"cx {q2 a b};", s!"cx {q2 b a};", s!"cx {q2 a b};"], false)
  | [], g, ts => some ([s!"{g.name} {qargs ts};"], false)
  -- one control
  | [c], .x, [t] => some ([s!"cx {q2 c t};"], false)
  | [c], .y, [t] => some ([s!"cy {q2 c t};"], false)
  | [c], .z, [t] => some ([s!"cz {q2 c t};"], false)
  | [c], .h, [t] => some ([s!"ch {q2 c t};"], false)
  | [c], .cx, [a, b] => some ([s!"ccx {q3 c a b};"], false)
  | [c], .cz, [a, b] => some ([s!"h {qref b};", s!"ccx {q3 c a b};", s!"h {qref b};"], false)
  | [c], .swap, [a, b] =>
    some ([s!"cx {q2 b a};", s!"ccx {q3 c a b};", s!"cx {q2 b a};"], false)
  | [c], .ccx, [a, b, t] => some (c3x c a b t, true)
  | [c], g, [t] => (phase? g).map fun (l, _, _) => ([s!"cu1({l}) {q2 c t};"], false)
  -- two controls
  | [c₁, c₂], .x, [t] => some ([s!"ccx {q3 c₁ c₂ t};"], false)
  | [c₁, c₂], .z, [t] => some ([s!"h {qref t};", s!"ccx {q3 c₁ c₂ t};", s!"h {qref t};"], false)
  | [c₁, c₂], .y, [t] =>
    some ([s!"sdg {qref t};", s!"ccx {q3 c₁ c₂ t};", s!"s {qref t};"], false)
  | [c₁, c₂], .h, [t] =>
    some ([s!"ry(pi/4) {qref t};", s!"ccx {q3 c₁ c₂ t};", s!"ry(-pi/4) {qref t};"], false)
  | [c₁, c₂], .cx, [a, b] => some (c3x c₁ c₂ a b, true)
  | [c₁, c₂], .cz, [a, b] => some ([s!"h {qref b};"] ++ c3x c₁ c₂ a b ++ [s!"h {qref b};"], true)
  | [c₁, c₂], .swap, [a, b] =>
    some ([s!"cx {q2 b a};"] ++ c3x c₁ c₂ a b ++ [s!"cx {q2 b a};"], true)
  | [c₁, c₂], g, [t] => (phase? g).map fun (_, h, mh) =>
    ([s!"cu1({h}) {q2 c₂ t};", s!"cx {q2 c₁ c₂};", s!"cu1({mh}) {q2 c₂ t};",
      s!"cx {q2 c₁ c₂};", s!"cu1({h}) {q2 c₁ t};"], false)
  -- three controls
  | [c₁, c₂, c₃], .x, [t] => some (c3x c₁ c₂ c₃ t, true)
  | [c₁, c₂, c₃], .z, [t] => some ([s!"h {qref t};"] ++ c3x c₁ c₂ c₃ t ++ [s!"h {qref t};"], true)
  | _, _, _ => none

/-- One flat gate in `qelib1.inc` (negative controls conjugated by `x`); the flag records the
use of the clean ancilla. -/
def gateLines2 (g : FlatGate) : Except String (List String × Bool) :=
  match core2 g.gate (g.ctrls.map Prod.fst) g.targets with
  | some (body, a) =>
    let flips := (g.ctrls.filter (!·.2)).map fun c => s!"x {qref c.1};"
    .ok (flips ++ body ++ flips, a)
  | none => .error s!"qasm2: cannot emit `{g}` ({g.gate.name} with {g.ctrls.length} \
      control(s)) exactly with the qelib1.inc gate set; use `--emit qasm3` (ctrl @ / \
      negctrl @ modifiers) instead"

/-- All gates in `qelib1.inc`, or the first gate that has no decomposition. -/
def gatesLines2 : List FlatGate → Except String (List String × Bool)
  | [] => .ok ([], false)
  | g :: gs =>
    match gateLines2 g, gatesLines2 gs with
    | .ok (l, a), .ok (ls, b) => .ok (l ++ ls, a || b)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Cancel pairs of `x q[i];` statements on the same qubit separated only by other `x`
statements (single-qubit `X`s commute and `X·X = I`), e.g. the negative-control conjugations of
consecutive gates. -/
def cancelX (ls : List String) : List String :=
  (ls.foldl (fun acc l =>
    if l.startsWith "x " && (acc.takeWhile (·.startsWith "x ")).contains l then acc.erase l
    else l :: acc) []).reverse

/-- **OpenQASM 2** (`qelib1.inc`), with exact decompositions (a triply controlled X uses one
clean ancilla `anc[0]`, declared only when needed); fails on gates with too many controls
(use `emitQasm3`).  `title` lines are added to the header. -/
def emitQasm2 (f : FlatCircuit) (an : Annot) (title : List String := []) :
    Except String String :=
  match gatesLines2 f.gates with
  | .error e => .error e
  | .ok (body₀, usesAnc) =>
    let body := cancelX body₀
    let decl := if f.nQubits = 0 then [] else ["", s!"qreg q[{f.nQubits}];"]
    let ancDecl := if usesAnc then
        ["// Clean ancilla for triply controlled X: starts and ends in |0>.", "qreg anc[1];",
         s!"reset {anc};"]
      else []
    let progRef (w : WireInfo) : String := s!"{w.label} = {qargs w.qubits}"
    .ok ("\n".intercalate (["OPENQASM 2.0;", "include \"qelib1.inc\";", ""] ++
      header f an title false ++ decl ++ ancDecl ++ prep an progRef ++
      ["", s!"// Gates ({f.gateCount} flat gates, decomposed into qelib1.inc):"] ++ body ++
      footer an (fun w => qargs w.qubits)) ++ "\n")

/-! ## Annotated flat listing -/

/-- Short description of the role of an input (`input = true`) or output qubit. -/
def Role.short (input : Bool) : Role → String
  | .program => if input then "prog input" else "prog output"
  | .envIn => "alpha, prepared |1>"
  | .envOut => "zeta, traced out (never measured)"
  | .zero => if input then "zero, starts in |0> (consumed)" else "zero"

/-- **The flat listing** (`--emit flat`): summary, physical input/output order, the role of
every boundary qubit, then the gates in execution order, numbered from 1. -/
def emitFlat (f : FlatCircuit) (an : Annot) (title : List String := []) : String :=
  let numW := (toString f.gateCount).length
  let roleLines (input : Bool) (qs : List QubitInfo) : List String :=
    let qW := maxLen (qs.map fun q => s!"q{q.qubit}")
    let lW := maxLen (qs.map (·.label))
    qs.map fun q => s!";   {padRight s!"q{q.qubit}" qW}  {padRight q.label lW}  " ++
      q.role.short input
  "\n".intercalate (title.map ("; " ++ ·) ++
    [s!"flat circuit: {f.summary}", s!"inputs  {f.inputs}", s!"outputs {f.outputs}",
     "; input qubits (wire order; a multi-qubit wire is big-endian):"] ++
    roleLines true an.inQubits ++
    ["; output qubits:"] ++ roleLines false an.outQubits ++
    ["; gates, in execution order (ctrl = control on |1>, negctrl = control on |0>):"] ++
    f.gates.zipIdx.map (fun (g, k) => s!"{padLeft (toString (k + 1)) numW}  {g}")) ++ "\n"

end Qasm

end Qif
