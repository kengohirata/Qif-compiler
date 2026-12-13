import Qif

/-!
# `qifc`: the Qif compiler driver

```
qifc [--dialect new|qcqc|lics] [--no-simplify] [--budget N]
     [--emit ir|flat|qasm3|qasm2|viz|svg|stats|sim] [--input SPEC] [--width N] [--out FILE]
     [--rounds R] [--measure-sites]
     (FILE.qif | --example switch)
```

The pipeline is the verified one: parse/typecheck/elaborate (`Qif.Frontend.elabProgram`),
`dilate`, optionally `simplify`, the dagger-free machine compiler (`Qif.Program.compile`:
preparation pass, normalisation on the deterministic stack machine, read-back to a forward
instruction list), then the flat qubit lowering (`Qif.lower`, correct by `Qif.lower_denote_eq`).
The printers are trusted code in the library:

* `ir`: the elaborated program and the compiled Q-mode body;
* `flat`: the flat circuit as an assembly-like listing with the role of every qubit
  (`Qif.Qasm.emitFlat`);
* `qasm3` (default) / `qasm2`: OpenQASM (`Qif.Qasm.emitQasm3`, `Qif.Qasm.emitQasm2`);
* `viz` / `svg`: a Unicode text diagram / a standalone SVG picture (`Qif.Viz`);
* `stats`: size statistics;
* `sim`: exact simulation over `ℚ(ζ₈)`: without `--input`, the Choi matrix; with `--input SPEC`,
  the output state, outcome probabilities and per-qubit marginals on a concrete input
  (`Qif.Simulate`).

**Programs with `while`** (`Qif.While`): the root and the loop templates are compiled by the same
finite pipeline (slots as opaque gates), then unfolded for the rounds `0 … R` (`--rounds R`,
default 4) and executed on the SWAP clock: round `r` sweeps the list `L_r` and measures the
running bit `p[0]`.  `qasm3`, `flat`, `viz`, `svg`, `stats`, `ir` and `sim` print that program;
`sim` reports the exact halting probability of every round and the returned state.  A program
without `while` is compiled exactly as before (no position register; `--rounds` is ignored).

Wire roles: `prog` (program inputs/outputs), `alpha` (environment inputs, prepared in `|1⟩`),
`zeta` (environment sinks, traced out), `zero` (preparation qubits `z0, z1, …` of the register
injections, prepared in `|0⟩` and consumed by the circuit).  There is no work register and no
closure ancilla.  The labels of the parameters of `main` come from the source
(`Qif.Frontend.mainParamLabels`).
-/

open Qif

namespace Qifc

/-- The program of `examples/switch.qif` (the quantum SWITCH of a Z- and an X-dephasing). -/
def switchExample : String :=
  "def Dz = λu. if meas u then |1⟩ else X |1⟩\n" ++
  "def Dx = λu. let d = Dz in H (d (H u))\n" ++
  "\n" ++
  "def main = λ(c ⊗ x).\n" ++
  "  let f = Dz in\n" ++
  "  let g = Dx in\n" ++
  "  embed {\n" ++
  "    let h ◁ q =\n" ++
  "      qif c then (λy. g (f y)) else (λy. f (g y))\n" ++
  "    in (h x ◁ q)\n" ++
  "    |> await\n" ++
  "  }\n"

/-- The output formats. -/
inductive Emit where
  | ir | flat | qasm3 | qasm2 | viz | svg | stats | sim
  deriving DecidableEq

/-- The names of the output formats. -/
def emitNames : String := "ir, flat, qasm3, qasm2, viz, svg, stats or sim"

def Emit.ofString? : String → Option Emit
  | "ir" => some .ir
  | "flat" => some .flat
  | "qasm3" => some .qasm3
  | "qasm2" => some .qasm2
  | "viz" => some .viz
  | "svg" => some .svg
  | "stats" => some .stats
  | "sim" => some .sim
  | _ => none

inductive Source where
  | file (path : String)
  | example (name : String)

structure Opts where
  dialect : Option Frontend.Dialect := none
  simplify : Bool := true
  budget : Nat := 4096
  emit : Emit := .qasm3
  source : Option Source := none
  /-- `--input SPEC` (only with `--emit sim`). -/
  input : Option String := none
  /-- `--width N` (only with `--emit viz`). -/
  width : Option Nat := none
  /-- `--out FILE`: write the output there instead of standard output. -/
  out : Option String := none
  /-- `--rounds R` (programs with `while`). -/
  rounds : Option Nat := none
  /-- `--measure-sites` (`sim` of programs with `while`). -/
  measureSites : Bool := false
  help : Bool := false

def usage : String :=
  "usage: qifc [--dialect new|qcqc|lics] [--no-simplify] [--budget N]\n" ++
  "            [--emit ir|flat|qasm3|qasm2|viz|svg|stats|sim] [--input SPEC] [--width N]\n" ++
  "            [--out FILE] [--rounds R] [--measure-sites] (FILE.qif | --example switch)\n" ++
  "  --dialect D     surface dialect (default: the file's #dialect directive, else new)\n" ++
  "  --no-simplify   skip the β/mux simplification pass\n" ++
  "  --budget N      simplification budget (default 4096)\n" ++
  "  --emit TARGET   what to print (default qasm3):\n" ++
  "      ir      elaborated program and compiled Q-mode body\n" ++
  "      flat    flat qubit circuit: assembly-like listing with the role of every qubit\n" ++
  "      qasm3   OpenQASM 3.0 (stdgates.inc), with documented wire roles and prog aliases\n" ++
  "      qasm2   OpenQASM 2.0 (qelib1.inc), exact decompositions of the controlled gates\n" ++
  "      viz     Unicode circuit diagram (one row per qubit, one column per gate)\n" ++
  "      svg     standalone SVG circuit diagram (save it with --out FILE.svg)\n" ++
  "      stats   size statistics\n" ++
  "      sim     exact simulation over Q(zeta8): without --input, the Choi matrix; with\n" ++
  "              --input, the output state on that input\n" ++
  "  --input SPEC    (sim) program input state: one character per program-input qubit, in\n" ++
  "                  the order of the prog input wires (big-endian): 0 -> |0>, 1 -> |1>,\n" ++
  "                  + -> |+>, - -> |->; or #k for basis state k of the whole program-input\n" ++
  "                  register.  Environment inputs alpha are |1>, preparation qubits z are\n" ++
  "                  |0>, environment sinks zeta are traced out.\n" ++
  "  --width N       (viz) maximum line width in characters (default 100); long circuits are\n" ++
  "                  wrapped into panels\n" ++
  "  --out FILE      write the output to FILE instead of standard output\n" ++
  "  --rounds R      (programs with while) unfold and run the rounds 0 … R of the SWAP clock\n" ++
  "                  (default 4); round r sweeps the list L_r, then measures p[0] only\n" ++
  "  --measure-sites (sim, programs with while) also measure the whole position register after\n" ++
  "                  round 0 (which wait site): the destructive experiment\n" ++
  "  --example NAME  compile a built-in example instead of a file (available: switch)\n" ++
  "  --help          show this message\n" ++
  "Wire roles: prog = program input/output, alpha = environment input prepared in |1>,\n" ++
  "zeta = environment sink (traced out, never measured), zero = preparation qubit (|0> in,\n" ++
  "consumed by the circuit)."

/-- Options that take an argument. -/
def argOptions : List String :=
  ["--dialect", "--budget", "--emit", "--input", "--width", "--out", "--example", "--rounds"]

def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--help" :: _, o | "-h" :: _, o => .ok { o with help := true }
  | "--dialect" :: d :: rest, o =>
    match Frontend.Dialect.ofString? d with
    | some d' => parseArgs rest { o with dialect := some d' }
    | none => .error s!"unknown dialect '{d}' (expected new, qcqc or lics)"
  | "--no-simplify" :: rest, o => parseArgs rest { o with simplify := false }
  | "--budget" :: n :: rest, o =>
    match n.toNat? with
    | some k => parseArgs rest { o with budget := k }
    | none => .error s!"--budget expects a natural number, got '{n}'"
  | "--emit" :: e :: rest, o =>
    match Emit.ofString? e with
    | some e' => parseArgs rest { o with emit := e' }
    | none => .error s!"unknown --emit target '{e}' (expected {emitNames})"
  | "--input" :: s :: rest, o => parseArgs rest { o with input := some s }
  | "--width" :: n :: rest, o =>
    match n.toNat? with
    | some k => if k = 0 then .error "--width expects a positive number of characters"
      else parseArgs rest { o with width := some k }
    | none => .error s!"--width expects a positive number of characters, got '{n}'"
  | "--out" :: f :: rest, o => parseArgs rest { o with out := some f }
  | "--rounds" :: n :: rest, o =>
    match n.toNat? with
    | some k => parseArgs rest { o with rounds := some k }
    | none => .error s!"--rounds expects a natural number, got '{n}'"
  | "--measure-sites" :: rest, o => parseArgs rest { o with measureSites := true }
  | "--example" :: name :: rest, o =>
    match o.source with
    | some _ => .error s!"more than one input given ('--example {name}')"
    | none => parseArgs rest { o with source := some (.example name) }
  | arg :: rest, o =>
    -- an option that takes an argument reaches this case only when it is the last word
    if argOptions.contains arg then .error s!"option '{arg}' expects an argument"
    else if arg.startsWith "-" then .error s!"unknown option '{arg}'"
    else match o.source with
      | some _ => .error s!"more than one input given ('{arg}')"
      | none => parseArgs rest { o with source := some (.file arg) }

/-- Options that only make sense with one output format. -/
def checkOpts (o : Opts) : Except String Opts :=
  if o.input.isSome && o.emit != .sim then
    .error "--input is only used by --emit sim"
  else if o.width.isSome && o.emit != .viz then
    .error "--width is only used by --emit viz"
  else if o.measureSites && o.emit != .sim then
    .error "--measure-sites is only used by --emit sim"
  else .ok o

def loadSource : Source → IO String
  | .file path => IO.FS.readFile path
  | .example "switch" => pure switchExample
  | .example name => throw (IO.userError s!"unknown example '{name}' (available: switch)")

/-- A name for the source in headers. -/
def Source.describe : Source → String
  | .file path => path
  | .example name => s!"--example {name}"

/-- Default number of rounds of a program with `while`. -/
def defaultRounds : Nat := 4

/-- The text of the requested output for a program with `while`. -/
def renderWhile (o : Opts) (src : Source) (prog : Program) (names : List String) :
    Except String String := do
  let opts : Options := { simplify := o.simplify, budget := o.budget }
  let w ← While.compileWhile prog opts names
  let R := o.rounds.getD defaultRounds
  let pipeline := (if o.simplify then "dilate → simplify → compile" else "dilate → compile") ++
    " (root and loop templates) → lower → unfold → SWAP clock"
  let title := [s!"source: {src.describe}", s!"program type: {Frontend.renderTy prog.ty}",
    s!"pipeline: {pipeline}"]
  match o.emit with
  | .ir => pure (While.Emit.ir prog w opts)
  | .flat => pure (While.Emit.flat w R title)
  | .qasm3 => pure (While.Emit.qasm3 w R title)
  | .qasm2 => throw "qasm2: a program with while needs mid-circuit measurement and classical \
      control of later rounds; use --emit qasm3"
  | .viz => pure (While.Emit.viz w R title (o.width.getD 100))
  | .svg => pure (While.Emit.svg w R title)
  | .stats =>
    let params := match Qasm.argLabels prog.ty names with
      | [] => "(none)"
      | ls => ", ".intercalate ls
    pure (While.Emit.stats w R prog.ty params pipeline)
  | .sim => While.Emit.simReport w R (o.input.getD "#0") o.measureSites names

/-- The text of the requested output. -/
def render (o : Opts) (src : Source) (text : String) : Except String String := do
  let prog ← match Frontend.elabProgram o.dialect text with
    | .ok p => pure p
    | .error e => throw e
  let names := Frontend.mainParamLabels text prog.ty
  if !prog.main.whileFree then renderWhile o src prog names else
  let art ← prog.compile { simplify := o.simplify, budget := o.budget }
  let pipeline := if o.simplify then "dilate → simplify → compile → lower"
    else "dilate → compile → lower"
  let title := [s!"source: {src.describe}", s!"program type: {Frontend.renderTy prog.ty}",
    s!"pipeline: {pipeline}"]
  let lowered : Except String FlatCircuit :=
    match lower art.compiled.circ with
    | .ok f => .ok f
    | .error e => .error s!"lowering failed: {e}"
  let switchTy := decide (prog.ty = .arr (.tensor Q Q) (.tensor Q Q))
  match o.emit with
  | .ir =>
    pure ("-- elaborated program\n" ++ Frontend.programToString prog ++ "\n" ++
      s!"-- Q-mode body ({if o.simplify then "dilate → simplify" else "dilate"}), \
        {art.body.negCuts} negative cut port(s)\n" ++
      Frontend.termToString art.body ++ "\n" ++
      s!"-- compiled instruction list: {art.compiled.size} node(s), \
        {art.compiled.circ.records} record(s), {art.compiled.z} preparation qubit(s)\n")
  | .flat =>
    let f ← lowered
    pure (Qasm.emitFlat f (Qasm.annot art f names) title)
  | .qasm3 =>
    let f ← lowered
    pure (Qasm.emitQasm3 f (Qasm.annot art f names) title)
  | .qasm2 =>
    let f ← lowered
    -- OpenQASM 2 headers stay ASCII: only the source line
    Qasm.emitQasm2 f (Qasm.annot art f names) [s!"source: {src.describe}"]
  | .viz =>
    let f ← lowered
    pure (Viz.text f (Qasm.annot art f names) title (o.width.getD 100))
  | .svg =>
    let f ← lowered
    pure (Viz.svg f (Qasm.annot art f names) title)
  | .stats =>
    let flat := match lowered with
      | .ok f => s!"flat        : {f.summary}\n\
          controls    : {f.ctrlHistogram} (number of controls, gate count)\n"
      | .error e => s!"flat        : not lowerable ({e})\n"
    let paramList := match Qasm.argLabels prog.ty names with
      | [] => "(none)"
      | ls => ", ".intercalate ls
    pure (s!"type        : {Frontend.renderTy prog.ty}\n\
      parameters  : {paramList}\n\
      pipeline    : {if o.simplify then "dilate → simplify → compile" else "dilate → compile"}\n\
      neg. cuts   : {art.body.negCuts} (negative ports of cut formulas)\n\
      machine     : {(normalize art.body).steps defaultFuel} step(s)\n\
      IR nodes    : {art.compiled.size}\n\
      IR records  : {art.compiled.circ.records}\n\
      preparation : {art.compiled.z} qubit(s) in |0⟩ (consumed; no work register)\n\
      environment : {art.nIn} α input(s), {art.nOut} ζ sink(s)\n" ++ flat)
  | .sim =>
    match o.input with
    | none => pure (Simulate.choiReport art switchTy)
    | some spec =>
      Simulate.simulate art names spec
        (lowered.toOption.map fun f => Qasm.annot art f names) switchTy

def run (o : Opts) : IO UInt32 := do
  if o.help then
    IO.println usage
    return 0
  let some src := o.source
    | IO.eprintln "error: no input given (FILE.qif or --example switch)"
      IO.eprintln "(run `qifc --help` for the usage)"
      return 2
  let text ← try loadSource src catch e =>
    IO.eprintln s!"error: {e}"
    return 1
  match render o src text with
  | .error e =>
    IO.eprintln s!"error: {e}"
    return 1
  | .ok s =>
    match o.out with
    | none =>
      IO.print s
      return 0
    | some path =>
      try IO.FS.writeFile path s catch e =>
        IO.eprintln s!"error: cannot write '{path}': {e}"
        return 1
      IO.eprintln s!"wrote {path}"
      return 0

end Qifc

def main (args : List String) : IO UInt32 := do
  match Qifc.parseArgs args {} >>= Qifc.checkOpts with
  | .ok o => Qifc.run o
  | .error e =>
    IO.eprintln s!"error: {e}"
    IO.eprintln "(run `qifc --help` for the usage)"
    return 2
