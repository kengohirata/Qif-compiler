import Qif.Qasm

/-!
# Circuit diagrams of flat circuits (trusted printing, no proof)

Pictures of a `FlatCircuit` (the verified flat lowering, `Qif.lower_denote_eq`) with the wire
roles of `Qasm.annot`.  Like the OpenQASM printers, this module only prints.

* `Viz.text` (`qifc --emit viz`): a Unicode multi-wire text diagram, wrapped into panels that
  fit a given line width.
* `Viz.svg` (`qifc --emit svg`): a standalone SVG document (white background, `viewBox`, role
  colours, a title line with statistics and a legend), wrapped into panels of `svgPanelGates`
  gate columns.

Conventions shared by both pictures:

* one horizontal wire per physical qubit `q0 … q(n-1)`, top to bottom, labelled on the left with
  the role of the qubit at the **input** (`prog c`, `α0 |1⟩`, `z0 |0⟩`) and on the right with its
  role at the **output** (`prog ret.0`, `ζ2 (traced)`); the zero-initialised preparation qubits
  `z0, z1, …` are consumed by the circuit, so they have no output label of their own;
* one column per gate, in execution order (gates are numbered from 1, as in `--emit flat`);
* `●` a control active on `|1⟩`, `○` a control active on `|0⟩`, `⊕` the X target of a controlled
  gate (an uncontrolled X is drawn as the box `[X]`), `[H] [Y] [Z] [S] [S†] [T] [T†]` single-qubit
  gates, `×` on both wires of a SWAP; a vertical line joins the qubits of one gate and crosses
  the wires it does not touch (`┼` in the text diagram).  The two-qubit gates `cx`, `cz` and the
  Toffoli `ccx` are drawn with their built-in controls as `●`.
-/

namespace Qif

namespace Viz

open Qasm

/-! ## Marks -/

/-- The name in the box of a single-qubit gate. -/
def gateName : QGate → String
  | .x => "X"
  | .y => "Y"
  | .z => "Z"
  | .h => "H"
  | .s => "S"
  | .sdg => "S†"
  | .t => "T"
  | .tdg => "T†"
  | g => g.name

/-- What a gate draws on one of its qubits. -/
inductive Mark where
  /-- A control (`true`: active on `|1⟩`). -/
  | ctrl (positive : Bool)
  /-- The target of a controlled X. -/
  | oplus
  /-- One end of a SWAP. -/
  | swap
  /-- A boxed single-qubit gate. -/
  | box (name : String)
  deriving Inhabited, BEq

/-- The marks of a gate on the qubits it touches (controls first). -/
def marks (g : FlatGate) : List (Nat × Mark) :=
  let cs := g.ctrls.map fun (q, p) => (q, Mark.ctrl p)
  let ts : List (Nat × Mark) := match g.gate, g.targets with
    | .x, [t] => [(t, if g.ctrls.isEmpty then .box "X" else .oplus)]
    | .cx, [a, b] => [(a, .ctrl true), (b, .oplus)]
    | .cz, [a, b] => [(a, .ctrl true), (b, .ctrl true)]
    | .swap, [a, b] => [(a, .swap), (b, .swap)]
    | .ccx, [a, b, t] => [(a, .ctrl true), (b, .ctrl true), (t, .oplus)]
    | g', ts => ts.map fun t => (t, .box (gateName g'))
  cs ++ ts

/-- The text of a mark. -/
def Mark.text : Mark → String
  | .ctrl true => "●"
  | .ctrl false => "○"
  | .oplus => "⊕"
  | .swap => "×"
  | .box n => s!"[{n}]"

/-- The smallest and largest qubit touched. -/
def span (ms : List (Nat × Mark)) : Nat × Nat :=
  match ms with
  | [] => (0, 0)
  | (q, _) :: rest => rest.foldl (fun (lo, hi) (r, _) => (min lo r, max hi r)) (q, q)

/-! ## Wire labels -/

/-- `alpha3 ↦ α3`, `zeta3 ↦ ζ3`; other labels unchanged. -/
def greek (q : QubitInfo) : String :=
  if q.role == .envIn && q.label.startsWith "alpha" then
    "α" ++ String.ofList (q.label.toList.drop 5)
  else if q.role == .envOut && q.label.startsWith "zeta" then
    "ζ" ++ String.ofList (q.label.toList.drop 4)
  else q.label

/-- The label of a qubit at the input. -/
def inText (q : QubitInfo) : String :=
  match q.role with
  | .program => s!"prog {q.label}"
  | .envIn => s!"{greek q} |1⟩"
  | .zero => s!"{q.label} |0⟩"
  | .envOut => greek q

/-- The label of a qubit at the output. -/
def outText (q : QubitInfo) : String :=
  match q.role with
  | .program => s!"prog {q.label}"
  | .envOut => s!"{greek q} (traced)"
  | .zero => q.label
  | .envIn => greek q

/-- Input and output labels of the physical qubits `0 … n-1`. -/
def qubitLabels (n : Nat) (an : Annot) : List (Option QubitInfo × Option QubitInfo) :=
  (List.range n).map fun i => (lookupQubit an.inQubits i, lookupQubit an.outQubits i)

/-- The legend lines of the roles that occur. -/
def roleLegend (an : Annot) : List String :=
  (rolesPresent an).map fun
    | .program => "  prog  program wire: prepare the input state on it / read the result from it"
    | .envIn => "  α     environment input, prepared in |1⟩"
    | .envOut => "  ζ     environment sink, discarded at the end (traced out), never measured"
    | .zero => "  z     preparation qubit: starts in |0⟩ and is consumed by the circuit (zero \
        input of a register injection)"

/-! ## Text diagram -/

/-- One gate column of the text diagram. -/
structure Col where
  /-- Text of each touched qubit. -/
  cells : List (Nat × String)
  lo : Nat
  hi : Nat
  /-- Width of the widest cell. -/
  width : Nat

/-- The column of a gate. -/
def mkCol (g : FlatGate) : Col :=
  let ms := marks g
  let (lo, hi) := span ms
  let cs := ms.map fun (q, m) => (q, m.text)
  ⟨cs, lo, hi, max 1 (maxLen (cs.map (·.2)))⟩

/-- Centre `s` in `w` characters, padding with `fill`. -/
def center (s : String) (w : Nat) (fill : Char) : String :=
  let l := (w - s.length) / 2
  ("".pushn fill l ++ s).pushn fill (w - s.length - l)

/-- The column on the wire of qubit `r`. -/
def Col.wire (c : Col) (r : Nat) : String :=
  let s := match c.cells.find? (·.1 == r) with
    | some (_, t) => t
    | none => if c.lo < r && r < c.hi then "┼" else "─"
  "─" ++ center s c.width '─' ++ "─"

/-- The column between the wires of qubits `r` and `r + 1`. -/
def Col.gap (c : Col) (r : Nat) : String :=
  " " ++ center (if c.lo ≤ r && r < c.hi then "│" else " ") c.width ' ' ++ " "

/-- Split numbered columns into panels of at most `avail` characters (at least one column per
panel, and at least one panel). -/
def panels (cols : List (Nat × Col)) (avail : Nat) : List (List (Nat × Col)) :=
  let init : List (List (Nat × Col)) × List (Nat × Col) × Nat := ([], [], 0)
  let (done, cur, _) := cols.foldl (fun (done, cur, w) c =>
    let cw := c.2.width + 2
    if !cur.isEmpty && w + cw > avail then (done ++ [cur], [c], cw)
    else (done, cur ++ [c], w + cw)) init
  if cur.isEmpty && !done.isEmpty then done else done ++ [cur]

/-- Remove trailing spaces. -/
def rtrim (s : String) : String := String.ofList (s.toList.reverse.dropWhile (· == ' ')).reverse

/-- The legend of the text diagram. -/
def textLegend (an : Annot) : List String :=
  ["Legend:",
   "  ●  control, active on |1⟩            ○  control, active on |0⟩",
   "  ⊕  X target of a controlled gate (an uncontrolled X is drawn [X])",
   "  [H] [Y] [Z] [S] [S†] [T] [T†]  single-qubit gate     × ×  SWAP of the two marked wires",
   "  │  joins the qubits of one gate     ┼  that line crossing a wire the gate does not touch",
   "  Left labels: role at the input; right labels: role at the output; » « : panel break.",
   "  A multi-qubit wire is big-endian (label[0] is its most significant qubit)."] ++
  roleLegend an

/-- **The text diagram** (`--emit viz`) of `f` with roles `an`; `title` lines go on top and the
panels are at most `width` characters wide (one gate column at least). -/
def text (f : FlatCircuit) (an : Annot) (title : List String := []) (width : Nat := 100) :
    String :=
  let n := f.nQubits
  let qW := (s!"q{n - 1}").length
  let labs := qubitLabels n an
  let lefts := (List.range n).zip labs |>.map fun (i, (inq, _)) =>
    padRight s!"q{i}" qW ++ (match inq with | some q => "  " ++ inText q | none => "")
  let rights := labs.map fun (_, outq) => match outq with | some q => outText q | none => ""
  let lW := maxLen lefts
  let rW := maxLen rights
  let cols := f.gates.zipIdx.map fun (g, k) => (k, mkCol g)
  let ps := panels cols (width - (lW + 2) - (rW + 2))
  let np := ps.length
  let panelLines (p : Nat) (pc : List (Nat × Col)) : List String :=
    let first := p == 0
    let last := p + 1 == np
    let hdr := match pc.head?, pc.getLast? with
      | some (a, _), some (b, _) =>
        s!"gates {a + 1}–{b + 1} of {f.gateCount}" ++
          (if np > 1 then s!" (panel {p + 1}/{np})" else "")
      | _, _ => "no gates"
    let wire (i : Nat) : String :=
      padRight (if first then lefts.getD i "" else s!"q{i}") lW ++ " " ++
        (if first then "─" else "«") ++ String.join (pc.map fun (_, c) => c.wire i) ++ "─" ++
        (if last then " " ++ rights.getD i "" else "»")
    let gap (i : Nat) : String :=
      rtrim ("".pushn ' ' (lW + 2) ++ String.join (pc.map fun (_, c) => c.gap i))
    hdr :: (List.range n).flatMap fun i =>
      if i + 1 < n then [rtrim (wire i), gap i] else [rtrim (wire i)]
  let body := if n = 0 then ["(no qubits)"] else
    List.intercalate [""] (ps.zipIdx.map fun (pc, p) => panelLines p pc)
  "\n".intercalate ([s!"Qif circuit diagram: {f.summary}"] ++ title ++ [""] ++ body ++ [""] ++
    textLegend an) ++ "\n"

/-! ## SVG -/

/-- Gate columns per SVG panel. -/
def svgPanelGates : Nat := 40

/-- Escape the XML special characters. -/
def esc (s : String) : String :=
  String.join (s.toList.map fun
    | '&' => "&amp;"
    | '<' => "&lt;"
    | '>' => "&gt;"
    | '"' => "&quot;"
    | c => c.toString)

/-- The colour of a role. -/
def roleColor : Role → String
  | .program => "#1d4ed8"
  | .envIn => "#c2410c"
  | .envOut => "#7e22ce"
  | .zero => "#15803d"

/-- Dark ink for gates. -/
def ink : String := "#111827"

/-- A line segment. -/
def svgLine (x1 y1 x2 y2 : Nat) (color : String) (w : String) : String :=
  s!"<line x1=\"{x1}\" y1=\"{y1}\" x2=\"{x2}\" y2=\"{y2}\" stroke=\"{color}\" stroke-width=\"{w}\"/>"

/-- A text element (`anchor`: `start`, `middle` or `end`). -/
def svgText (x y : Nat) (anchor color : String) (size : Nat) (s : String)
    (extra : String := "") : String :=
  s!"<text x=\"{x}\" y=\"{y}\" text-anchor=\"{anchor}\" dominant-baseline=\"central\" \
    font-size=\"{size}\" fill=\"{color}\"{extra}>{esc s}</text>"

/-- The SVG elements of one mark centred at `(x, y)`. -/
def svgMark (x y : Nat) : Mark → List String
  | .ctrl true => [s!"<circle cx=\"{x}\" cy=\"{y}\" r=\"5\" fill=\"{ink}\"/>"]
  | .ctrl false =>
    [s!"<circle cx=\"{x}\" cy=\"{y}\" r=\"5\" fill=\"#ffffff\" stroke=\"{ink}\" \
      stroke-width=\"1.5\"/>"]
  | .oplus =>
    [s!"<circle cx=\"{x}\" cy=\"{y}\" r=\"10\" fill=\"#ffffff\" stroke=\"{ink}\" \
      stroke-width=\"1.5\"/>",
     svgLine (x - 10) y (x + 10) y ink "1.5", svgLine x (y - 10) x (y + 10) ink "1.5"]
  | .swap =>
    [svgLine (x - 6) (y - 6) (x + 6) (y + 6) ink "2", svgLine (x - 6) (y + 6) (x + 6) (y - 6) ink "2"]
  | .box nm =>
    let w := if nm.length > 1 then 32 else 26
    [s!"<rect x=\"{x - w / 2}\" y=\"{y - 13}\" width=\"{w}\" height=\"26\" rx=\"4\" \
      fill=\"#eef2ff\" stroke=\"#1f2937\" stroke-width=\"1.2\"/>",
     svgText x y "middle" ink 14 nm]

/-- The SVG elements of one gate at abscissa `x` (`y q` is the ordinate of qubit `q`): the
joining line first, then the marks on top. -/
def svgGate (x : Nat) (y : Nat → Nat) (g : FlatGate) : List String :=
  let ms := marks g
  let (lo, hi) := span ms
  (if lo < hi then [svgLine x (y lo) x (y hi) ink "1.5"] else []) ++
    ms.flatMap fun (q, m) => svgMark x (y q) m

/-- Split a list into consecutive chunks of `k ≥ 1` elements (at least one chunk). -/
def chunks {α : Type} (xs : List α) (k : Nat) : List (List α) :=
  let k := max k 1
  let m := (xs.length + k - 1) / k
  if m = 0 then [[]] else (List.range m).map fun p => (xs.drop (p * k)).take k

/-- **The SVG picture** (`--emit svg`) of `f` with roles `an`; `title` lines go under the
heading.  Panels of `svgPanelGates` gate columns are stacked vertically. -/
def svg (f : FlatCircuit) (an : Annot) (title : List String := []) : String :=
  let n := f.nQubits
  let charW := 8
  let pad := 20
  let rowH := 40
  let colW := 44
  let labs := qubitLabels n an
  let qW := (s!"q{n - 1}").length
  let inW := maxLen (labs.map fun (inq, _) => (inq.map inText).getD "")
  let outW := maxLen (labs.map fun (_, outq) => (outq.map outText).getD "")
  let labelRight := pad + qW * charW + 14 + inW * charW
  let xs := labelRight + 12
  let ps := chunks (f.gates.zipIdx) svgPanelGates
  let np := ps.length
  let maxK := ps.foldl (fun m p => max m p.length) 0
  let headH := pad + 22 + 20 * title.length + 16
  let panelH := 26 + n * rowH + 18
  let legendY := headH + np * panelH + 8
  let present := rolesPresent an
  let roleItems : List (Role × String) := present.map fun
    | .program => (.program, "prog: program wire")
    | .envIn => (.envIn, "α: environment input, prepared |1⟩")
    | .envOut => (.envOut, "ζ: environment sink, traced out (never measured)")
    | .zero => (.zero, "z: preparation qubit, starts in |0⟩ (consumed)")
  let symItems : List (Mark × String) :=
    [(.ctrl true, "control on |1⟩"), (.ctrl false, "control on |0⟩"),
     (.oplus, "X target (controlled X)"), (.swap, "SWAP (both ends)"),
     (.box "H", "single-qubit gate")]
  let symW := symItems.foldl (fun w (_, s) => w + 30 + s.length * charW + 24) 0
  let roleW := roleItems.foldl (fun w (_, s) => w + s.length * charW + 28) 0
  let diagramW := xs + 20 + maxK * colW + 20 + 12 + outW * charW + pad
  let titleW := 2 * pad + 10 * (s!"Qif circuit: {f.summary}").length
  let W := max (max diagramW titleW) (2 * pad + max symW roleW)
  let H := legendY + 30 + 26 + pad
  -- heading
  let heading :=
    [svgText pad (pad + 8) "start" ink 16 s!"Qif circuit: {f.summary}" " font-weight=\"bold\""] ++
    title.zipIdx.map fun (t, k) => svgText pad (pad + 30 + 20 * k) "start" "#374151" 13 t
  -- panels
  let panel (p : Nat) (pc : List (FlatGate × Nat)) : List String :=
    let y0 := headH + p * panelH
    let y (q : Nat) : Nat := y0 + 26 + q * rowH + rowH / 2
    let xe := xs + 20 + pc.length * colW + 20
    let gx (j : Nat) : Nat := xs + 20 + j * colW + colW / 2
    let ticks := pc.zipIdx.filterMap fun ((_, k), j) =>
      if k == 0 || (k + 1) % 5 == 0 then some (svgText (gx j) (y0 + 12) "middle" "#9ca3af" 10
        (toString (k + 1)))
      else none
    let wires := (List.range n).flatMap fun i =>
      let (inq, outq) := labs.getD i (none, none)
      [svgLine xs (y i) xe (y i) "#9ca3af" "1.2", svgText pad (y i) "start" "#6b7280" 13 s!"q{i}"] ++
      (if p == 0 then
        match inq with
        | some q => [svgText labelRight (y i) "end" (roleColor q.role) 13 (inText q)]
        | none => []
       else []) ++
      (if p + 1 == np then
        match outq with
        | some q => [svgText (xe + 12) (y i) "start" (roleColor q.role) 13 (outText q)]
        | none => []
       else [svgText (xe + 6) (y i) "start" "#9ca3af" 13 "»"])
    let gates := pc.zipIdx.flatMap fun ((g, _), j) => svgGate (gx j) y g
    ticks ++ wires ++ gates
  let panelsSvg := if n = 0 then [] else (ps.zipIdx.flatMap fun (pc, p) => panel p pc)
  -- legend
  let symY := legendY + 12
  let (symSvg, _) := symItems.foldl (fun (acc, x) (m, s) =>
    (acc ++ svgMark (x + 13) symY m ++ [svgText (x + 30) symY "start" "#374151" 12 s],
      x + 30 + s.length * charW + 24)) (([] : List String), pad)
  let roleY := legendY + 42
  let (roleSvg, _) := roleItems.foldl (fun (acc, x) (r, s) =>
    (acc ++ [svgText x roleY "start" (roleColor r) 12 s], x + s.length * charW + 28))
    (([] : List String), pad)
  let legendSvg := [svgLine pad (legendY - 6) (W - pad) (legendY - 6) "#e5e7eb" "1"] ++
    symSvg ++ roleSvg
  "\n".intercalate (["<?xml version=\"1.0\" encoding=\"UTF-8\"?>",
    s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{W}\" height=\"{H}\" \
      viewBox=\"0 0 {W} {H}\" font-family=\"Menlo, Consolas, 'DejaVu Sans Mono', monospace\">",
    "<title>Qif circuit diagram</title>",
    s!"<rect x=\"0\" y=\"0\" width=\"{W}\" height=\"{H}\" fill=\"#ffffff\"/>"] ++
    heading ++ panelsSvg ++ legendSvg ++ ["</svg>"]) ++ "\n"

end Viz

end Qif
