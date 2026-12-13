import Qif.Channel
import Qif.Qasm
import Qif.Examples.Switch

/-!
# Exact simulation of a compiled program on a concrete input (driver code, no proof)

`qifc --emit sim --input SPEC` runs the synthesized channel of an `Artifact` on a concrete
program input, with every environment input `α` in `|1⟩`, the work register in `|0⟩` and every
environment sink `ζ` traced out.  All arithmetic is exact in `ℚ(ζ₈) = ℚ(√2, i)` (`QOmega`).

* The input is a product of `|0⟩, |1⟩, |+⟩, |−⟩` (one per program-input qubit, big-endian, in
  the order of the `prog` input wires of the OpenQASM output) or a computational basis state
  `#k` of the whole program-input register.  Its density matrix `ρ_in` is rational.
* `ρ_out = Σ_{i,j} ρ_in[i,j] · Tr_{ζ,work}(V|i⟩⟨j|V†)`, with the columns `V|i⟩` of the
  Stinespring isometry computed exactly by the sparse simulator (`Artifact.isometry`).
* Cross-check: the same matrix through the Choi matrix, `ρ_out = Tr_in[(ρ_inᵀ ⊗ I) J]`
  (`Artifact.choi`), and, for programs of type `(Q ⊗ Q) ⊸ Q ⊗ Q` on the input `+0`,
  `Examples.plusProb` (the figure of merit of the SWITCH test).

The report prints `ρ_out` (exact entries), the computational-basis outcome probabilities, and the
Z- and X-basis marginals of every output qubit, exactly and as decimals (`Float`, using
`Re(a + bω + cω² + dω³) = a + (b − d)/√2` and `Im = c + (b + d)/√2`).
-/

namespace Qif

namespace Simulate

/-! ## Printing exact scalars -/

/-- `a + bω + cω² + dω³` (the `ω`-basis of `ℚ(ζ₈)`, `ω = e^{iπ/4}`). -/
def showOmega (q : QOmega) : String :=
  let terms := [(q.a, ""), (q.b, "ω"), (q.c, "ω²"), (q.d, "ω³")].filter (fun t => t.1 != 0)
  match terms with
  | [] => "0"
  | _ => " + ".intercalate (terms.map fun (r, s) =>
      if s.isEmpty then toString r else if r == 1 then s else s!"{r}{s}")

/-- `p√2` for a rational `p ≠ 0`: `√2`, `-√2`, `3√2`, `√2/4`, `-3√2/4`. -/
def showSqrt2 (p : Rat) : String :=
  let n := p.num.natAbs
  (if p.num < 0 then "-" else "") ++ (if n == 1 then "" else toString n) ++ "√2" ++
    (if p.den == 1 then "" else s!"/{p.den}")

/-- The real number `r + p√2 ∈ ℚ(√2)`. -/
def showReal (r p : Rat) : String :=
  if p == 0 then toString r
  else if r == 0 then showSqrt2 p
  else s!"{r} {if p.num < 0 then "-" else "+"} {showSqrt2 (if p.num < 0 then -p else p)}"

/-- Real and imaginary parts in `ℚ(√2)`: `x = (a + p√2) + i·(c + s√2)` with `p = (b − d)/2`,
`s = (b + d)/2`, because `ω = (1 + i)/√2` and `ω³ = (−1 + i)/√2`. -/
def reIm (x : QOmega) : (Rat × Rat) × (Rat × Rat) :=
  ((x.a, (x.b - x.d) / 2), (x.c, (x.b + x.d) / 2))

/-- Exact rendering `re + i·im` with `re, im ∈ ℚ(√2)` (e.g. `1/4`, `√2/4`, `1/2 - i/2`,
`-√2/8 + i·√2/8`). -/
def showExact (x : QOmega) : String :=
  let ((r, p), (c, s)) := reIm x
  if c == 0 && s == 0 then showReal r p
  else
    let neg := c.num ≤ 0 && s.num ≤ 0
    let (c', s') := if neg then (-c, -s) else (c, s)
    let im :=
      if s' == 0 then  -- a rational multiple of i: `i`, `3i`, `i/4`, `3i/4`
        (if c'.num == 1 then "i" else s!"{c'.num}i") ++ (if c'.den == 1 then "" else s!"/{c'.den}")
      else if c' == 0 then s!"i·{showSqrt2 s'}"
      else s!"i·({showReal c' s'})"
    if r == 0 && p == 0 then (if neg then "-" else "") ++ im
    else s!"{showReal r p} {if neg then "-" else "+"} {im}"

/-- A rational as a `Float`. -/
def ratToFloat (r : Rat) : Float := Float.ofInt r.num / Float.ofNat r.den

/-- Real and imaginary parts as floats: `Re = a + (b − d)/√2`, `Im = c + (b + d)/√2`. -/
def reImFloat (x : QOmega) : Float × Float :=
  let s := Float.sqrt 2.0
  (ratToFloat x.a + ratToFloat (x.b - x.d) / s, ratToFloat x.c + ratToFloat (x.b + x.d) / s)

/-- Fixed-point decimal with six digits (`0.750000`, `-0.250000`). -/
def fixed6 (x : Float) : String :=
  let n := (x.abs * 1000000.0).round.toUInt64.toNat
  let frac := toString (n % 1000000)
  (if x < 0 && n != 0 then "-" else "") ++ s!"{n / 1000000}." ++ "".pushn '0' (6 - frac.length) ++
    frac

/-- Decimal rendering (`0.750000`, or `0.500000 + 0.353553i`). -/
def showDecimal (x : QOmega) : String :=
  let (re, im) := reImFloat x
  if (im.abs * 1000000.0).round == 0 then fixed6 re
  else s!"{fixed6 re} {if im < 0 then "-" else "+"} {fixed6 im.abs}i"

/-- `exact ≈ decimal`. -/
def showBoth (x : QOmega) : String := s!"{showExact x} ≈ {showDecimal x}"

/-! ## Input specifications -/

/-- A one-qubit input state. -/
inductive QubitState where
  | zero | one | plus | minus
  deriving DecidableEq, Repr

/-- The ket of a one-qubit state. -/
def QubitState.ket : QubitState → String
  | .zero => "|0⟩"
  | .one => "|1⟩"
  | .plus => "|+⟩"
  | .minus => "|−⟩"

/-- `0 1 + -` (also the Unicode minus `−`). -/
def QubitState.ofChar? : Char → Option QubitState
  | '0' => some .zero
  | '1' => some .one
  | '+' => some .plus
  | '-' => some .minus
  | '−' => some .minus
  | _ => none

/-- `|φ⟩⟨φ|` as sparse rational entries `((row, column), value)`. -/
def QubitState.rho : QubitState → List ((Nat × Nat) × Rat)
  | .zero => [((0, 0), 1)]
  | .one => [((1, 1), 1)]
  | .plus => [((0, 0), 1 / 2), ((0, 1), 1 / 2), ((1, 0), 1 / 2), ((1, 1), 1 / 2)]
  | .minus => [((0, 0), 1 / 2), ((0, 1), -1 / 2), ((1, 0), -1 / 2), ((1, 1), 1 / 2)]

/-- A parsed `--input` specification. -/
inductive Spec where
  /-- One state per program-input qubit, big-endian. -/
  | qubits (qs : List QubitState)
  /-- The computational basis state `k` of the whole program-input register. -/
  | basis (k : Nat)

/-- The grammar of `--input`, for error messages. -/
def specGrammar : String :=
  "SPEC is one character per program-input qubit (0, 1, + or -), or #k for the basis state k \
  of the whole program-input register"

/-- Parse an `--input` specification. -/
def parseSpec (s : String) : Except String Spec :=
  match s.toList with
  | '#' :: ds =>
    match (String.ofList ds).toNat? with
    | some k => .ok (.basis k)
    | none => .error s!"--input '{s}': after '#' expected a decimal natural number ({specGrammar})"
  | cs =>
    match cs.zipIdx.find? (fun (c, _) => (QubitState.ofChar? c).isNone) with
    | some (c, i) => .error s!"--input '{s}': invalid character '{c}' at position {i + 1} \
        ({specGrammar})"
    | none => .ok (.qubits (cs.filterMap QubitState.ofChar?))

/-- `ρ₁ ⊗ ρ₂` for sparse matrices, the second factor of dimension `d₂`. -/
def kron (d₂ : Nat) (m₁ : List ((Nat × Nat) × QOmega)) (m₂ : List ((Nat × Nat) × Rat)) :
    List ((Nat × Nat) × QOmega) :=
  m₁.flatMap fun ((i, j), x) => m₂.map fun ((k, l), y) =>
    ((i * d₂ + k, j * d₂ + l), x * QOmega.ofRat y)

/-! ## Registers and labels -/

/-- `k` bits of `z`, big-endian. -/
def bits (k z : Nat) : String :=
  String.ofList ((List.range k).map fun j => if z / 2 ^ (k - 1 - j) % 2 == 1 then '1' else '0')

/-- Mixed-radix digits of `z` over the dimensions `ds` (big-endian). -/
def digits (ds : List Nat) (z : Nat) : List Nat :=
  (ds.foldr (fun d (acc, r) => ((r % d) :: acc, r / d)) (([] : List Nat), z)).1

/-- The program side of the boundary: one label per port, the port dimensions, the per-qubit
labels when every port is a qubit register, and the physical qubits when the circuit was
lowered. -/
structure Side where
  labels : List String
  ports : Ports
  qubits : Option (List String)
  phys : Option (List Nat)

/-- Per-qubit labels (`label`, or `label[j]` for a wire of several qubits), when every port has
dimension `2ᵏ`. -/
def qubitLabels : List String → Ports → Option (List String)
  | [], [] => some []
  | l :: ls, d :: ds =>
    match log2Exact d, qubitLabels ls ds with
    | some k, some rest =>
      some ((if k == 1 then [l] else (List.range k).map fun j => s!"{l}[{j}]") ++ rest)
    | _, _ => none
  | _, _ => none

/-- Make a side from port labels and dimensions. -/
def mkSide (labels : List String) (ports : Ports) (phys : Option (List Nat)) : Side :=
  ⟨labels, ports, qubitLabels labels ports, phys⟩

/-- The label of basis state `z` of a side (`|01⟩`, or `|2,1⟩` for qudit ports). -/
def Side.ket (sd : Side) (z : Nat) : String :=
  match sd.qubits with
  | some qs => s!"|{bits qs.length z}⟩"
  | none => "|" ++ ",".intercalate ((digits sd.ports z).map toString) ++ "⟩"

/-- The qubit labels as one string (`ret.0 ret.1`). -/
def Side.order (sd : Side) : String :=
  match sd.qubits with
  | some qs => " ".intercalate qs
  | none => " ".intercalate (sd.labels.zip sd.ports |>.map fun (l, d) => s!"{l}:{d}")

/-- The label of qubit `k` with its physical qubit, if known. -/
def Side.qubitName (sd : Side) (k : Nat) : String :=
  let l := (sd.qubits.getD []).getD k s!"#{k}"
  match sd.phys.bind (·[k]?) with
  | some p => s!"{l} (q[{p}])"
  | none => l

/-! ## Dense matrices -/

/-- Dense square matrices. -/
abbrev Dense := Array (Array QOmega)

/-- The zero matrix. -/
def Dense.zero (d : Nat) : Dense := Array.replicate d (Array.replicate d 0)

/-- `m[i][j] += x`. -/
def Dense.add (m : Dense) (i j : Nat) (x : QOmega) : Dense :=
  m.modify i fun row => row.modify j (· + x)

/-- `m[i][j]` (`0` out of range). -/
def Dense.get (m : Dense) (i j : Nat) : QOmega := (m[i]?.bind (·[j]?)).getD 0

/-! ## The output state -/

/-- `Tr_{ζ, work}(V|i⟩⟨j|V†)` from two isometry columns: pair the entries with equal environment
and work indices. -/
def blockTr (ci cj : Column QOmega) : List ((Nat × Nat) × QOmega) :=
  ci.flatMap fun e => cj.filterMap fun f =>
    if e.1.1 == f.1.1 && e.1.2.2 == f.1.2.2 then some ((e.1.2.1, f.1.2.1), e.2 * QOmega.conj f.2)
    else none

/-- `ρ_out = Σ_{i,j} ρ_in[i,j] · Tr_{ζ,work}(V|i⟩⟨j|V†)` (sparse `ρ_in`). -/
def outDensity (dOut : Nat) (cols : Array (Column QOmega))
    (rhoIn : List ((Nat × Nat) × QOmega)) : Dense :=
  rhoIn.foldl (fun m e =>
    match cols[e.1.1]?, cols[e.1.2]? with
    | some ci, some cj => (blockTr ci cj).foldl (fun m' b => m'.add b.1.1 b.1.2 (e.2 * b.2)) m
    | _, _ => m) (Dense.zero dOut)

/-- The same through the Choi matrix `J[(i,o),(j,o')] = Φ(|i⟩⟨j|)[o,o']`:
`ρ_out[o,o'] = Σ_{i,j} ρ_in[i,j] J[(i,o),(j,o')]`, i.e. `ρ_out = Tr_in[(ρ_inᵀ ⊗ I) J]`. -/
def outDensityChoi (dOut : Nat) (J : Dense) (rhoIn : List ((Nat × Nat) × QOmega)) : Dense :=
  rhoIn.foldl (fun m e =>
    (List.range dOut).foldl (fun m o => (List.range dOut).foldl (fun m o' =>
      m.add o o' (e.2 * J.get (e.1.1 * dOut + o) (e.1.2 * dOut + o'))) m) m) (Dense.zero dOut)

/-- `Tr ρ`. -/
def trace (d : Nat) (m : Dense) : QOmega := (List.range d).foldl (fun s z => s + m.get z z) 0

/-- `ρ = ρ†`. -/
def hermitian (d : Nat) (m : Dense) : Bool :=
  (List.range d).all fun i => (List.range d).all fun j => m.get i j == QOmega.conj (m.get j i)

/-- Z- and X-basis marginals `(P(0), P(1), P(+), P(−))` of qubit `k` of an `nq`-qubit register. -/
def marginals (nq : Nat) (m : Dense) (k : Nat) : QOmega × QOmega × QOmega × QOmega :=
  let w := 2 ^ (nq - 1 - k)
  let zs := List.range (2 ^ nq)
  let p0 := zs.foldl (fun s z => if z / w % 2 == 0 then s + m.get z z else s) 0
  let p1 := zs.foldl (fun s z => if z / w % 2 == 1 then s + m.get z z else s) 0
  -- the off-diagonal entry ⟨0|ρ_k|1⟩ of the one-qubit reduced state
  let coh := zs.foldl (fun s z => if z / w % 2 == 0 then s + m.get z (z + w) else s) 0
  let half := QOmega.ofRat (1 / 2)
  let re2 := coh + QOmega.conj coh
  (p0, p1, half * (p0 + p1 + re2), half * (p0 + p1 - re2))

/-! ## Reports -/

/-- Largest Choi matrix used for the cross-check (`dIn · dOut`). -/
def choiCheckLimit : Nat := 256

/-- A table with a header row; columns padded to their widest cell. -/
def table (rows : List (List String)) : List String :=
  let ncol := rows.foldl (fun m r => max m r.length) 0
  let widths := (List.range ncol).map fun c => Qasm.maxLen (rows.map (·.getD c ""))
  rows.map fun r =>
    "  " ++ "  ".intercalate ((r.zip widths).map fun (s, w) => Qasm.padRight s w) |>
      fun s => String.ofList (s.toList.reverse.dropWhile (· == ' ')).reverse

/-- The density matrix as a table with ket labels (dense up to dimension 16, otherwise the
nonzero entries). -/
def showMatrix (sd : Side) (d : Nat) (m : Dense) : List String :=
  if d ≤ 16 then
    table ((("" :: (List.range d).map sd.ket)) ::
      (List.range d).map fun i => sd.ket i :: (List.range d).map fun j => showExact (m.get i j))
  else
    (List.range d).flatMap fun i => (List.range d).filterMap fun j =>
      let x := m.get i j
      if x == 0 then none else some s!"  ρ[{sd.ket i}, {sd.ket j}] = {showExact x}"

/-- The input density matrix `ρ_in` (sparse, over the program-input register of dimension
`dIn`) of a specification, with a description; errors explain a length or range mismatch. -/
def inputState (spec : String) (sp : Spec) (inS : Side) (dIn : Nat) :
    Except String (List ((Nat × Nat) × QOmega) × String) :=
  match sp with
  | .basis k =>
    if k < dIn then .ok ([((k, k), 1)], s!"basis state #{k} = {inS.ket k}")
    else .error s!"--input '{spec}': basis index {k} out of range (the program-input register \
      has dimension {dIn}, so 0 ≤ k < {dIn})"
  | .qubits qs =>
    match inS.qubits with
    | none => .error s!"--input '{spec}': the program-input register (ports {inS.ports}) is not \
        a qubit register; use #k with 0 ≤ k < {dIn}"
    | some ls =>
      if qs.length != ls.length then
        .error (s!"--input '{spec}' gives {qs.length} qubit state(s), but the program has \
          {ls.length} input qubit(s)" ++
          (if ls.isEmpty then " (use --input \"\" or #0)" else s!": {" ".intercalate ls}"))
      else
        let kets := qs.map QubitState.ket
        .ok (qs.foldl (fun m q => kron 2 m q.rho) [((0, 0), 1)],
          if qs.isEmpty then "(no program input)" else
            " ⊗ ".intercalate kets ++ "  (" ++
              ", ".intercalate ((ls.zip kets).map fun (l, k) => s!"{l} = {k}") ++ ")")

/-- **The exact simulation report** for `--emit sim --input spec`.  `names` are the source
names of `main`'s parameters, `an?` the wire annotation when the circuit was lowered (for the
physical qubit numbers), `plusCheck` enables the `Examples.plusProb` cross-check (programs of
type `(Q ⊗ Q) ⊸ Q ⊗ Q`). -/
def simulate (art : Artifact Γ a) (names : List String) (spec : String)
    (an? : Option Qasm.Annot) (plusCheck : Bool) : Except String String := do
  let sp ← parseSpec spec
  let L := art.layout
  let inS := mkSide (((Qasm.inRoles art names).filter (·.1 == .program)).map (·.2))
    (ctxPorts true (Γ.map Ty.eraseBit) ++ a.eraseBit.ports false)
    (an?.map fun an => Qasm.qubitsOf an.inputs .program)
  let outS := mkSide (((Qasm.outRoles art).filter (·.1 == .program)).map (·.2))
    (ctxPorts false (Γ.map Ty.eraseBit) ++ a.eraseBit.ports true)
    (an?.map fun an => Qasm.qubitsOf an.outputs .program)
  let inQs := inS.qubits.getD []
  -- the input density matrix
  let (rhoIn, desc) ← inputState spec sp inS L.dIn
  -- the channel
  let cols := art.isometry (K := QOmega)
  let clean := Channel.clean cols
  let dOut := L.dOut
  let rho := outDensity dOut cols.toArray rhoIn
  let tr := trace dOut rho
  let outQs := outS.qubits
  let nOutQ := (outQs.getD []).length
  -- descriptions of the boundary
  let outName (k : Nat) : String :=
    let l := (outQs.getD []).getD k s!"#{k}"
    let p? := outS.phys.bind (·[k]?)
    let same := match p?, inS.phys with
      | some p, some ins =>
        match ins.findIdx? (· == p) with
        | some j => [s!"the same physical qubit as input {inQs.getD j "?"}"]
        | none => []
      | _, _ => []
    let parts := (p?.map (fun p => [s!"q[{p}]"])).getD [] ++ same
    if parts.isEmpty then l else s!"{l} ({", ".intercalate parts})"
  let inList := match inS.qubits with
    | some [] => "(none)"
    | some _ => ", ".intercalate ((List.range inQs.length).map inS.qubitName)
    | none => s!"{inS.order} (not a qubit register; dimension {L.dIn})"
  let outList := match outQs with
    | some [] => "(none)"
    | some qs => ", ".intercalate ((List.range qs.length).map outName)
    | none => s!"{outS.order} (not a qubit register; dimension {dOut})"
  let head :=
    ["Exact simulation of the synthesized channel on a concrete input (arithmetic in \
      ℚ(ζ₈) = ℚ(√2, i)).",
     s!"program inputs  : {inList}",
     s!"input state     : {desc}",
     s!"environment     : {art.nIn} α input(s) prepared in |1⟩; {art.nOut} ζ sink(s) traced \
       out (never measured)",
     s!"work register   : dimension {art.compiled.r} → {art.compiled.s}, starts in |0⟩; \
       returned to |0⟩ on every input basis state: {clean}",
     s!"program outputs : {outList}"] ++
    (if clean then [] else
      ["warning: the work register is not returned clean; ρ_out below also traces it out."])
  let matrix :=
    ["", s!"Output state ρ_out of the program wires ({dOut} × {dOut}, basis |{outS.order}⟩; \
      exact entries r + p√2 + i·(c + s√2) with r, p, c, s ∈ ℚ):"] ++ showMatrix outS dOut rho ++
    [s!"trace ρ_out = {showBoth tr}    Hermitian: {hermitian dOut rho}"]
  let zs := (List.range dOut).filter fun z => dOut ≤ 64 || rho.get z z != 0
  let probs :=
    ["", s!"Computational-basis outcome probabilities P(z), z = |{outS.order}⟩" ++
      (if dOut ≤ 64 then ":" else " (nonzero only):")] ++
    (let ks := zs.map fun z => s!"P({outS.ket z})"
     let kW := Qasm.maxLen ks
     (zs.zip ks).map fun (z, k) => s!"  {Qasm.padRight k kW} = {showBoth (rho.get z z)}") ++
    [s!"  sum of P(z) = {showBoth tr}"]
  let margs :=
    match outQs with
    | some qs =>
      if qs.isEmpty then [] else
      "" :: "Marginals of each output qubit (Z basis: P(0), P(1); X basis: P(+), P(−)):" ::
        (List.range qs.length).flatMap fun k =>
          let (p0, p1, pp, pm) := marginals nOutQ rho k
          [s!"  {outName k}:",
           s!"    Z basis: P(0) = {showBoth p0}    P(1) = {showBoth p1}",
           s!"    X basis: P(+) = {showBoth pp}    P(−) = {showBoth pm}"]
    | none => ["", "(per-qubit marginals need a qubit output register)"]
  -- cross-checks
  let choiCheck :=
    if L.dIn * dOut ≤ choiCheckLimit then
      let J : Dense := (Channel.choi dOut cols).toArray.map List.toArray
      let rho' := outDensityChoi dOut J rhoIn
      [s!"  ρ_out through the Choi matrix, Tr_in[(ρ_inᵀ ⊗ I) J]: " ++
        (if rho' == rho then "identical (exact)" else "MISMATCH")]
    else [s!"  (Choi cross-check skipped: dIn · dOut = {L.dIn * dOut} > {choiCheckLimit})"]
  let plus :=
    match sp, outQs with
    | .qubits [.plus, .zero], some [_, _] =>
      if plusCheck then
        let pp := Examples.plusProb cols
        let (_, _, mine, _) := marginals 2 rho 1
        [s!"  Examples.plusProb (P(+) of the second output qubit on input |+⟩|0⟩; for the \
          SWITCH this is the control) = {showExact pp}: " ++
          (if pp == mine then s!"agrees with P(+) of {outS.qubitName 1}" else "MISMATCH")]
      else []
    | _, _ => []
  pure ("\n".intercalate (head ++ matrix ++ probs ++ margs ++ ["", "Cross-checks:"] ++ choiCheck ++
    plus) ++ "\n")

/-- The report of `--emit sim` without `--input`: cleanliness of the work register and the
exact Choi matrix (plus `Examples.plusProb` for programs of type `(Q ⊗ Q) ⊸ Q ⊗ Q`). -/
def choiReport (art : Artifact Γ a) (plusCheck : Bool) : String :=
  let cols := art.isometry (K := QOmega)
  let ch := Channel.choi art.layout.dOut cols
  "\n".intercalate (
    [s!"work register returned clean: {Channel.clean cols}",
     s!"Choi matrix ({ch.length} × {ch.length}), exact entries in ℚ(ζ₈):"] ++
    ch.map (fun row => "  " ++ " ".intercalate (row.map showOmega)) ++
    (if plusCheck then
      [s!"P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: \
        {showOmega (Examples.plusProb cols)}"]
     else [])) ++ "\n"

end Simulate

end Qif
