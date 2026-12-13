import Qif

open Qif Qif.Examples

/-- `mux c X H`, with the canonical `++` split. -/
def choose : Term .q [Q] (.seq (.arr Q Q) Q) :=
  .mux' (.varQ Q) (.gate .x) (.gate .h)

/-- `await (let h ◁ q = choose c in (h x ◁ q))`, with canonical `++` splits. -/
def applyChosen : Term .q [Q, Q] (.tensor Q Q) :=
  .awaitQ (a := Q) rfl
    (.letSeq' choose (.app' (.varQ (.arr Q Q)) (.varQ Q)) (.varQ Q))

/-- The same program with explicit `Split`s. -/
def applyChosen' : Term .q [Q, Q] (.tensor Q Q) :=
  .awaitQ (a := Q) rfl
    (.letSeq (.left (.right .nil)) (.left .nil)
      (.mux (.left .nil) (.varQ Q) (.gate .x) (.gate .h))
      (.app (.left (.right .nil)) (.varQ (.arr Q Q)) (.varQ Q))
      (.varQ Q))

example : Ty.fo (.arr Q Q) = false := rfl
example : inputs [Q, sink] .one = [2] := rfl
example : outputs [Q, sink] .one = [2] := rfl
example : Circuit (inputs [Q, Q] (.tensor Q Q)) (outputs [Q, Q] (.tensor Q Q)) :=
  muxGate .x .h

/-- Probability as a decimal string (`QOmega` with rational real part). -/
def showProb (p : QOmega) : String := s!"{p.a}"

def report (name : String) (art? : Except String (CompiledProgram [Q, Q] (.tensor Q Q))) : IO Unit := do
  match art? with
  | .error e => IO.println s!"{name}: compilation FAILED: {e}"
  | .ok art =>
    let cols := art.isometry (K := QOmega)
    IO.println s!"{name}: neg. cuts = {art.body.negCuts}, nodes = {art.compiled.size}, \
      records = {art.compiled.circ.records}, prep = {art.compiled.z}, \
      env = {art.nIn} α / {art.nOut} ζ"
    IO.println s!"  Choi = SWITCH: {decide (art.choi = switchChoi)}, \
      P(+) = {showProb (plusProb cols)}, swapped sinks P(+) = {showProb (plusProb (swapSinks cols))}"

/-- The ported Python regressions: exact check of `compileQ` and `compileQ ∘ simplify`. -/
def regressions : IO Unit := do
  let mut ok := true
  for c in Regression.cases do
    let (k, k') := c.negCuts
    let r := c.check false
    let r' := c.check true
    ok := ok && r && r'
    IO.println s!"  {c.name}: compile = {r}, simplify+compile = {r'}, neg. cuts {k} -> {k'}"
  let bad := Regression.fnSwitchWrong.check false || Regression.fnSwitchWrong.check true
  IO.println s!"  negative control (SWITCH, wrong order) rejected: {!bad}"
  IO.println s!"regressions: {if ok && !bad then "all pass" else "FAILURE"} \
    ({Regression.cases.length} cases × 2 pipelines)"

def whileSwitchSource : String :=
  "def F : Q ⊸ Q =\n" ++
  "  while (x : Q) =>\n" ++
  "    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)\n\n" ++
  "def main : Q ⊗ Q ⊸ Q ⊗ Q = λ(c ⊗ x).\n" ++
  "  let f = F in\n" ++
  "  embed {\n" ++
  "    let h ◁ q =\n" ++
  "      qif c then (λy. f (Z y)) else (λy. Z (f y))\n" ++
  "    in (h x ◁ q)\n" ++
  "    |> await\n" ++
  "  }\n"

/-- Exercise `while_switch` on `|+⟩ ⊗ |0⟩` through round 8 (coherent vs measured wait site). -/
def whileSwitchSmoke : IO Unit := do
  match Frontend.elabProgram none whileSwitchSource >>= (While.compileWhile ·) with
  | .error e => IO.println s!"while SWITCH: FAILED: {e}"
  | .ok w =>
    let plus0 : List (Nat × QOmega) := [(0, CliffordT.invSqrt2), (2, CliffordT.invSqrt2)]
    let r := While.CSim.run w 8 (While.CSim.initVec w plus0) none
    let rm := While.CSim.run w 8 (While.CSim.initVec w plus0) (some 0)
    let halted := (While.CSim.haltSums r).getLastD 0
    let pending := While.CSim.pendingMass r
    let plus8 := (While.CSim.plusSums w r 1).getLastD 0
    let meas8 := (While.CSim.plusSums w rm 1).getLastD 0
    let cond := QOmega.ofRat (1 / halted.a) * plus8
    IO.println s!"while SWITCH (rounds 0..8): halted = {showProb halted}, pending = {showProb pending}, \
      P(+ ≤ 8) = {showProb plus8}, P(+ | returned) = {showProb cond}, \
      measured-sites P(+ ≤ 8) = {showProb meas8}"

def main : IO Unit := do
  IO.println s!"mux + apply: {inputs [Q, Q] (.tensor Q Q)} -> {outputs [Q, Q] (.tensor Q Q)}"
  IO.println s!"environment sink: {inputs [sink] .one} -> {outputs [sink] .one}"
  match compileQ defaultFuel applyChosen, compileQ defaultFuel applyChosen' with
  | .ok v, .ok v' =>
    IO.println s!"applyChosen: neg. cuts = {applyChosen.negCuts} -> \
      {(simplify (t := applyChosen)).negCuts} after simplify, machine steps = \
      {(normalize applyChosen).steps defaultFuel}, nodes = {v.size}, prep = {v.z}, \
      records = {v.circ.records} (explicit splits: {v'.circ.records})"
  | _, _ => IO.println "applyChosen: compilation FAILED"
  report "SWITCH dilate → compile" switchRaw
  report "SWITCH dilate → simplify → compile" switchSimp
  regressions
  whileSwitchSmoke
