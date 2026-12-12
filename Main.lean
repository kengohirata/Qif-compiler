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

def report (name : String) (art : Artifact [Q, Q] (.tensor Q Q)) : IO Unit := do
  let cols := art.isometry (K := QOmega)
  IO.println s!"{name}: closures = {art.body.closures}, records = {art.compiled.circ.records}, \
    work = {art.compiled.r} -> {art.compiled.s}, env = {art.nIn} α / {art.nOut} ζ"
  IO.println s!"  clean = {art.clean (K := QOmega)}, Choi = SWITCH: {decide (art.choi = switchChoi)}, \
    P(+) = {showProb (plusProb cols)}, swapped sinks P(+) = {showProb (plusProb (swapSinks cols))}"

/-- The ported Python regressions: exact check of `compile` and `compile ∘ simplify`. -/
def regressions : IO Unit := do
  let mut ok := true
  for c in Regression.cases do
    let (k, k') := c.closures
    let r := c.check false
    let r' := c.check true
    ok := ok && r && r'
    IO.println s!"  {c.name}: compile = {r}, simplify+compile = {r'}, closures {k} -> {k'}"
  let bad := Regression.fnSwitchWrong.check false || Regression.fnSwitchWrong.check true
  IO.println s!"  negative control (SWITCH, wrong order) rejected: {!bad}"
  IO.println s!"regressions: {if ok && !bad then "all pass" else "FAILURE"} \
    ({Regression.cases.length} cases × 2 pipelines)"

def main : IO Unit := do
  IO.println s!"mux + apply: {inputs [Q, Q] (.tensor Q Q)} -> {outputs [Q, Q] (.tensor Q Q)}"
  IO.println s!"environment sink: {inputs [sink] .one} -> {outputs [sink] .one}"
  let v := compile applyChosen
  let v' := compile applyChosen'
  IO.println s!"applyChosen: closures = {applyChosen.closures} -> {(simplify (t := applyChosen)).closures} \
    after simplify, work = {v.r} -> {v.s}, records = {v.circ.records} (explicit splits: {v'.circ.records})"
  report "SWITCH dilate → compile" switchRaw
  report "SWITCH dilate → simplify → compile" switchSimp
  regressions
