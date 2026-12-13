import Qif.Channel
import Qif.Algebra.QOmega

/-!
# Ports of the Python compiler regressions (`python/qif_machine.py`, `regression()`)

Each case is a Q-mode term with an exact expected matrix over `ℚ(ζ₈)`.  `Case.check` compiles the
term (optionally after `simplify`) with the machine compiler (`compileQ`), simulates the circuit
exactly with its preparation qubits in `|0⟩` and compares every column with the target.  There is
no work register: the preparation qubits of the injections are consumed by the circuit.

All types are qubit registers (`qreg k`, `Q = qreg 1`).  The qudit cases of the Python file are
ported to registers: `inj₂₃` becomes `inj 1 2 : Q ⊸ qreg 2` (zero extension), `2 ⊗ 2 ≅ 4`
becomes `Q ⊗ Q ≅ qreg 2`, and the cast below an arrow (a derived form, not a primitive) becomes a
first-order regrouping.  The random unitaries `F`, `G` of the Python file are replaced by the non-commuting exact gates
`F = H`, `G = T`; the random two-qubit gate by `CX`; `iF` by the pair `Y = i·XZ`.  Port
conventions are those of `Qif.Circuit.Ports` (context first, then the type; `A ⊸ B` has positive
ports `A⁻ B⁺`), which agree with the Python layout on all cases below except `interchange`, whose
expected matrix is the port permutation it induces here.  The Python `qcase` (qudit sectors) case
has no counterpart in the syntax.
-/

namespace Qif.Examples.Regression

open Term CliffordT

/-- `End(2)`. -/
abbrev QQ : Ty := .arr Q Q
/-- A two-qubit register. -/
abbrev R2 : Ty := .qreg 2
/-- A three-qubit register. -/
abbrev R3 : Ty := .qreg 3

/-! ## Dense expected matrices `(row, column) ↦ entry` -/

/-- Dense matrices. -/
abbrev Dense := Nat → Nat → QOmega

/-- Rectangular identity. -/
def eyeD : Dense := fun o i => if o = i then 1 else 0
/-- `X`. -/
def xD : Dense := fun o i => if o + i = 1 then 1 else 0
/-- `Y = [[0, -i], [i, 0]]`. -/
def yD : Dense := fun o i => if o = 1 ∧ i = 0 then iu else if o = 0 ∧ i = 1 then -iu else 0
/-- `Z`. -/
def zD : Dense := fun o i => if o = i then (if o = 0 then 1 else -1) else 0
/-- `H`. -/
def hD : Dense := fun o i => if o = 1 ∧ i = 1 then -invSqrt2 else invSqrt2
/-- `T`. -/
def tD : Dense := fun o i => if o = i then (if o = 0 then 1 else ω) else 0
/-- `CX`, control first. -/
def cxD : Dense := fun o i => if o = 2 * (i / 2) + (i % 2 + i / 2) % 2 then 1 else 0
/-- Product over an inner dimension `n`. -/
def mulD (n : Nat) (A B : Dense) : Dense := fun o i =>
  (List.range n).foldr (fun k acc => A o k * B k i + acc) 0
/-- `I₂ ⊗ A` for a qubit matrix `A`. -/
def idTensor (A : Dense) : Dense := fun o i => if o / 2 = i / 2 then A (o % 2) (i % 2) else 0
/-- Python `mux(a, b)`: inputs `(control, target)` with `nIn` target values, outputs
`(target, control)`. -/
def muxD (nIn : Nat) (A B : Dense) : Dense := fun o i =>
  let c := i / nIn
  if o % 2 ≠ c then 0 else if c = 0 then A (o / 2) (i % nIn) else B (o / 2) (i % nIn)
/-- A permutation matrix `o = σ i`. -/
def permD (σ : Nat → Nat) : Dense := fun o i => if o = σ i then 1 else 0

/-! ## Test cases -/

/-- A regression case. -/
structure Case where
  name : String
  {Γ : Ctx}
  {a : Ty}
  term : Term .q Γ a
  target : Dense

/-- Compile (after `simplify` if asked) and compare exactly with the target. -/
def Case.check (c : Case) (simp : Bool) : Bool :=
  match compileQ defaultFuel (if simp then simplify (t := c.term) else c.term) with
  | .ok v => v.check c.target
  | .error _ => false

/-- Negative cut ports (`Term.negCuts`) before / after `simplify`. -/
def Case.negCuts (c : Case) : Nat × Nat := (c.term.negCuts, (simplify (t := c.term)).negCuts)

/-- `F = H`, `G = T`. -/
def F : Term .q [] QQ := .gate .h
def G : Term .q [] QQ := .gate .t

/-- `(λf. f x) G`. -/
def higherBeta : Case :=
  { name := "higher-order beta", target := tD
    term := (.app' (.lam (.app' (varQ QQ) (varQ Q))) G : Term .q [Q] Q) }

/-- `inj 1 2 x`: `|i⟩ ↦ |0 i⟩` (one preparation qubit). -/
def injection : Case :=
  { name := "injection 1 to 2", target := eyeD
    term := (.app' (inj' 1 2) (varQ Q) : Term .q [Q] R2) }

/-- `let () = () in cast (x, y)`. -/
def castUnit : Case :=
  { name := "cast and unit", target := eyeD
    term := (.letUnit (Split.allRight _) .unit
      (.app' (cast' (.tensor Q Q) R2) (.pair' (varQ Q) (varQ Q))) : Term .q [Q, Q] R2) }

/-- `cast : qreg 2 ⊗ Q ⊸ Q ⊗ qreg 2` (a regrouping: the identity on the three qubits). -/
def castArrow : Case :=
  { name := "cast between registers", target := eyeD
    term := (cast' (.tensor R2 Q) (.tensor Q R2) : Term .q [] _) }

/-- `await (let f ◁ q = mux c (λy. G (F y)) (λy. F (G y)) in (f x ◁ q))`. -/
def fnSwitch : Case :=
  { name := "function-valued SWITCH"
    target := muxD 2 (mulD 2 tD hD) (mulD 2 hD tD)
    term := (.awaitQ rfl (.letSeq'
      (.mux' (varQ Q) (.lam (.app' G (.app' F (varQ Q)))) (.lam (.app' F (.app' G (varQ Q)))))
      (.app' (varQ QQ) (varQ Q)) (varQ Q)) : Term .q [Q, Q] (.tensor Q Q)) }

/-- Routing of the open SWITCH: inputs `(c, f⁺, g⁺, x)`, outputs `(f⁻, g⁻, result, c)`. -/
def openRoutes (i : Nat) : Nat :=
  let bit := i / 8; let fo := i / 4 % 2; let go := i / 2 % 2; let t := i % 2
  if bit = 0 then t * 8 + fo * 4 + go * 2 else go * 8 + t * 4 + fo * 2 + 1

/-- `mux c (λx. g (f x)) (λx. f (g x))` over free `f g : 2 ⊸ 2`. -/
def openSwitch : Case :=
  { name := "open SWITCH / 16 inputs", target := permD openRoutes
    term := (.mux' (varQ Q)
      (.lam (.app (.right (.right (.left .nil))) (varQ QQ)
        (.app (.right (.left .nil)) (varQ QQ) (varQ Q))))
      (.lam (.app (.right (.left (.right .nil))) (varQ QQ)
        (.app (.right (.left .nil)) (varQ QQ) (varQ Q)))) : Term .q [Q, QQ, QQ] (.seq QQ Q)) }

/-- `let (f, g) = (F, G) in await (mux c (g (f x)) (f (g x)))`. -/
def twoPending : Case :=
  { name := "SWITCH / two pending ports"
    target := muxD 2 (mulD 2 tD hD) (mulD 2 hD tD)
    term := (.letPair (Split.allRight _) (.pair' F G)
      (.awaitQ rfl (.mux (.right (.right (.left (.right .nil)))) (varQ Q)
        (.app (.right (.left (.right .nil))) (varQ QQ) (.app' (varQ QQ) (varQ Q)))
        (.app' (varQ QQ) (.app' (varQ QQ) (varQ Q))))) : Term .q [Q, Q] (.tensor Q Q)) }

/-- `mux c (Y x) (X (Z x))`: arms differ by the relative phase `i`. -/
def relPhase : Case :=
  { name := "relative phase", target := muxD 2 yD (mulD 2 xD zD)
    term := (.mux' (varQ Q) (.app' (.gate .y) (varQ Q) : Term .q [Q] Q)
      (.app' (.gate .x) (.app' (.gate .z) (varQ Q))) : Term .q [Q, Q] (.seq Q Q)) }

/-- `mux c (inj 1 3 x) (inj 2 3 (inj 1 2 x))`. -/
def unequalWork : Case :=
  { name := "unequal branch work", target := muxD 2 eyeD eyeD
    term := (.mux' (varQ Q) (.app' (inj' 1 3) (varQ Q) : Term .q [Q] R3)
      (.app' (inj' 2 3) (.app' (inj' 1 2) (varQ Q))) : Term .q [Q, Q] (.seq R3 Q)) }

/-- `await (let j ◁ q = mux c (inj 1 3) (λx. inj 2 3 (inj 1 2 (G x))) in (j x ◁ q))`. -/
def paddedArms : Case :=
  { name := "higher-order padded arms", target := muxD 2 eyeD (mulD 2 eyeD tD)
    term := (.awaitQ rfl (.letSeq'
      (.mux' (varQ Q) (inj' 1 3 : Term .q [] (.arr Q R3))
        (.lam (.app' (inj' 2 3) (.app' (inj' 1 2) (.app' G (varQ Q))))))
      (.app' (varQ (.arr Q R3)) (varQ Q)) (varQ Q)) : Term .q [Q, Q] (.tensor R3 Q)) }

/-- `await (let f ◁ q = expose (λx. let (p, q) = CX (x, y) in (p ◁ q)) in (f x ◁ G q))`. -/
def exposeMemory : Case :=
  { name := "expose with memory", target := mulD 4 (idTensor tD) cxD
    term := (.awaitQ rfl (.letSeq (.right (.left .nil)) (.left .nil)
      (.expose rfl (.lam (.letPair (Split.allLeft _) (.app' (.gate .cx) (.pair' (varQ Q) (varQ Q)))
        (.seq' (varQ Q) (varQ Q)))))
      (.app' (varQ QQ) (varQ Q)) (.app' G (varQ Q))) : Term .q [Q, Q] (.tensor Q Q)) }

/-- `await (assocR (assocL ((a ◁ b) ◁ d)))`. -/
def assocAwait : Case :=
  { name := "assoc / await", target := eyeD
    term := (.awaitQ rfl (.assocR (.assocL (.seq' (.seq' (varQ Q) (varQ R2)) (varQ Q)))) :
      Term .q [Q, R2, Q] (.tensor (.seq Q R2) Q)) }

/-- Input `(a, c, b, d)` (dims `2 2 4 2`) to output `(a, b, c, d)`. -/
def interchRoutes (i : Nat) : Nat :=
  let a := i / 16; let c := i / 8 % 2; let b := i / 2 % 4; let d := i % 2
  ((a * 4 + b) * 2 + c) * 2 + d

/-- `interch ((a ◁ c), (b ◁ d))`. -/
def interchange : Case :=
  { name := "interchange", target := permD interchRoutes
    term := (.interch (.pair' (.seq' (varQ Q) (varQ Q)) (.seq' (varQ R2) (varQ Q))) :
      Term .q [Q, Q, R2, Q] (.seq (.tensor Q R2) (.tensor Q Q))) }

/-- `(λh. h G) (λf. f x)`: arrow polarity flips twice. -/
def nestedArrow : Case :=
  { name := "nested arrow", target := tD
    term := (.app' (.lam (.app' (varQ (.arr QQ Q)) G)) (.lam (.app' (varQ QQ) (varQ Q))) :
      Term .q [Q] Q) }

/-- `(λj. j x) (inj 1 2)`. -/
def rectCut : Case :=
  { name := "rectangular function cut", target := eyeD
    term := (.app' (.lam (.app' (varQ (.arr Q R2)) (varQ Q))) (inj' 1 2) : Term .q [Q] R2) }

/-- `await (let h ◁ q = mux c X H in (h x ◁ q))` (the smoke example). -/
def muxApply : Case :=
  { name := "mux + apply", target := muxD 2 xD hD
    term := (.awaitQ rfl (.letSeq' (.mux' (varQ Q) (.gate .x) (.gate .h))
      (.app' (varQ QQ) (varQ Q)) (varQ Q)) : Term .q [Q, Q] (.tensor Q Q)) }

/-- All cases. -/
def cases : List Case :=
  [higherBeta, injection, castUnit, castArrow, fnSwitch, openSwitch, twoPending, relPhase,
   unequalWork, paddedArms, exposeMemory, assocAwait, interchange, nestedArrow, rectCut, muxApply]

/-- Negative control: the function-valued SWITCH with the two orders exchanged in the target
(`F G` vs `G F`) must be **rejected** by the exact check. -/
def fnSwitchWrong : Case :=
  { fnSwitch with name := "SWITCH, wrong order (must fail)"
                  target := muxD 2 (mulD 2 hD tD) (mulD 2 tD hD) }

/-- `await` of a function is ill-typed: the side condition of `Term.awaitQ` fails. -/
theorem await_function_rejected : (QQ).fo = false := rfl

end Qif.Examples.Regression
