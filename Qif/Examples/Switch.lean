import Qif.Channel
import Qif.Algebra.QOmega

/-!
# The quantum SWITCH of two dephasers (QC-QC / LICS integration test)

Python reference: `python/qcqc_bridge.py`.  In C-mode, with closed globals

* `Dz = λu. if meas u then ket 1 else ket 0`  (Z-dephaser: measure and re-prepare),
* `Dx = λu. H (Dz (H u))`                     (X-dephaser, using the global `Dz`),

the open program over `c x : 2` is

```
let f = Dz in let g = Dx in
embed (await (let h ◁ q = mux c (λy. f (g y)) (λy. g (f y)) in (h x ◁ q)))
```

The local linear names `f`, `g` are bound **once**, outside the coherent conditional, and used in
both arms in opposite orders.  The output is `target ⊗ control`.  The expected channel has Kraus
operators `K_ij = |0⟩⟨0| ⊗ F_i G_j + |1⟩⟨1| ⊗ G_j F_i` (control first), `F_i = |i⟩⟨i|`,
`G_j = H|j⟩⟨j|H`.
-/

namespace Qif.Examples

open Term

/-- `End(2)`. -/
abbrev END : Ty := .arr Q Q

/-- The Z-dephaser `λu. if meas u then |1⟩ else |0⟩`. -/
def dz : Term .c [] END :=
  .lam (.cif rfl (Split.allLeft [Q]) (.app' .meas (.varC Q)) (.ket false) (.ket true))

/-- The Hadamard gate as a C-mode value. -/
def hadC : Term .c [] END := embedQ (.gate .h)

/-- The global environment. `Dx` uses the global `Dz` (a fresh instantiation). -/
def globals : GEnv :=
  [⟨"Dz", END, dz⟩,
   ⟨"Dx", END, .lam (.app' hadC (.app' (.glob "Dz" dz) (.app' hadC (.varC Q))))⟩]

/-- `Dx` instantiated from the environment. -/
def dx : Term .c [] END :=
  .lam (.app' hadC (.app' (.glob "Dz" dz) (.app' hadC (.varC Q))))

theorem globals_dx : globals.inst? "Dx" END = some (.glob "Dx" dx) := rfl

/-- The coherent part, over `[g, f, c, x]`: `await (let h ◁ q = mux c F G in (h x ◁ q))`. -/
def switchQ : Term .q [END, END, Q, Q] (.tensor Q Q) :=
  .awaitQ rfl <|
    .letSeq (.left (.left (.left (.right .nil)))) (.left .nil)
      (.mux (.right (.right (.left .nil))) (varQ Q)
        -- arm 0 (control |0⟩): λy. f (g y)
        (.lam (.app (.right (.right (.left .nil))) (varQ END)
          (.app (.right (.left .nil)) (varQ END) (varQ Q))))
        -- arm 1 (control |1⟩): λy. g (f y)
        (.lam (.app (.right (.left (.right .nil))) (varQ END)
          (.app (.right (.left .nil)) (varQ END) (varQ Q)))))
      (.app (.left (.right .nil)) (varQ END) (varQ Q))
      (varQ Q)

/-- The SWITCH program: `let f = Dz in let g = Dx in embed switchQ` over `[c, x]`. -/
def switchC : Term .c [Q, Q] (.tensor Q Q) :=
  .app (Split.allLeft _)
    (.lam (.app (Split.allLeft _) (.lam (embedQ switchQ)) (.glob "Dx" dx)))
    (.glob "Dz" dz)

/-- The program record. -/
def switchProgram : Program := { globals, ctx := [Q, Q], ty := .tensor Q Q, main := switchC }

/-- `dilate → compile` (no simplification: three higher-order closures). -/
def switchRaw : Except String (CompiledProgram [Q, Q] (.tensor Q Q)) :=
  pipeline { simplify := false } switchC

/-- `dilate → simplify → compile` (no closures). -/
def switchSimp : Except String (CompiledProgram [Q, Q] (.tensor Q Q)) :=
  pipeline { simplify := true } switchC

open CliffordT in
/-- Hadamard entries. -/
def hEntry (i j : Nat) : QOmega := if i = 1 ∧ j = 1 then -invSqrt2 else invSqrt2

/-- `F_i = |i⟩⟨i|`. -/
def fMat (i a b : Nat) : QOmega := if a = i ∧ b = i then 1 else 0

/-- `G_j = H |j⟩⟨j| H`. -/
def gMat (j a b : Nat) : QOmega := hEntry a j * hEntry j b

/-- 2×2 product. -/
def mul2 (m n : Nat → Nat → QOmega) (a b : Nat) : QOmega := m a 0 * n 0 b + m a 1 * n 1 b

/-- The SWITCH Kraus operators `K_k`, `k = 2i + j`, from inputs `(c, x)` (index `2c + x`) to
outputs `(target, control)` (index `2t + c`). -/
def switchKraus (k o i : Nat) : QOmega :=
  let fi := fMat (k / 2); let gj := gMat (k % 2)
  let c := i / 2; let x := i % 2; let t := o / 2; let c' := o % 2
  if c ≠ c' then 0 else if c = 0 then mul2 fi gj t x else mul2 gj fi t x

/-- The theoretical SWITCH Choi matrix. -/
def switchChoi : List (List QOmega) := Channel.choiOfKraus 4 4 4 switchKraus

open CliffordT in
/-- `|+⟩ ⊗ |0⟩` on `(c, x)`. -/
def plusZero : List (Nat × QOmega) := [(0, invSqrt2), (2, invSqrt2)]

/-- `I_target ⊗ |+⟩⟨+|_control` on outputs `(t, c)`. -/
def plusProj (o' o : Nat) : QOmega :=
  if o' / 2 = o / 2 then ofRat (1 / 2) else 0

/-- `P(control = +)` on input `|+⟩|0⟩`. -/
def plusProb (cols : List (Column QOmega)) : QOmega :=
  Channel.expect (Channel.outState cols plusZero) plusProj

/-- Deliberate corruption: in the control-`|0⟩` branch, exchange the two dephasers'
environment-sink blocks (3 sinks each), i.e. store records by call time instead of by channel. -/
def swapSinks (cols : List (Column QOmega)) : List (Column QOmega) :=
  cols.map fun col => col.map fun e =>
    if e.1.2 % 2 = 0 then ((e.1.1 % 8 * 8 + e.1.1 / 8, e.1.2), e.2) else e

end Qif.Examples
