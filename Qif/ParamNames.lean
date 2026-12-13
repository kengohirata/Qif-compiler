import Qif.Frontend
import Qif.Qasm

/-!
# Source-level names of the parameters of `main` (driver helper, no proof)

The compiled circuit of `def main = λ(c ⊗ x). …` takes the parameter ports `(A ⊸ B)♯⁻ = A♯⁺ ++ B♯⁻`
as program inputs.  The elaborated `Program` does not keep binder names, so the printers would
label these ports `arg.0, arg.1, …`.  `mainParamLabels` re-parses the source and reads the
names off the λ-patterns of `main`: here `c` and `x`.  It is purely cosmetic (labels in the
OpenQASM header, the diagrams and the simulator report) and falls back to `[]` (default labels)
whenever the pattern does not match the elaborated type.
-/

namespace Qif.Frontend

/-- Labels of the positive ports of a value of type `a` bound by the pattern `p`, if the shape
of the pattern matches the type: a variable `x` binds all ports of `a` (`x`, or `x.j` for
several ports), `(p ⊗ q)` a tensor, `()` the unit type. -/
def patLabels : Pat → Ty → Option (List String)
  | .var x _ _, a => some (Qasm.portLabels (identStr x) (a.eraseBit.ports true))
  | .unit _, .one => some []
  | .pair p q _, .tensor a b =>
    match patLabels p a, patLabels q b with
    | some l, some r => some (l ++ r)
    | _, _ => none
  | _, _ => none

/-- Labels of the negative ports of `a` for a (curried) abstraction `t : a`: `λp. u` at
`a = A ⊸ B` names the ports `A♯⁺` after `p`, then continues with `u : B`.  Stops at the first
subterm that is not an abstraction; the remaining ports keep their default labels. -/
def lamLabels : STerm → Ty → List String
  | .lam p u _, .arr a b =>
    match patLabels p a with
    | some l => l ++ lamLabels u b
    | none => []
  | .annot t _ _, a => lamLabels t a
  | _, _ => []

/-- Source-level labels of the parameter ports of `main` (elaborated type `ty`), in port order;
`[]` when the source cannot be parsed or `main` is not an abstraction. -/
def mainParamLabels (src : String) (ty : Ty) : List String :=
  match parseSource src with
  | .ok sp =>
    match sp.defs.find? (·.name == mainIdent) with
    | some d => lamLabels d.body ty
    | none => []
  | .error _ => []

end Qif.Frontend
