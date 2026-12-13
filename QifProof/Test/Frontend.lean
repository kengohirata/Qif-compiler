import Qif.Frontend
import Qif.Examples.Switch

/-!
# Kernel-checked frontend tests (`docs/architecture-plan.md` §12.3–§12.4)

Every test is a theorem proved by `decide +kernel` (or by rewriting with such theorems): the
kernel itself runs the whole frontend — UTF-8 decoding of the string literal, lexing, parsing,
inference, construction of the intrinsic derivation — and, for the positive SWITCH tests, the
compiler (`dilate`, `simplify`, `compile`) and the exact simulator.  No compiled code is
trusted: every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

The source literals are identical to the files under `examples/` (checked at build time by the
`#eval` at the end of this file, which reads the files; it is not part of any proof).

* **SWITCH (`examples/switch.qif`, the opening program of `docs/qcqc-qif-design.md`).**  It
  elaborates to a closed `main : (Q ⊗ Q) ⊸ Q ⊗ Q` whose coherent part is *the very derivation*
  `Qif.Examples.switchQ` written by hand (same tree, same `Split`s); both pipelines give the
  SWITCH Choi matrix, return the work register clean and give `P(+) = 3/4`.  The unsimplified
  pipeline produces the same isometry as the simplified one (`switch_raw_eq_simp`), so its facts
  follow by rewriting.
* **Dialects.**  `lics` and `new` give mirrored `mux` arms; a `#dialect` directive is honoured;
  `qcqc` turns a first-order `qif` into `swap (await (mux …)) : 2 ⊗ P` and rejects a
  higher-order one.
* **Negative tests.**  Each erroneous program is rejected with the expected error kind.

Measured kernel times (Apple silicon, `lake env lean`, theorem by theorem): `switch_raw_eq_simp`
≈ 45 s, each `switch_simp_*` channel check ≈ 7 s, every other theorem ≤ 2 s.
-/

namespace Qif.Frontend.Test

open Qif Qif.Examples Qif.Frontend

set_option maxRecDepth 100000

/-! ## Sources -/

/-- `examples/switch.qif`: verbatim the §1 program of `docs/qcqc-qif-design.md` (new dialect). -/
def switchSrc : String := "def Dz = λu. if meas u then |1⟩ else X |1⟩
def Dx = λu. let d = Dz in H (d (H u))

def main = λ(c ⊗ x).
  let f = Dz in
  let g = Dx in
  embed {
    let h ◁ q =
      qif c then (λy. g (f y)) else (λy. f (g y))
    in (h x ◁ q)
    |> await
  }
"

/-- `examples/switch_lics.qif`: the same SWITCH in the LICS dialect (branches swapped). -/
def switchLicsSrc : String := "#dialect lics
-- The SWITCH of examples/switch.qif in the LICS dialect: `then` is arm 0 (control |0⟩),
-- so the two branches are written in the other order.  Same derivation as switch.qif.
def Dz = λu. if meas u then |1⟩ else X |1⟩
def Dx = λu. let d = Dz in H (d (H u))

def main = λ(c ⊗ x).
  let f = Dz in
  let g = Dx in
  embed {
    let h ◁ q =
      qif c then (λy. f (g y)) else (λy. g (f y))
    in (h x ◁ q)
    |> await
  }
"

/-- `examples/switch_ascii.qif`: the same SWITCH with ASCII tokens and type annotations. -/
def switchAsciiSrc : String := "-- The SWITCH of examples/switch.qif written with the ASCII alternatives
-- (\\ or fun for λ, * for ⊗, <| for ◁, -o for ⊸, |1> for |1⟩).
def Dz : Q -o Q = \\u. if meas u then |1> else X |1>
def Dx : Q -o Q = fun u => let d = Dz in H (d (H u))

def main : Q * Q -o Q * Q = fun (c * x) =>
  let f = Dz in
  let g = Dx in
  embed {
    let h <| q =
      qif c then (\\y. g (f y)) else (\\y. f (g y))
    in (h x <| q)
    |> await
  }
"

/-- `examples/choose_gate.qif`. -/
def chooseGateSrc : String := "-- Coherently choose a gate: control |1⟩ applies X (then), control |0⟩ applies H (else).
-- Input (c, x), output (target, control).
def main = λ(c ⊗ x). embed { let h ◁ q = qif c then X else H in (h x ◁ q) |> await }
"

/-- `examples/qcqc_choose.qif`. -/
def qcqcChooseSrc : String := "#dialect qcqc
-- A first-order qif in the dialect of the QC-QC arXiv paper: the result is 2 ⊗ P
-- (control first), elaborated as swap (await (mux c (H x) (X x))).
def main = λ(c ⊗ x). embed { qif c then X x else H x }
"

/-- `examples/dephase.qif`. -/
def dephaseSrc : String := "-- The Z-dephaser: measure and re-prepare (classical if on the outcome).
def main = λu. if meas u then |1⟩ else |0⟩
"

/-- `examples/bell.qif`. -/
def bellSrc : String := "-- A Bell pair, prepared purely inside Q-mode (|0⟩ is inj 1 2 (cast ()) there).
def main : Q ⊗ Q = embed { CX (H |0⟩ ⊗ |0⟩) }
"

/-- `examples/bad/premature_await.qif`. -/
def badPrematureAwait : String := "-- PrematureAwait: the left component of qif c then X else I has type Q ⊸ Q (not first-order).
def main = λc. embed { await (qif c then X else I) }
"

/-- `examples/bad/branch_mismatch.qif`. -/
def badBranchMismatch : String := "-- BranchResourceMismatch: the then branch consumes g and f, the else branch only f.
def Dz = λu. if meas u then |1⟩ else X |1⟩
def Dx = λu. let d = Dz in H (d (H u))

def main = λ(c ⊗ x).
  let f = Dz in
  let g = Dx in
  embed {
    let h ◁ q =
      qif c then (λy. g (f y)) else (λy. f y)
    in (h x ◁ q)
    |> await
  }
"

/-- `examples/bad/unused.qif`. -/
def badUnused : String := "-- LinearUnused: y is never used.
def main = λ(x ⊗ y). x
"

/-- `examples/bad/duplicate.qif`. -/
def badDuplicate : String := "-- LinearDuplicate: x is used twice (no cloning).
def main = λx. embed { CX (x ⊗ x) }
"

/-- `examples/bad/bool_in_embed.qif`. -/
def badBoolInEmbed : String := "-- BoolInQMode: the measurement outcome b : Bool cannot enter Q-mode.
def main = λu. let b = meas u in embed { b }
"

/-- `examples/bad/meas_in_embed.qif`. -/
def badMeasInEmbed : String := "-- MeasInQMode: meas is a C-mode operation.
def main = λu. embed { meas u }
"

/-- `examples/bad/higher_order_cif.qif`. -/
def badHigherOrderCif : String := "-- HigherOrderCif: a classical if must have a first-order result (here Q ⊸ Q).
def main = λu. if meas u then X else H
"

/-- `examples/bad/seq_binder.qif`. -/
def badSeqBinder : String := "-- SeqBinderMisuse: q (right of ◁) is used in the left component of the body.
def main = λc. embed { let h ◁ q = qif c then X else H in (q ◁ h) }
"

/-- `examples/bad/qcqc_higher_order.qif`. -/
def badQcqcHigherOrder : String := "#dialect qcqc
-- DialectError: the QC-QC arXiv paper's qif is first-order; here the branches are Q ⊸ Q.
def main = λc. embed { qif c then X else H }
"

/-! ## Observations of the frontend and of the compiled programs -/

/-- The type of `main`. -/
def tyOf (d : Option Dialect) (src : String) : Option Ty :=
  match elabCore d src with
  | .ok p => some p.ty
  | .error _ => none

/-- The error kind, if elaboration fails. -/
def kindOf (d : Option Dialect) (src : String) : Option ErrKind := errKind? (elabCore d src)

/-- The skeleton (full derivation tree up to proofs and `glob` names) of `main`. -/
def skelOf (d : Option Dialect) (src : String) : Option (List Nat) :=
  match elabCore d src with
  | .ok p => some (skel p.main)
  | .error _ => none

/-- The skeletons of the arms `(arm₀, arm₁)` of the first `mux` of `main`. -/
def armsOf (d : Option Dialect) (src : String) : Option (List Nat × List Nat) :=
  match elabCore d src with
  | .ok p => firstMuxArms? p.main
  | .error _ => none

/-- The skeleton of the body of the first `embed` of `main` (its coherent part). -/
def embedSkelOf (d : Option Dialect) (src : String) : Option (List Nat) :=
  match elabCore d src with
  | .ok p => firstEmbedSkel? p.main
  | .error _ => none

/-- The Stinespring isometry of the compiled `main` (`simplify` on or off). -/
def isoOf (simp : Bool) (src : String) : Option (List (Column QOmega)) :=
  match elabCore none src with
  | .ok p => some ((p.compile { simplify := simp }).isometry (K := QOmega))
  | .error _ => none

/-- The system output dimension of the compiled `main` (independent of `simplify`). -/
def dOutOf (src : String) : Option Nat :=
  match elabCore none src with
  | .ok p => some (p.compile {}).layout.dOut
  | .error _ => none

/-- The Choi matrix of the compiled `main`. -/
def choiOf (simp : Bool) (src : String) : Option (List (List QOmega)) :=
  (isoOf simp src).bind fun iso => (dOutOf src).map fun d => Channel.choi d iso

/-- Is the work register returned clean? -/
def cleanOf (simp : Bool) (src : String) : Option Bool := (isoOf simp src).map Channel.clean

/-- `P(control = +)` on `|+⟩ ⊗ |0⟩` (`Qif.Examples.plusProb`). -/
def plusOf (simp : Bool) (src : String) : Option QOmega := (isoOf simp src).map plusProb

/-- Closure count of the compiled body. -/
def closuresOf (simp : Bool) (src : String) : Option Nat :=
  match elabCore none src with
  | .ok p => some (p.compile { simplify := simp }).body.closures
  | .error _ => none

/-- `choiOf` is the Choi matrix `Artifact.choi` of the compiled program. -/
theorem choiOf_spec (simp : Bool) (src : String) :
    choiOf simp src = (match elabCore none src with
      | .ok p => some ((p.compile { simplify := simp }).choi (K := QOmega))
      | .error _ => none) := by
  unfold choiOf isoOf dOutOf
  cases elabCore none src <;> rfl

/-! ## The SWITCH (`examples/switch.qif`) -/

/-- The §1 program elaborates to a closed `main : (Q ⊗ Q) ⊸ Q ⊗ Q`. -/
theorem switch_type : tyOf none switchSrc = some (.arr (.tensor Q Q) (.tensor Q Q)) := by
  decide +kernel

/-- Its coherent part (the body of `embed`) is exactly the hand-written derivation
`Qif.Examples.switchQ` over `[g, f, c, x]`, including every `Split`: the two arms of the `qif`
share the same ordered context although they use `f` and `g` in opposite orders. -/
theorem switch_coherent_part : embedSkelOf none switchSrc = some (skel switchQ) := by
  decide +kernel

/-- Three higher-order closures plus the closed `λ(c ⊗ x)` boundary without `simplify`; none
after it. -/
theorem switch_closures : closuresOf false switchSrc = some 4 ∧ closuresOf true switchSrc = some 0 :=
  by decide +kernel

/-- `dilate → simplify → compile`: the Choi matrix is exactly the SWITCH Choi matrix
`K_ij = |0⟩⟨0| ⊗ F_i G_j + |1⟩⟨1| ⊗ G_j F_i` (`Qif.Examples.switchChoi`). -/
theorem switch_simp_choi : choiOf true switchSrc = some switchChoi := by
  decide +kernel

/-- `dilate → simplify → compile`: every work wire is returned clean. -/
theorem switch_simp_clean : cleanOf true switchSrc = some true := by
  decide +kernel

/-- `dilate → simplify → compile`: on `|+⟩ ⊗ |0⟩` the control is `+` with probability `3/4`. -/
theorem switch_simp_plus : plusOf true switchSrc = some (ofRat (3 / 4)) := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- `dilate → compile` (no simplification) produces the same isometry, column by column in
canonical order, as `dilate → simplify → compile`. -/
theorem switch_raw_eq_simp : isoOf false switchSrc = isoOf true switchSrc := by
  decide +kernel

/-- `dilate → compile`: the SWITCH Choi matrix. -/
theorem switch_raw_choi : choiOf false switchSrc = some switchChoi := by
  unfold choiOf
  rw [switch_raw_eq_simp]
  exact switch_simp_choi

/-- `dilate → compile`: clean. -/
theorem switch_raw_clean : cleanOf false switchSrc = some true := by
  unfold cleanOf
  rw [switch_raw_eq_simp]
  exact switch_simp_clean

/-- `dilate → compile`: `P(+) = 3/4`. -/
theorem switch_raw_plus : plusOf false switchSrc = some (ofRat (3 / 4)) := by
  unfold plusOf
  rw [switch_raw_eq_simp]
  exact switch_simp_plus

/-- The public entry point accepts the program. -/
theorem switch_elabProgram_ok : (elabProgram none switchSrc).toOption.isSome = true := by
  decide +kernel

/-- The ASCII spelling (`\`, `fun … =>`, `*`, `<|`, `-o`, `|1>`) with type annotations
elaborates to the same derivation. -/
theorem switch_ascii_same : skelOf none switchAsciiSrc = skelOf none switchSrc := by
  decide +kernel

/-! ## Dialects -/

/-- `qif c then X else H` with a function-valued result. -/
def qifXH : String := "def main = λc. embed { qif c then X else H }"

/-- The same with the branches exchanged. -/
def qifHX : String := "def main = λc. embed { qif c then H else X }"

/-- `new`: `then` is arm 1, so `mux c H X`. -/
theorem dialect_new_arms :
    armsOf (some .new) qifXH = some (skel (Term.gate .h), skel (Term.gate .x)) := by
  decide +kernel

/-- `lics`: `then` is arm 0, so `mux c X H`. -/
theorem dialect_lics_arms :
    armsOf (some .lics) qifXH = some (skel (Term.gate .x), skel (Term.gate .h)) := by
  decide +kernel

/-- Round trip: `lics` on a source equals `new` on the source with mirrored branches. -/
theorem dialect_lics_new_mirror : skelOf (some .lics) qifXH = skelOf (some .new) qifHX := by
  decide +kernel

/-- …and the two dialects do differ on the same source. -/
theorem dialect_lics_new_differ : skelOf (some .lics) qifXH ≠ skelOf (some .new) qifXH := by
  decide +kernel

/-- The default dialect is `new`. -/
theorem dialect_default_new : skelOf none qifXH = skelOf (some .new) qifXH := by
  decide +kernel

/-- The `#dialect lics` directive is honoured: the LICS SWITCH (branches written in the other
order) is the same derivation as the new-dialect SWITCH. -/
theorem dialect_directive_lics : skelOf none switchLicsSrc = skelOf none switchSrc := by
  decide +kernel

/-- An explicit dialect overrides the directive. -/
theorem dialect_override : skelOf (some .new) switchLicsSrc ≠ skelOf none switchSrc := by
  decide +kernel

/-- `X` and `H` entries. -/
def xEntry (o i : Nat) : QOmega := if o + i = 1 then 1 else 0

/-- `examples/choose_gate.qif` (new dialect): from `(c, x)` to `(target, control)`, control `|1⟩`
applies `X` (the `then` branch) and control `|0⟩` applies `H`. -/
def chooseKraus (_k o i : Nat) : QOmega :=
  let c := i / 2; let x := i % 2; let t := o / 2; let c' := o % 2
  if c ≠ c' then 0 else if c = 1 then xEntry t x else hEntry t x

/-- The channel of `examples/choose_gate.qif`: `then` acts on control `|1⟩`. -/
theorem choose_gate_choi : choiOf true chooseGateSrc = some (Channel.choiOfKraus 4 4 1 chooseKraus) :=
  by decide +kernel

/-- `examples/qcqc_choose.qif`: from `(c, x)` to `(control, target)` (`2 ⊗ P`). -/
def qcqcKraus (_k o i : Nat) : QOmega :=
  let c := i / 2; let x := i % 2; let c' := o / 2; let t := o % 2
  if c ≠ c' then 0 else if c = 1 then xEntry t x else hEntry t x

/-- `qcqc`: a first-order `qif` is `swap (await (mux c e t)) : 2 ⊗ P`, control first. -/
theorem qcqc_choose_choi : choiOf true qcqcChooseSrc = some (Channel.choiOfKraus 4 4 1 qcqcKraus) :=
  by decide +kernel

/-! ## Further positive programs -/

/-- The textual order of the linear variables in the two branches is irrelevant: both arms get
the same canonical context. -/
theorem branch_order_irrelevant :
    tyOf none "def main = λ(c ⊗ (x ⊗ y)). embed { qif c then (x ⊗ y) else (Y y ⊗ X x) |> await }"
      = some (.arr (.tensor Q (.tensor Q Q)) (.tensor (.tensor Q Q) Q)) := by
  decide +kernel

/-- `examples/dephase.qif`. -/
theorem dephase_type : tyOf none dephaseSrc = some (.arr Q Q) := by
  decide +kernel

/-- `examples/bell.qif`. -/
theorem bell_type : tyOf none bellSrc = some (.tensor Q Q) := by
  decide +kernel

/-! ## Negative tests -/

/-- `await (qif c then X else I)`: the left component `Q ⊸ Q` is not first-order. -/
theorem reject_premature_await : kindOf none badPrematureAwait = some .prematureAwait := by
  decide +kernel

/-- The postfix form `qif c then X else I |> await` is rejected the same way. -/
theorem reject_premature_await_postfix :
    kindOf none "def main = λc. embed { qif c then X else I |> await }" = some .prematureAwait := by
  decide +kernel

/-- `expose` with a higher-order tail (`(λy. (X y ◁ I)) : Q ⊸ (Q ◁ (Q ⊸ Q))`). -/
theorem reject_premature_expose :
    kindOf none "def main = embed { (λy. (X y ◁ I)) |> expose }" = some .prematureAwait := by
  decide +kernel

/-- The SWITCH with one branch dropping `g`. -/
theorem reject_branch_mismatch : kindOf none badBranchMismatch = some .branchResourceMismatch := by
  decide +kernel

/-- Different linear variables in the two branches. -/
theorem reject_branch_mismatch_vars :
    kindOf none "def main = λ(c ⊗ (x ⊗ y)). embed { qif c then x else y }"
      = some .branchResourceMismatch := by
  decide +kernel

/-- The classical `if` is subject to the same branch-resource condition. -/
theorem reject_branch_mismatch_cif :
    kindOf none "def main = λ(u ⊗ (x ⊗ y)). if meas u then x else y"
      = some .branchResourceMismatch := by
  decide +kernel

/-- An unused linear variable. -/
theorem reject_unused : kindOf none badUnused = some .linearUnused := by
  decide +kernel

/-- A duplicated linear variable. -/
theorem reject_duplicate : kindOf none badDuplicate = some .linearDuplicate := by
  decide +kernel

/-- A `Bool` variable used inside `embed`. -/
theorem reject_bool_in_embed : kindOf none badBoolInEmbed = some .boolInQMode := by
  decide +kernel

/-- `meas` inside `embed`. -/
theorem reject_meas_in_embed : kindOf none badMeasInEmbed = some .measInQMode := by
  decide +kernel

/-- A classical `if` with a higher-order result. -/
theorem reject_higher_order_cif : kindOf none badHigherOrderCif = some .higherOrderCif := by
  decide +kernel

/-- `let h ◁ q` with `q` used on the left. -/
theorem reject_seq_binder : kindOf none badSeqBinder = some .seqBinderMisuse := by
  decide +kernel

/-- `let h ◁ q` whose body is not a `◁`-pair. -/
theorem reject_seq_body :
    kindOf none "def main = λ(c ⊗ x). embed { let h ◁ q = qif c then X else H in (h x ⊗ q) }"
      = some .seqBinderMisuse := by
  decide +kernel

/-- `qcqc` rejects a higher-order `qif`. -/
theorem reject_qcqc_higher_order : kindOf none badQcqcHigherOrder = some .dialectError := by
  decide +kernel

/-- A global cannot be instantiated in Q-mode. -/
theorem reject_global_in_embed :
    kindOf none "def D = H\ndef main = λx. embed { D x }" = some .globalInQMode := by
  decide +kernel

/-- `qif` is a Q-mode construct. -/
theorem reject_qif_in_c_mode :
    kindOf none "def main = λc. qif c then X else H" = some .qOnlyInCMode := by
  decide +kernel

/-- An unknown identifier. -/
theorem reject_unbound : kindOf none "def main = λx. y" = some .unboundVar := by
  decide +kernel

/-- A type error. -/
theorem reject_type_mismatch :
    kindOf none "def main = λ(x ⊗ y). embed { X (x ⊗ y) }" = some .typeMismatch := by
  decide +kernel

/-- A syntax error. -/
theorem reject_parse_error : kindOf none "def main = λx x" = some .parseError := by
  decide +kernel

/-- An unannotated binder whose type cannot be inferred. -/
theorem reject_ambiguous : kindOf none "def main = λx. x" = some .ambiguousType := by
  decide +kernel

/-- No entry point. -/
theorem reject_no_main : kindOf none "def f = H" = some .noMain := by
  decide +kernel

/-- The public entry point reports the error. -/
theorem elabProgram_rejects : (elabProgram none badPrematureAwait).toOption.isNone = true := by
  decide +kernel

/-! ## Build-time check that the literals are the example files -/

/-- The example files and their literals above. -/
def exampleFiles : List (String × String) :=
  [("examples/switch.qif", switchSrc), ("examples/switch_lics.qif", switchLicsSrc),
   ("examples/switch_ascii.qif", switchAsciiSrc), ("examples/choose_gate.qif", chooseGateSrc),
   ("examples/qcqc_choose.qif", qcqcChooseSrc), ("examples/dephase.qif", dephaseSrc),
   ("examples/bell.qif", bellSrc), ("examples/bad/premature_await.qif", badPrematureAwait),
   ("examples/bad/branch_mismatch.qif", badBranchMismatch), ("examples/bad/unused.qif", badUnused),
   ("examples/bad/duplicate.qif", badDuplicate),
   ("examples/bad/bool_in_embed.qif", badBoolInEmbed),
   ("examples/bad/meas_in_embed.qif", badMeasInEmbed),
   ("examples/bad/higher_order_cif.qif", badHigherOrderCif),
   ("examples/bad/seq_binder.qif", badSeqBinder),
   ("examples/bad/qcqc_higher_order.qif", badQcqcHigherOrder)]

/-- Fails the build if an example file (when present) differs from its literal. -/
def checkExampleFiles : IO Unit := do
  for (path, lit) in exampleFiles do
    match ← (IO.FS.readFile path).toBaseIO with
    | .ok content =>
      if content != lit then
        throw <| IO.userError s!"{path} differs from its literal in QifProof/Test/Frontend.lean"
    | .error _ => pure ()

#eval checkExampleFiles

end Qif.Frontend.Test
