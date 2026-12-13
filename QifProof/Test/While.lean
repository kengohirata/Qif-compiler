import Qif.While
import Qif.Frontend
import QifProof.While.Bridge

/-!
# Kernel-checked tests of measured `while`

Every test is a theorem proved by `decide +kernel` (or projected from a per-program
kernel-checked bundle, plus structural bridge theorems from `QifProof.While.Bridge`): the kernel
runs the actual surface-to-clock pipeline (`Frontend.elabProgram` → `Qif.While.compileWhile` →
`Qif.While.unfold` → `Qif.While.CSim`) on the source literals (lexing, parsing, inference, the
intrinsic derivation with its `cwhile` nodes), the template compiler (`Qif.While.compileWhile`:
the finite pipeline and the flat lowering of every step template (4)), the lazy unfolding
`L_0, L_1, …` and the exact sparse simulator of the SWAP clock over `ℚ(ζ₈)` (`Qif.While.CSim`).
Nothing else is trusted.

The source literals are identical to the files under `examples/` (checked at build time by the
`#eval` at the end of this file, which reads the files; it is not part of any proof).

* **SWITCH of a loop (`examples/while_switch.qif`).**  On `c = |+⟩, x = |0⟩`, round `r` halts with
  probability `2^-r` (`r ≥ 1`), and the probability of having halted with the control in `|+⟩` by
  round `8` is `85/128` (partial sums `1/2, 5/8, 21/32, 85/128`), i.e. `2/3` of the halted mass
  `255/256`.  Measuring the wait sites after round `0` destroys the interference: `255/512`.
* **Two loops (`while_two`) and nested loops (`while_nested`).**  Round-by-round halting
  probabilities and pending mass up to round `6`; nothing halts before round `2`.
* **Layout & bridge.**  The root of the SWITCH has two slot gates on one logical call (two physical
  wait sites of one environment block); `L_0 … L_3` have `4, 20, 36, 52` instructions; the sites of
  `L_8` are pairwise distinct, and `QifProof.While.Bridge` transfers `DistinctSites`,
  `roundReturned_eq_transferPoly`, and `marked_dilation_channel` to the compiled `WProgram`.
* **Frontend.**  The rule `Γ; x:X ⊢_C S : Bool ⊗ X ⟹ Γ; ∅ ⊢_C while(x.S) : X ⊸ X` with `X`
  first-order: higher-order states, `while` inside `embed { … }` and captured outer variables
  are rejected; a loop bound by `let` and used coherently inside `embed { qif … }` is accepted
  and compiles to the same clock lists as the program with a global loop.
-/

namespace Qif.While.Test

open Qif Qif.Frontend Qif.While

set_option maxRecDepth 100000

/-! ## Sources -/

/-- `examples/while_switch.qif`. -/
def whileSwitchSrc : String := "-- The quantum SWITCH of a measured loop F with Z (docs/while-progress.tex, benchmark \"switch\").
--
--   F : Q ⊸ Q   repeats \"flip a fair coin; on true apply X and go on, on false stop\".
--
-- `let f = F in` binds ONE loop instance (one logical call, one environment block per
-- unfolding), and `embed { qif c then … f … else … f … }` uses it coherently in both orders:
--   c = |1⟩ (then): λy. f (Z y)      c = |0⟩ (else): λy. Z (f y)
-- The two uses are two physical wait sites of the same logical call.
--
-- On the input c = |+⟩, x = |0⟩ the control returns |+⟩ with probability 2/3 in the limit.
-- `qifc examples/while_switch.qif --rounds 8 --emit sim --input \"+0\"` shows the partial sums
-- P(halted by round r and c = +) = 1/2, 5/8, 21/32, 85/128 (rounds 1–2, 3–4, 5–6, 7–8),
-- the halting mass 255/256 and the conditional P(+ | halted by round 8) = 2/3.  Measuring
-- the wait site after round 0 (`--measure-sites`) destroys the interference: 255/512 → 1/2.

def F : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)

def main : Q ⊗ Q ⊸ Q ⊗ Q = λ(c ⊗ x).
  let f = F in
  embed {
    let h ◁ q =
      qif c then (λy. f (Z y)) else (λy. Z (f y))
    in (h x ◁ q)
    |> await
  }
"

/-- `examples/while_coin.qif`. -/
def whileCoinSrc : String := "-- A single measured loop F : Q ⊸ Q (docs/while-progress.tex, rule (1)):
--
--   Γ ; x : X ⊢_C S : Bool ⊗ X     X first-order
--   ------------------------------------------
--   Γ ; ∅ ⊢_C while (x : X) => S : X ⊸ X
--
-- `false ⊗ y` exits with the state y, `true ⊗ y` runs the step again on y.
-- Here the step flips a fair coin and applies X on true, so the loop halts in round k ≥ 1
-- with probability 2^(-k), and on |0⟩ returns 2/3 |0⟩⟨0| + 1/3 |1⟩⟨1| in the limit.

def F : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)

def main : Q ⊸ Q = λu. F u
"

/-- `examples/while_two.qif`. -/
def whileTwoSrc : String := "-- The quantum SWITCH of two independent measured loops (benchmark \"two\"):
-- F = coin + X, G = coin + Z, in the orders f ∘ g (c = |1⟩) and g ∘ f (c = |0⟩).
--
-- Every entered loop step costs one round, so the two loops together need at least two:
-- nothing halts in rounds 0 and 1.  By round 8 the halting mass is 247/256 and
-- P(halted and c = +) = 55/64.

def F : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)

def G : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then (true ⊗ Z x) else (false ⊗ x)

def main : Q ⊗ Q ⊸ Q ⊗ Q = λ(c ⊗ x).
  let f = F in
  let g = G in
  embed {
    let h ◁ q =
      qif c then (λy. f (g y)) else (λy. g (f y))
    in (h x ◁ q)
    |> await
  }
"

/-- `examples/while_nested.qif`. -/
def whileNestedSrc : String := "-- Nested loops (benchmark \"nested\"): every step of the outer loop runs the inner
-- coin + X loop `inner` and then flips its own coin.  `while t => …` needs no annotation:
-- the state type Q is inferred.
--
-- Entering the outer step costs one round and entering `inner` at least one more, so rounds 0
-- and 1 halt with probability 0; by round 8 the halting mass is 201/256.

def inner : Q ⊸ Q =
  while x =>
    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)

def main : Q ⊸ Q =
  while t =>
    let t' = inner t in
    if meas (H |0⟩) then (true ⊗ t') else (false ⊗ t')
"

/-- `examples/bad/while_higher_order.qif`. -/
def badHigherOrder : String := "-- HigherOrderWhile: the state of a loop must be first-order data (here Q ⊸ Q).
def main = while (f : Q ⊸ Q) => (false ⊗ f)
"

/-- `examples/bad/while_in_embed.qif`. -/
def badInEmbed : String := "-- WhileInQMode: while is a C-mode construct; bind the loop outside embed { … }, e.g.
-- let f = while … in embed { … f … }.
def main = λx. embed { (while (y : Q) => (false ⊗ y)) x }
"

/-- `examples/bad/while_capture.qif`. -/
def badCapture : String := "-- WhileCapture: a loop body may use only its state (and globals); u is an outer variable.
def main = λ(u ⊗ x). (while (y : Q) => if meas u then (true ⊗ y) else (false ⊗ y)) x
"

/-- The SWITCH of `examples/while_switch.qif` with the loop written inline:
`let f = while … in embed { qif c then … f … else … f … }`. -/
def inlineSwitchSrc : String := "def main : Q ⊗ Q ⊸ Q ⊗ Q = λ(c ⊗ x).
  let f = while (y : Q) => if meas (H |0⟩) then (true ⊗ X y) else (false ⊗ y) in
  embed {
    let h ◁ q =
      qif c then (λy. f (Z y)) else (λy. Z (f y))
    in (h x ◁ q)
    |> await
  }"

/-! ## Helpers -/

/-- The type of `main`. -/
def tyOf (src : String) : Option Ty := (elabProgram none src).toOption.map (·.ty)

/-- The error kind of a rejected source. -/
def kindOf (src : String) : Option ErrKind := errKind? (elabCore none src)

/-- Does `main` contain a loop? -/
def hasLoop (src : String) : Option Bool := (elabProgram none src).toOption.map (!·.main.whileFree)

/-- The compiled program with loops (via `Frontend.elabProgram`). -/
def wOf (src : String) : Option WProgram :=
  match elabProgram none src with
  | .ok p => (compileWhile p).toOption
  | .error _ => none

/-- The clock lists `L_0 … L_R` (instructions only). -/
def listsOf (src : String) (R : Nat) : Option (List (List CInstr)) :=
  (wOf src).map fun w => (lists w R).map (·.instrs)

def summaryW (w : WProgram) (R k : Nat) (ψ : List (Nat × QOmega)) (m : Option Nat := none) :
    List QOmega × List QOmega × QOmega :=
  let r := CSim.run w R (CSim.initVec w ψ) m
  (CSim.haltProbs r, CSim.plusSums w r k, CSim.pendingMass r)

/-- Halting probabilities of rounds `0 … R`, the partial sums of `P(halted and qubit k of the
result is |+⟩)` and the pending mass after round `R`, on the input `ψ` (wait sites measured
after round `m` if `m = some m`). -/
def summary (src : String) (R k : Nat) (ψ : List (Nat × QOmega)) (m : Option Nat := none) :
    Option (List QOmega × List QOmega × QOmega) :=
  (wOf src).map fun w => summaryW w R k ψ m

def layoutOfW (w : WProgram) : List Nat :=
  [w.root.nQ, w.root.flat.gates.length, w.codes.length] ++
    w.codes.flatMap fun c => [c.w, c.nIn, c.z, c.gates.length, c.calls]

/-- Root qubits, root gates, number of templates, then `w, nIn, z, gates, slots` per template. -/
def layoutOf (src : String) : Option (List Nat) :=
  (wOf src).map layoutOfW

def lengthsOfW (w : WProgram) (R : Nat) : List Nat :=
  (lists w R).map (·.instrs.length)

/-- `|L_0|, …, |L_R|`. -/
def lengthsOf (src : String) (R : Nat) : Option (List Nat) :=
  (wOf src).map (lengthsOfW · R)

def blocksOfW (w : WProgram) : List Nat × List (List Nat) × List (List Nat × Nat × Nat) :=
  ((unfold w 0).sites, (frontiers (unfold w 0).instrs).map (·.addr),
    (unfold w 1).blocks.map fun b => (b.addr, b.base, b.size))

/-- The sites of `L_0`, the addresses of its frontiers and the blocks `(addr, base, size)` of
`L_1`. -/
def blocksOf (src : String) : Option (List Nat × List (List Nat) × List (List Nat × Nat × Nat)) :=
  (wOf src).map blocksOfW

/-- Are the sites of `L_n` pairwise distinct? -/
def nodupOf (src : String) (n : Nat) : Option Bool :=
  (wOf src).map fun w => decide (unfold w n).sites.Nodup

/-- `|+⟩ ⊗ |0⟩` (big-endian: the control is the high bit). -/
def plus0 : List (Nat × QOmega) := [(0, CliffordT.invSqrt2), (2, CliffordT.invSqrt2)]

/-- `ofRat` shorthand. -/
abbrev q (x : Rat) : QOmega := QOmega.ofRat x

/-! ## Single-pass kernel bundles (elaborate and compile each benchmark once) -/

/-- All kernel-checked observations of `while_switch.qif`, computed from one `Frontend.elabProgram`
and one `compileWhile` call. -/
structure SwitchObs where
  ty : Ty
  hasLoop : Bool
  layout : List Nat
  lengths3 : List Nat
  blocks : List Nat × List (List Nat) × List (List Nat × Nat × Nat)
  nodup8 : Bool
  sum8 : List QOmega × List QOmega × QOmega
  meas8 : Option QOmega
  deriving DecidableEq

def observeSwitch (src : String) : Option SwitchObs :=
  match elabProgram none src with
  | .error _ => none
  | .ok p =>
    match compileWhile p with
    | .error _ => none
    | .ok w =>
      some ⟨p.ty, !p.main.whileFree, layoutOfW w, lengthsOfW w 3, blocksOfW w,
        decide (unfold w 8).sites.Nodup, summaryW w 8 1 plus0,
        (summaryW w 8 1 plus0 (some 0)).2.1.getLast?⟩

private theorem observeSwitch_some {src : String} {o : SwitchObs}
    (h : observeSwitch src = some o) :
    tyOf src = some o.ty ∧
    hasLoop src = some o.hasLoop ∧
    layoutOf src = some o.layout ∧
    lengthsOf src 3 = some o.lengths3 ∧
    blocksOf src = some o.blocks ∧
    nodupOf src 8 = some o.nodup8 ∧
    summary src 8 1 plus0 = some o.sum8 ∧
    (summary src 8 1 plus0 (some 0)).map (fun s => s.2.1.getLast?) = some o.meas8 := by
  unfold observeSwitch at h
  unfold tyOf hasLoop layoutOf lengthsOf blocksOf nodupOf summary wOf
  cases he : elabProgram none src with
  | error e => rw [he] at h; simp at h
  | ok p =>
    rw [he] at h; dsimp only [Except.toOption] at h ⊢
    cases hc : compileWhile p with
    | error e => rw [hc] at h; simp at h
    | ok w =>
      rw [hc] at h; dsimp only [Except.toOption, Option.map] at h ⊢
      injection h with h; subst h
      dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 0 in
private theorem switch_bundle :
    observeSwitch whileSwitchSrc = some
      ⟨.arr (.tensor Q Q) (.tensor Q Q),
       true,
       [2, 4, 1, 1, 4, 0, 8, 1],
       [4, 20, 36, 52],
       ([1, 2], [[1], [1]], [([1], 2, 4)]),
       true,
       ([0, q (1/2), q (1/4), q (1/8), q (1/16), q (1/32), q (1/64), q (1/128), q (1/256)],
        [0, q (1/2), q (1/2), q (5/8), q (5/8), q (21/32), q (21/32), q (85/128), q (85/128)],
        q (1/256)),
       some (q (255/512))⟩ := by
  decide +kernel

private theorem switch_obs_proj :
    tyOf whileSwitchSrc = some (.arr (.tensor Q Q) (.tensor Q Q)) ∧
    hasLoop whileSwitchSrc = some true ∧
    layoutOf whileSwitchSrc = some [2, 4, 1, 1, 4, 0, 8, 1] ∧
    lengthsOf whileSwitchSrc 3 = some [4, 20, 36, 52] ∧
    blocksOf whileSwitchSrc = some ([1, 2], [[1], [1]], [([1], 2, 4)]) ∧
    nodupOf whileSwitchSrc 8 = some true ∧
    summary whileSwitchSrc 8 1 plus0 = some
      ([0, q (1/2), q (1/4), q (1/8), q (1/16), q (1/32), q (1/64), q (1/128), q (1/256)],
       [0, q (1/2), q (1/2), q (5/8), q (5/8), q (21/32), q (21/32), q (85/128), q (85/128)],
       q (1/256)) ∧
    (summary whileSwitchSrc 8 1 plus0 (some 0)).map (fun s => s.2.1.getLast?) =
      some (some (q (255/512))) :=
  observeSwitch_some switch_bundle

def observeSimple (src : String) (R : Nat) (ψ : List (Nat × QOmega)) :
    Option (Ty × (List QOmega × QOmega)) :=
  match elabProgram none src with
  | .error _ => none
  | .ok p =>
    match compileWhile p with
    | .error _ => none
    | .ok w =>
      let s := summaryW w R 0 ψ
      some (p.ty, (s.1, s.2.2))

private theorem observeSimple_some {src : String} {R : Nat} {ψ : List (Nat × QOmega)}
    {t : Ty} {res : List QOmega × QOmega} (h : observeSimple src R ψ = some (t, res)) :
    tyOf src = some t ∧
    (summary src R 0 ψ).map (fun s => (s.1, s.2.2)) = some res := by
  unfold observeSimple at h
  unfold tyOf summary wOf
  cases he : elabProgram none src with
  | error e => rw [he] at h; simp at h
  | ok p =>
    rw [he] at h; dsimp only [Except.toOption] at h ⊢
    cases hc : compileWhile p with
    | error e => rw [hc] at h; simp at h
    | ok w =>
      rw [hc] at h; dsimp only [Except.toOption, Option.map] at h ⊢
      injection h with h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem coin_bundle :
    observeSimple whileCoinSrc 6 [(0, 1)] = some
      (.arr Q Q, ([0, q (1/2), q (1/4), q (1/8), q (1/16), q (1/32), q (1/64)], q (1/64))) := by
  decide +kernel

private theorem nested_bundle :
    observeSimple whileNestedSrc 6 [(0, 1)] = some
      (.arr Q Q, ([0, 0, q (1/4), q (1/8), q (1/8), q (3/32), q (5/64)], q (21/64))) := by
  decide +kernel

def observeTwo (src : String) : Option (Ty × (List QOmega × List QOmega × QOmega)) :=
  match elabProgram none src with
  | .error _ => none
  | .ok p =>
    match compileWhile p with
    | .error _ => none
    | .ok w => some (p.ty, summaryW w 6 1 plus0)

private theorem observeTwo_some {src : String} {t : Ty}
    {res : List QOmega × List QOmega × QOmega} (h : observeTwo src = some (t, res)) :
    tyOf src = some t ∧ summary src 6 1 plus0 = some res := by
  unfold observeTwo at h
  unfold tyOf summary wOf
  cases he : elabProgram none src with
  | error e => rw [he] at h; simp at h
  | ok p =>
    rw [he] at h; dsimp only [Except.toOption] at h ⊢
    cases hc : compileWhile p with
    | error e => rw [hc] at h; simp at h
    | ok w =>
      rw [hc] at h; dsimp only [Except.toOption, Option.map] at h ⊢
      injection h with h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem two_bundle :
    observeTwo whileTwoSrc = some
      (.arr (.tensor Q Q) (.tensor Q Q),
       ([0, 0, q (1/4), q (1/4), q (3/16), q (1/8), q (5/64)],
        [0, 0, q (1/4), q (1/2), q (5/8), q (3/4), q (51/64)],
        q (7/64))) := by
  decide +kernel

/-! ## Frontend -/

theorem switch_type : tyOf whileSwitchSrc = some (.arr (.tensor Q Q) (.tensor Q Q)) :=
  switch_obs_proj.1

theorem switch_has_loop : hasLoop whileSwitchSrc = some true :=
  switch_obs_proj.2.1

theorem coin_type : tyOf whileCoinSrc = some (.arr Q Q) :=
  (observeSimple_some coin_bundle).1

theorem two_type : tyOf whileTwoSrc = some (.arr (.tensor Q Q) (.tensor Q Q)) :=
  (observeTwo_some two_bundle).1

/-- `while t => …` without annotation: the state type `Q` is inferred. -/
theorem nested_type : tyOf whileNestedSrc = some (.arr Q Q) :=
  (observeSimple_some nested_bundle).1

/-- A loop bound by `let` outside `embed` and used in both branches of a coherent `qif`. -/
theorem inline_switch_type : tyOf inlineSwitchSrc = some (.arr (.tensor Q Q) (.tensor Q Q)) := by
  decide +kernel

/-- The inline loop compiles to the same clock lists as the global one. -/
theorem inline_switch_same_lists : listsOf inlineSwitchSrc 3 = listsOf whileSwitchSrc 3 := by
  decide +kernel

/-- The state of a loop must be first-order. -/
theorem reject_higher_order : kindOf badHigherOrder = some .higherOrderWhile := by
  decide +kernel

/-- A function-typed state is rejected even when the body uses it. -/
theorem reject_higher_order_used :
    kindOf "def main = while (f : Q ⊸ Q) => (false ⊗ (λy. f (X y)))" = some .higherOrderWhile := by
  decide +kernel

/-- `while` is a C-mode construct: it cannot occur directly inside `embed { … }`. -/
theorem reject_in_embed : kindOf badInEmbed = some .whileInQMode := by
  decide +kernel

/-- A loop body may use only its state. -/
theorem reject_capture : kindOf badCapture = some .whileCapture := by
  decide +kernel

/-- The body must have type `Bool ⊗ X`. -/
theorem reject_body_type : kindOf "def main = while (x : Q) => x" = some .typeMismatch := by
  decide +kernel

/-! ## Layout of the compiled SWITCH -/

/-- Root: `2` qubits and `4` gates (two slot gates of one logical call); one template with a
one-qubit state, four `α`s and `8` gates (one slot). -/
theorem switch_layout : layoutOf whileSwitchSrc = some [2, 4, 1, 1, 4, 0, 8, 1] :=
  switch_obs_proj.2.2.1

/-- `|L_0|, …, |L_3|`. -/
theorem switch_list_lengths : lengthsOf whileSwitchSrc 3 = some [4, 20, 36, 52] :=
  switch_obs_proj.2.2.2.1

/-- The two slot gates of the root are two physical sites of one logical address `[1]`, which
owns one environment block. -/
theorem switch_one_block : blocksOf whileSwitchSrc = some ([1, 2], [[1], [1]], [([1], 2, 4)]) :=
  switch_obs_proj.2.2.2.2.1

/-- The wait sites of `L_8` are pairwise distinct (also proved for every program and every `n`
in `QifProof.While.Bridge.unfold_sites_nodup`). -/
theorem switch_sites_nodup : nodupOf whileSwitchSrc 8 = some true :=
  switch_obs_proj.2.2.2.2.2.1

/-! ## Bridge from compiled `while_switch.qif` to `QifProof.While` -/

/-- `examples/while_switch.qif` elaborates and compiles to a `WProgram` whose root template
satisfies `compileWhile_root_pipeline`, and whose unfolding `L_n` at every round `n` satisfies
`ClockInstr.DistinctSites`, the transfer polynomial identity, and the marked-dilation theorem. -/
theorem switch_compiles_and_bridges :
    ∃ p w, elabProgram none whileSwitchSrc = .ok p ∧ compileWhile p = .ok w ∧
      (∃ art, pipeline {} (Term.renum p.main 1).1 = .ok art ∧
        lower art.compiled.circ = .ok w.root.flat) ∧
      (∀ n, ClockInstr.DistinctSites (unfoldToClockInstrs QOmega w n (unfold w n).nQ)) := by
  have hty : tyOf whileSwitchSrc = some (.arr (.tensor Q Q) (.tensor Q Q)) := switch_type
  have hlay : layoutOf whileSwitchSrc = some [2, 4, 1, 1, 4, 0, 8, 1] := switch_layout
  unfold layoutOf wOf at hlay
  cases he : elabProgram none whileSwitchSrc with
  | error e => simp [he] at hlay
  | ok p =>
    simp only [he] at hlay
    cases hc : compileWhile p with
    | error e => simp [hc, Except.toOption] at hlay
    | ok w =>
      exact ⟨p, w, rfl, hc, compileWhile_root_pipeline hc,
        fun n => unfoldToClockInstrs_distinctSites QOmega w n (unfold w n).nQ⟩

/-! ## Exact simulation of the SWAP clock -/

/-- **The SWITCH of a measured loop, rounds `0 … 8`** on `c = |+⟩, x = |0⟩`: halting
probabilities `0, 1/2, …, 1/256`; partial sums of `P(halted and c = +)`:
`1/2, 5/8, 21/32, 85/128`; pending mass `1/256`. -/
theorem switch_rounds_8 :
    summary whileSwitchSrc 8 1 plus0 = some
      ([0, q (1/2), q (1/4), q (1/8), q (1/16), q (1/32), q (1/64), q (1/128), q (1/256)],
       [0, q (1/2), q (1/2), q (5/8), q (5/8), q (21/32), q (21/32), q (85/128), q (85/128)],
       q (1/256)) :=
  switch_obs_proj.2.2.2.2.2.2.1

/-- Conditional on halting by round `8`, the control is `|+⟩` with probability exactly `2/3`. -/
theorem switch_conditional_8 : q (85/128) = q (2/3) * q (255/256) := by
  decide +kernel

/-- **Measuring the wait sites** after round `0` destroys the interference between the two
orders: `P(halted by round 8 and c = +) = 255/512`. -/
theorem switch_measured_8 :
    (summary whileSwitchSrc 8 1 plus0 (some 0)).map (fun s => s.2.1.getLast?) =
      some (some (q (255/512))) :=
  switch_obs_proj.2.2.2.2.2.2.2

/-- The single loop on `|0⟩`: round `r ≥ 1` halts with probability `2^-r`. -/
theorem coin_rounds_6 :
    (summary whileCoinSrc 6 0 [(0, 1)]).map (fun s => (s.1, s.2.2)) = some
      ([0, q (1/2), q (1/4), q (1/8), q (1/16), q (1/32), q (1/64)], q (1/64)) :=
  (observeSimple_some coin_bundle).2

/-- Two loops: nothing halts before round `2`; `P(halted and c = +)` by round `6` is `51/64`. -/
theorem two_rounds_6 :
    summary whileTwoSrc 6 1 plus0 = some
      ([0, 0, q (1/4), q (1/4), q (3/16), q (1/8), q (5/64)],
       [0, 0, q (1/4), q (1/2), q (5/8), q (3/4), q (51/64)],
       q (7/64)) :=
  (observeTwo_some two_bundle).2

/-- Nested loops on `|0⟩`: nothing halts before round `2`; pending mass `21/64` after round `6`. -/
theorem nested_rounds_6 :
    (summary whileNestedSrc 6 0 [(0, 1)]).map (fun s => (s.1, s.2.2)) = some
      ([0, 0, q (1/4), q (1/8), q (1/8), q (3/32), q (5/64)], q (21/64)) :=
  (observeSimple_some nested_bundle).2

/-! ## Build-time check that the literals are the example files -/

/-- The example files and their literals above. -/
def exampleFiles : List (String × String) :=
  [("examples/while_switch.qif", whileSwitchSrc), ("examples/while_coin.qif", whileCoinSrc),
   ("examples/while_two.qif", whileTwoSrc), ("examples/while_nested.qif", whileNestedSrc),
   ("examples/bad/while_higher_order.qif", badHigherOrder),
   ("examples/bad/while_in_embed.qif", badInEmbed),
   ("examples/bad/while_capture.qif", badCapture)]

/-- Fails the build if an example file (when present) differs from its literal. -/
def checkExampleFiles : IO Unit := do
  for (path, lit) in exampleFiles do
    match ← (IO.FS.readFile path).toBaseIO with
    | .ok content =>
      if content != lit then
        throw <| IO.userError s!"{path} differs from its literal in QifProof/Test/While.lean"
    | .error _ => pure ()

#eval checkExampleFiles

end Qif.While.Test
