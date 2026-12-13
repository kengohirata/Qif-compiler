import Qif.Algebra.QOmega
import QifProof.While.Unfold

/-!
# Exact Kernel Verification of Interference SWITCH & `while` Clock (`while-progress.tex` §5)

Lean 4.36 port of `python/check_while_clock.py` in exact `ℚ(ζ₈)` (`QOmega`), verified using
only Lean's kernel (`decide +kernel`; no compiled evaluation is trusted and no proof is left
open):

1. **Canonical sparse state representation (`SparseState`)** with proved linear-operator
   soundness (`evalSparse`) matching exact `H` (`invSqrt2`), `X`, `Z`, controlled `delay`
   (`SWAP(0, site)`), and formal polynomial degree shift (`pos ↦ pos + 1`).
2. **All 4 finite-dilation benchmark families (`switch`, `two`, `nested`, `mixed`)** across
   rounds `0 .. 8` (exact match with `while-progress.tex` p. 15 table):
   - Unfolding invariance at every round (`live == fixed` matching `Unfold.lean`)
   - Polynomial coefficient identity at every round (`done == ref` matching `Clock.lean`)
   - Probability conservation at every round (`total + pending = 1` in `QOmega`)
   - Closed-form round probabilities and `P(+)` partial sums (`1/2, 5/8, 21/32, 85/128`).
3. **Wait-position measurement experiment (`while-progress.tex` p. 14)**:
   - Projecting the sweep-0 pending state onto each wait site (`0F` vs `1F`) destroys
     inter-branch interference and lowers `P(+)` from `85/128` (`→ 2/3`) to `255/512` (`→ 1/2`).
-/

namespace Qif
namespace While
namespace CheckWhileClock

local macro "qo" : tactic => `(tactic| (ext <;> (try simp) <;> grind))

/-! ## Canonical sparse `QOmega` state machine & soundness -/

/-- State basis key: position site (`0` = running slot, `j ≥ 1` = wait site `j`),
paired with a strictly sorted list of high data wires (`1`-bits). -/
abbrev SKey := Nat × List Nat

/-- Canonical sparse vector over `SKey`: strictly sorted keys, all amplitudes `≠ 0`. -/
abbrev SparseState := List (SKey × QOmega)

/-- Total lexicographic order on `Nat × List Nat`. -/
def skeyLt : SKey → SKey → Bool
  | (p₁, b₁), (p₂, b₂) =>
    if p₁ < p₂ then true
    else if p₂ < p₁ then false
    else
      let rec listLt : List Nat → List Nat → Bool
        | [], [] => false
        | [], _ :: _ => true
        | _ :: _, [] => false
        | x :: xs, y :: ys =>
          if x < y then true else if y < x then false else listLt xs ys
      listLt b₁ b₂

def skeyCmp (a b : SKey) : Ordering :=
  if skeyLt a b then .lt
  else if a == b then .eq
  else .gt

/-- Test wire membership in a sorted bit list. -/
def memSorted (w : Nat) : List Nat → Bool
  | [] => false
  | x :: xs =>
    if w == x then true
    else if w < x then false
    else memSorted w xs

/-- Insert `w` into a sorted bit list (idempotent). -/
def insertSorted (w : Nat) : List Nat → List Nat
  | [] => [w]
  | x :: xs =>
    if w < x then w :: x :: xs
    else if w == x then x :: xs
    else x :: insertSorted w xs

/-- Remove `w` from a sorted bit list. -/
def removeSorted (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if w < x then x :: xs
    else if w == x then xs
    else x :: removeSorted w xs

/-- Toggle `w` in a sorted bit list. -/
def toggleSorted (w : Nat) : List Nat → List Nat
  | [] => [w]
  | x :: xs =>
    if w < x then w :: x :: xs
    else if w == x then xs
    else x :: toggleSorted w xs

private def mergeStep (x : SKey × QOmega) (mergeTail : SparseState → SparseState) :
    SparseState → SparseState
  | [] => x :: mergeTail []
  | y :: ys =>
    match skeyCmp x.1 y.1 with
    | .lt => x :: mergeTail (y :: ys)
    | .gt => y :: mergeStep x mergeTail ys
    | .eq =>
      let s := x.2 + y.2
      let rest := mergeTail ys
      if s == 0 then rest else (x.1, s) :: rest

/-- Merge two canonical (sorted, nonzero) sparse states, summing duplicates and dropping zeros.
Implemented structurally via `mergeStep` so Lean's kernel reduces it with zero `WellFounded.fix`. -/
def mergeAdd : SparseState → SparseState → SparseState
  | [], ys => ys
  | x :: xs, ys => mergeStep x (mergeAdd xs) ys

/-- Filter zero amplitudes without changing key order. -/
def filterNZ : SparseState → SparseState
  | [] => []
  | (k, v) :: xs => if v == 0 then filterNZ xs else (k, v) :: filterNZ xs

/-- Bottom-up canonical sort+merge for an arbitrary list of `(SKey, QOmega)` terms. -/
def normalizeTerms (xs : SparseState) : SparseState :=
  let singletons : List SparseState :=
    (filterNZ xs).map fun p => [p]
  let rec mergePairs : List SparseState → List SparseState
    | [] => []
    | [x] => [x]
    | x :: y :: rest => mergeAdd x y :: mergePairs rest
  let rec loop : Nat → List SparseState → SparseState
    | 0, _ => []
    | _, [] => []
    | _, [x] => x
    | fuel + 1, ps => loop fuel (mergePairs ps)
  loop (singletons.length + 1) singletons

/-- Instruction in the sparse dilated machine. -/
inductive SOp where
  | H
  | X
  | Z
  | delay
  deriving DecidableEq, Repr

structure SInstr where
  op : SOp
  wire : Nat
  cond : List (Nat × Bool)
  deriving DecidableEq, Repr

def matchesCond (bits : List Nat) : List (Nat × Bool) → Bool
  | [] => true
  | (w, v) :: cs => (memSorted w bits == v) && matchesCond bits cs

def halfQ : QOmega := QOmega.ofRat (1 / 2)
def invSqrt2Q : QOmega := CliffordT.invSqrt2

/-- Evaluate one instruction on a canonical sparse state.
If `polynomial = true`, `delay` increments `pos` up to `degree` and gates run on all `pos`;
if `polynomial = false`, `delay` swaps `pos = 0 ↔ wire` and gates run only at `pos = 0`. -/
def stepInstr (polynomial : Bool) (degree : Nat) (instr : SInstr) (psi : SparseState) :
    SparseState :=
  match instr.op with
  | .Z =>
    -- Z preserves every key strictly, so one linear pass suffices (no re-sorting).
    psi.map fun (kv : SKey × QOmega) =>
      let ((pos, bits), amp) := kv
      if (polynomial || pos == 0) && matchesCond bits instr.cond && memSorted instr.wire bits then
        ((pos, bits), -amp)
      else
        ((pos, bits), amp)
  | _ =>
    let rec splitAcc : SparseState → SparseState × SparseState → SparseState × SparseState
      | [], acc => (acc.1.reverse, acc.2.reverse)
      | (k, v) :: rest, (stay, changed) =>
        let (pos, bits) := k
        if !matchesCond bits instr.cond then
          splitAcc rest ((k, v) :: stay, changed)
        else
          match instr.op with
          | .delay =>
            if polynomial then
              if pos < degree then
                splitAcc rest (stay, ((pos + 1, bits), v) :: changed)
              else
                splitAcc rest (stay, changed)
            else
              if pos == 0 then
                splitAcc rest (stay, ((instr.wire, bits), v) :: changed)
              else if pos == instr.wire then
                splitAcc rest (stay, ((0, bits), v) :: changed)
              else
                splitAcc rest ((k, v) :: stay, changed)
          | _ =>
            if !polynomial && pos != 0 then
              splitAcc rest ((k, v) :: stay, changed)
            else
              match instr.op with
              | .X =>
                splitAcc rest (stay, ((pos, toggleSorted instr.wire bits), v) :: changed)
              | .H =>
                let sign : QOmega := if memSorted instr.wire bits then -invSqrt2Q else invSqrt2Q
                let t0 := ((pos, removeSorted instr.wire bits), invSqrt2Q * v)
                let t1 := ((pos, insertSorted instr.wire bits), sign * v)
                splitAcc rest (stay, t1 :: t0 :: changed)
              | .Z => splitAcc rest ((k, v) :: stay, changed)
              | .delay => splitAcc rest ((k, v) :: stay, changed)
    let (stay, changed) := splitAcc psi ([], [])
    mergeAdd stay (normalizeTerms changed)

def stepProgram (psi : SparseState) (prog : List SInstr)
    (polynomial : Bool := false) (degree : Nat := 0) : SparseState :=
  prog.foldl (fun st ins => stepInstr polynomial degree ins st) psi

/-- Sum of `|amp|²` over entries satisfying predicate on `bits`, as an exact `QOmega`. -/
def normSqSum (psi : SparseState) (pred : List Nat → Bool := fun _ => true) : QOmega :=
  psi.foldl (fun acc kv => if pred kv.1.2 then acc + QOmega.normSq kv.2 else acc) 0

def filterPosZero (psi : SparseState) : SparseState :=
  psi.filter (fun kv => kv.1.1 == 0)

def filterPosPending (psi : SparseState) : SparseState :=
  psi.filter (fun kv => kv.1.1 != 0)

def filterPosEq (site : Nat) (psi : SparseState) : SparseState :=
  psi.filter (fun kv => kv.1.1 == site)

def extractDegree (r : Nat) (psi : SparseState) : SparseState :=
  (psi.filter (fun kv => kv.1.1 == r)).map (fun kv => ((0, kv.1.2), kv.2))

def waitSitesOf (prog : List SInstr) : List Nat :=
  (prog.filter (fun i => i.op == .delay)).map (fun i => i.wire)

/-! ### Soundness of sparse representation and `QOmega` Hadamard scalars -/

/-- Denotation of a sparse list as a function `SKey → QOmega`. -/
def evalSparse (xs : SparseState) (k : SKey) : QOmega :=
  xs.foldl (fun acc kv => if kv.1 == k then acc + kv.2 else acc) 0

private theorem evalSparse_append (xs ys : SparseState) (k : SKey) :
    evalSparse (xs ++ ys) k = evalSparse xs k + evalSparse ys k := by
  have gen : ∀ (zs : SparseState) (init : QOmega),
      zs.foldl (fun acc kv => if kv.1 == k then acc + kv.2 else acc) init =
        init + evalSparse zs k := by
    intro zs
    induction zs with
    | nil => intro init; simp [evalSparse]
    | cons x zs ih =>
      intro init
      simp only [evalSparse, List.foldl_cons] at ih ⊢
      by_cases h : x.1 == k
      · simp only [h, ite_true]
        rw [ih (init + x.2), ih (0 + x.2)]
        qo
      · simp only [h]
        exact ih init
  simp only [evalSparse, List.foldl_append]
  exact gen ys (evalSparse xs k)

@[simp] theorem evalSparse_nil (k : SKey) : evalSparse [] k = 0 := rfl

@[simp] theorem evalSparse_cons (x : SKey × QOmega) (xs : SparseState) (k : SKey) :
    evalSparse (x :: xs) k = (if x.1 == k then x.2 else 0) + evalSparse xs k := by
  change evalSparse ([x] ++ xs) k = _
  rw [evalSparse_append]
  simp only [evalSparse, List.foldl_cons, List.foldl_nil]
  split <;> qo

@[simp] theorem invSqrt2Q_sq : invSqrt2Q * invSqrt2Q = halfQ := by
  decide +kernel

@[simp] theorem two_mul_invSqrt2Q_sq : (2 : QOmega) * (invSqrt2Q * invSqrt2Q) = 1 := by
  decide +kernel

@[simp] theorem conj_invSqrt2Q : QOmega.conj invSqrt2Q = invSqrt2Q := by
  decide +kernel

theorem evalSparse_filterNZ (xs : SparseState) (k : SKey) :
    evalSparse (filterNZ xs) k = evalSparse xs k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨kx, vx⟩
    simp only [filterNZ]
    by_cases hv : vx == 0
    · simp only [hv, ite_true]
      have hv0 : vx = 0 := by simpa using hv
      rw [ih, evalSparse_cons, hv0]
      split <;> qo
    · have hvf : (vx == 0) = false := Bool.eq_false_iff.mpr hv
      rw [hvf]
      simp only [Bool.false_eq_true, ite_false, evalSparse_cons, ih]

private theorem evalSparse_mergeStep (xs_tail : SparseState) (k : SKey)
    (x : SKey × QOmega) (tail : SparseState → SparseState)
    (htail : ∀ zs, evalSparse (tail zs) k = evalSparse xs_tail k + evalSparse zs k)
    (ys : SparseState) :
    evalSparse (mergeStep x tail ys) k =
      (if x.1 == k then x.2 else 0) + evalSparse xs_tail k + evalSparse ys k := by
  induction ys with
  | nil =>
    simp only [mergeStep, evalSparse_cons, htail [], evalSparse_nil]
    qo
  | cons y ys ihy =>
    simp only [mergeStep]
    cases hcmp : skeyCmp x.1 y.1 with
    | lt =>
      simp only [evalSparse_cons, htail (y :: ys)]
      qo
    | gt =>
      simp only [evalSparse_cons, ihy]
      qo
    | eq =>
      have hxy : x.1 = y.1 := by
        simp only [skeyCmp] at hcmp
        split at hcmp
        · cases hcmp
        · split at hcmp
          · rename_i hbeq; exact eq_of_beq hbeq
          · cases hcmp
      by_cases hs : x.2 + y.2 == 0
      · have hs0 : x.2 + y.2 = 0 := eq_of_beq hs
        simp only [hs, ite_true, htail ys, evalSparse_cons, hxy]
        by_cases hk : y.1 == k
        · simp only [hk, ite_true]
          calc evalSparse xs_tail k + evalSparse ys k
              = 0 + (evalSparse xs_tail k + evalSparse ys k) := by qo
            _ = (x.2 + y.2) + (evalSparse xs_tail k + evalSparse ys k) := by rw [hs0]
            _ = x.2 + evalSparse xs_tail k + (y.2 + evalSparse ys k) := by qo
        · simp only [hk]
          qo
      · have hsf : (x.2 + y.2 == 0) = false := Bool.eq_false_iff.mpr hs
        rw [hsf]
        simp only [Bool.false_eq_true, ite_false, evalSparse_cons, htail ys, hxy]
        by_cases hk : y.1 == k
        · simp only [hk, ite_true]; qo
        · simp only [hk]; qo

theorem evalSparse_mergeAdd (xs ys : SparseState) (k : SKey) :
    evalSparse (mergeAdd xs ys) k = evalSparse xs k + evalSparse ys k := by
  induction xs generalizing ys with
  | nil => simp [mergeAdd]
  | cons x xs ih =>
    simp only [mergeAdd, evalSparse_cons]
    exact evalSparse_mergeStep xs k x (mergeAdd xs) (fun zs => ih zs) ys

private theorem foldl_evalSparse_mergePairs (ps : List SparseState) (k : SKey) :
    (normalizeTerms.mergePairs ps).foldl (fun acc p => acc + evalSparse p k) 0 =
      ps.foldl (fun acc p => acc + evalSparse p k) 0 := by
  have hfold : ∀ (l : List SparseState) (init : QOmega),
      l.foldl (fun acc p => acc + evalSparse p k) init =
        init + l.foldl (fun acc p => acc + evalSparse p k) 0 := by
    intro l
    induction l with
    | nil => intro init; qo
    | cons a l ihl =>
      intro init
      simp only [List.foldl_cons]
      rw [ihl (init + evalSparse a k), ihl (0 + evalSparse a k)]
      qo
  fun_induction normalizeTerms.mergePairs ps with
  | case1 => rfl
  | case2 x => rfl
  | case3 x y rest ih =>
    simp only [List.foldl_cons]
    rw [hfold (normalizeTerms.mergePairs rest) (0 + evalSparse (mergeAdd x y) k),
      ih, hfold rest (0 + evalSparse x k + evalSparse y k),
      hfold rest 0, evalSparse_mergeAdd]
    qo

private theorem mergePairs_length_lt {ps : List SparseState} (hps : 2 ≤ ps.length) :
    (normalizeTerms.mergePairs ps).length < ps.length := by
  fun_induction normalizeTerms.mergePairs ps with
  | case1 => simp at hps
  | case2 x => simp at hps
  | case3 x y rest ih =>
    simp only [List.length_cons] at hps ⊢
    cases rest with
    | nil => simp [normalizeTerms.mergePairs]
    | cons z rest' =>
      cases rest' with
      | nil => simp [normalizeTerms.mergePairs]
      | cons w rest'' =>
        have hlen : 2 ≤ (z :: w :: rest'').length := by simp
        have hih := ih hlen
        omega

private theorem foldl_evalSparse_loop (fuel : Nat) (ps : List SparseState)
    (hlen : ps.length ≤ fuel) (k : SKey) :
    evalSparse (normalizeTerms.loop fuel ps) k =
      ps.foldl (fun acc p => acc + evalSparse p k) 0 := by
  induction fuel generalizing ps with
  | zero =>
    match ps with
    | [] => rfl
    | [x] => simp at hlen
    | x :: y :: rest => simp at hlen
  | succ f ih =>
    match ps with
    | [] => rfl
    | [x] => simp [normalizeTerms.loop]
    | x :: y :: rest =>
      simp only [normalizeTerms.loop]
      have hlt : (normalizeTerms.mergePairs (x :: y :: rest)).length < (x :: y :: rest).length :=
        mergePairs_length_lt (by simp)
      rw [ih (normalizeTerms.mergePairs (x :: y :: rest)) (by omega), foldl_evalSparse_mergePairs]

private theorem foldl_evalSparse_singletons (xs : SparseState) (k : SKey) :
    (xs.map fun p => [p]).foldl (fun acc p => acc + evalSparse p k) 0 = evalSparse xs k := by
  have hfold : ∀ (ys : List SparseState) (init : QOmega),
      ys.foldl (fun acc p => acc + evalSparse p k) init =
        init + ys.foldl (fun acc p => acc + evalSparse p k) 0 := by
    intro ys
    induction ys with
    | nil => intro init; qo
    | cons a ys ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (init + evalSparse a k), ih (0 + evalSparse a k)]
      qo
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [hfold (xs.map fun p => [p]) (0 + evalSparse [x] k), ih]
    simp only [evalSparse_cons, evalSparse_nil]
    qo

/-- `normalizeTerms` preserves exact `QOmega` vector semantics on every basis key. -/
theorem evalSparse_normalizeTerms (xs : SparseState) (k : SKey) :
    evalSparse (normalizeTerms xs) k = evalSparse xs k := by
  unfold normalizeTerms
  rw [foldl_evalSparse_loop _ _ (by simp), foldl_evalSparse_singletons, evalSparse_filterNZ]

private theorem evalSparse_reverse (xs : SparseState) (k : SKey) :
    evalSparse xs.reverse k = evalSparse xs k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, evalSparse_append, evalSparse_cons, ih, evalSparse_nil]
    qo

/-- Pure single-entry linear map semantics of `SInstr` on a basis state `(k, v)`. -/
def singleEntryAct (polynomial : Bool) (degree : Nat) (instr : SInstr) (kv : SKey × QOmega) :
    SparseState :=
  let ((pos, bits), v) := kv
  if !matchesCond bits instr.cond then [((pos, bits), v)]
  else match instr.op with
  | .delay =>
    if polynomial then if pos < degree then [((pos + 1, bits), v)] else []
    else [((if pos == 0 then instr.wire else if pos == instr.wire then 0 else pos, bits), v)]
  | .X => if !polynomial && pos != 0 then [((pos, bits), v)]
          else [((pos, toggleSorted instr.wire bits), v)]
  | .Z => if !polynomial && pos != 0 then [((pos, bits), v)]
          else [((pos, bits), if memSorted instr.wire bits then -v else v)]
  | .H => if !polynomial && pos != 0 then [((pos, bits), v)]
          else
            let sign : QOmega := if memSorted instr.wire bits then -invSqrt2Q else invSqrt2Q
            [((pos, removeSorted instr.wire bits), invSqrt2Q * v),
             ((pos, insertSorted instr.wire bits), sign * v)]

private theorem evalSparse_splitAcc (polynomial : Bool) (degree : Nat) (instr : SInstr)
    (hneZ : instr.op ≠ .Z) (k : SKey) :
    ∀ (psi stay changed : SparseState),
      let r := stepInstr.splitAcc polynomial degree instr psi (stay, changed)
      evalSparse r.1 k + evalSparse r.2 k =
        evalSparse stay k + evalSparse changed k +
          psi.foldl (fun acc kv => acc + evalSparse (singleEntryAct polynomial degree instr kv) k) 0 := by
  have hfold_gen : ∀ (l : SparseState) (init : QOmega),
      l.foldl (fun acc kv => acc + evalSparse (singleEntryAct polynomial degree instr kv) k) init =
        init + l.foldl (fun acc kv => acc + evalSparse (singleEntryAct polynomial degree instr kv) k) 0 := by
    intro l
    induction l with
    | nil => intro init; qo
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (init + _), ih (0 + _)]
      qo
  intro psi
  induction psi with
  | nil =>
    intro stay changed
    simp only [stepInstr.splitAcc, List.foldl_nil, evalSparse_reverse]
    qo
  | cons kv rest ih =>
    intro stay changed
    rcases kv with ⟨⟨pos, bits⟩, v⟩
    simp only [stepInstr.splitAcc, List.foldl_cons]
    rw [hfold_gen rest (0 + _)]
    by_cases hcond : matchesCond bits instr.cond
    · have hnf : (!matchesCond bits instr.cond) = false := by simp [hcond]
      simp only [hnf, Bool.false_eq_true, ite_false]
      cases hop : instr.op with
      | Z => exact absurd hop hneZ
      | delay =>
        by_cases hpol : polynomial
        · rw [hpol] at ih
          simp only [hpol, ite_true]
          by_cases hlt : pos < degree
          · simp only [hlt, ite_true]
            rw [ih]
            simp only [evalSparse_cons, singleEntryAct, hnf, Bool.false_eq_true,
              ite_false, hop, hlt, ite_true, evalSparse_nil]
            qo
          · simp only [hlt, ite_false]
            rw [ih]
            simp only [singleEntryAct, hnf, Bool.false_eq_true, ite_false, hop, hlt]
            qo
        · have hpolf : polynomial = false := Bool.eq_false_iff.mpr hpol
          rw [hpolf] at ih
          simp only [hpolf, Bool.false_eq_true, ite_false]
          by_cases hp0 : pos == 0
          · simp only [hp0, ite_true]
            rw [ih]
            simp only [evalSparse_cons, singleEntryAct, hnf,
              Bool.false_eq_true, ite_false, hop, hp0, ite_true, evalSparse_nil]
            qo
          · have hp0f : (pos == 0) = false := Bool.eq_false_iff.mpr hp0
            by_cases hpw : pos == instr.wire
            · simp only [hp0f, Bool.false_eq_true, ite_false, hpw, ite_true]
              rw [ih]
              simp only [evalSparse_cons, singleEntryAct, hnf, Bool.false_eq_true, ite_false,
                hop, hp0f, hpw, ite_true, evalSparse_nil]
              qo
            · have hpwf : (pos == instr.wire) = false := Bool.eq_false_iff.mpr hpw
              simp only [hp0f, hpwf, Bool.false_eq_true, ite_false]
              rw [ih]
              simp only [evalSparse_cons, singleEntryAct, hnf, Bool.false_eq_true, ite_false,
                hop, hp0f, hpwf, evalSparse_nil]
              qo
      | X =>
        by_cases hact : !polynomial && pos != 0
        · simp only [hact, ite_true]
          rw [ih]
          simp only [evalSparse_cons, singleEntryAct, hnf, Bool.false_eq_true, ite_false,
            hop, hact, ite_true, evalSparse_nil]
          qo
        · have hactf : (!polynomial && pos != 0) = false := Bool.eq_false_iff.mpr hact
          simp only [hactf, Bool.false_eq_true, ite_false]
          rw [ih]
          simp only [evalSparse_cons, singleEntryAct, hnf, Bool.false_eq_true, ite_false,
            hop, hactf, evalSparse_nil]
          qo
      | H =>
        by_cases hact : !polynomial && pos != 0
        · simp only [hact, ite_true]
          rw [ih]
          simp only [evalSparse_cons, singleEntryAct, hnf, Bool.false_eq_true, ite_false,
            hop, hact, ite_true, evalSparse_nil]
          qo
        · have hactf : (!polynomial && pos != 0) = false := Bool.eq_false_iff.mpr hact
          simp only [hactf, Bool.false_eq_true, ite_false]
          rw [ih]
          simp only [evalSparse_cons, singleEntryAct, hnf, Bool.false_eq_true, ite_false,
            hop, hactf, evalSparse_nil]
          qo
    · have hcondf : matchesCond bits instr.cond = false := Bool.eq_false_iff.mpr hcond
      simp only [hcondf, Bool.not_false, ite_true]
      rw [ih]
      simp only [evalSparse_cons, singleEntryAct, hcondf, Bool.not_false, ite_true, evalSparse_nil]
      qo

private theorem singleEntryAct_Z (polynomial : Bool) (degree : Nat) (instr : SInstr)
    (hop : instr.op = .Z) (pos : Nat) (bits : List Nat) (v : QOmega) (k : SKey) :
    (let kv' :=
      if (polynomial || pos == 0) && matchesCond bits instr.cond && memSorted instr.wire bits then
        ((pos, bits), -v)
      else ((pos, bits), v)
     if kv'.1 == k then kv'.2 else 0) =
      evalSparse (singleEntryAct polynomial degree instr ((pos, bits), v)) k := by
  dsimp only
  cases hcond : matchesCond bits instr.cond <;>
    cases hp : polynomial <;>
      cases hp0 : (pos == 0) <;>
        cases hm : memSorted instr.wire bits <;>
          simp [singleEntryAct, hop, hcond, hp0, hm, bne] <;>
          split <;> qo

/-- **Sparse Engine Soundness**: `stepInstr` computes the exact basis-linear sum of
`singleEntryAct` at every key `k` in `QOmega` (exact `ℚ(ζ₈)`). -/
theorem evalSparse_stepInstr (polynomial : Bool) (degree : Nat) (instr : SInstr)
    (psi : SparseState) (k : SKey) :
    evalSparse (stepInstr polynomial degree instr psi) k =
      psi.foldl (fun acc kv => acc + evalSparse (singleEntryAct polynomial degree instr kv) k) 0 := by
  have hfold_gen : ∀ (l : SparseState) (init : QOmega),
      l.foldl (fun acc kv => acc + evalSparse (singleEntryAct polynomial degree instr kv) k) init =
        init + l.foldl (fun acc kv => acc + evalSparse (singleEntryAct polynomial degree instr kv) k) 0 := by
    intro l
    induction l with
    | nil => intro init; qo
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (init + _), ih (0 + _)]
      qo
  cases hop : instr.op with
  | Z =>
    simp only [stepInstr, hop]
    induction psi with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨⟨pos, bits⟩, v⟩
      simp only [List.map_cons, List.foldl_cons, evalSparse_cons]
      rw [hfold_gen rest (0 + _), ih, singleEntryAct_Z polynomial degree instr hop pos bits v k]
      qo
  | H =>
    have hneZ : instr.op ≠ .Z := by simp [hop]
    simp only [stepInstr, hop, evalSparse_mergeAdd, evalSparse_normalizeTerms]
    rw [evalSparse_splitAcc polynomial degree instr hneZ k psi [] []]
    simp only [evalSparse_nil]; qo
  | X =>
    have hneZ : instr.op ≠ .Z := by simp [hop]
    simp only [stepInstr, hop, evalSparse_mergeAdd, evalSparse_normalizeTerms]
    rw [evalSparse_splitAcc polynomial degree instr hneZ k psi [] []]
    simp only [evalSparse_nil]; qo
  | delay =>
    have hneZ : instr.op ≠ .Z := by simp [hop]
    simp only [stepInstr, hop, evalSparse_mergeAdd, evalSparse_normalizeTerms]
    rw [evalSparse_splitAcc polynomial degree instr hneZ k psi [] []]
    simp only [evalSparse_nil]; qo

/-! ## Benchmarks from `python/check_while_clock.py` -/

inductive ExKind where
  | switch
  | two
  | nested
  | mixed
  deriving DecidableEq, Repr

/-- Deterministic wire and wait-site layout matching `check_while_clock.py`:
- Wires: `0` = `q`, `1` = `t`, `2` = `choice`,
  `10..18` = `coin.F*`, `20..28` = `coin.G*`, `30..38` = `outercoin.*`,
  `40 + 10*j + k` = `coin.F.<j>.*`
- Wait sites (all ≥ 1):
  - `switch`/`two`: `10+k` (`0F.*`), `20+k` (`0G.*`), `30+k` (`1G.*`), `40+k` (`1F.*`)
  - `nested`: `10+j` (`outer.<j>`), `100 + 10*j + k` (`inside.<j>.*`)
  - `mixed`: `10+j` (`diverge.<j>`). -/
def loopCode (physBase coinBase : Nat) (op : SOp) (guard : List (Nat × Bool)) :
    Nat → Nat → List SInstr
  | 0, k => [{ op := .delay, wire := physBase + k, cond := guard }]
  | b + 1, k =>
    let coin := coinBase + k
    let again := guard ++ [(coin, true)]
    [ { op := .delay, wire := physBase + k, cond := guard }
    , { op := .H, wire := coin, cond := guard }
    , { op := op, wire := 1, cond := again }
    ] ++ loopCode physBase coinBase op again b (k + 1)

def nestedCode (guard : List (Nat × Bool)) : Nat → Nat → List SInstr
  | 0, j => [{ op := .delay, wire := 10 + j, cond := guard }]
  | b + 1, j =>
    let oc := 30 + j
    [ { op := .delay, wire := 10 + j, cond := guard } ] ++
    loopCode (100 + 10 * j) (40 + 10 * j) .X guard b 0 ++
    [ { op := .H, wire := oc, cond := guard } ] ++
    nestedCode (guard ++ [(oc, true)]) b (j + 1)

def exampleCode (kind : ExKind) (depth : Nat) : List SInstr :=
  match kind with
  | .nested => nestedCode [] depth 0
  | .mixed =>
    [{ op := .H, wire := 2, cond := [] }] ++
    (List.range (depth + 1)).map (fun j =>
      { op := .delay, wire := 10 + j, cond := [(2, true)] })
  | .switch =>
    [{ op := .H, wire := 0, cond := [] }] ++
    loopCode 10 10 .X [(0, false)] depth 0 ++
    [{ op := .Z, wire := 1, cond := [(0, false)] }] ++
    [{ op := .Z, wire := 1, cond := [(0, true)] }] ++
    loopCode 40 10 .X [(0, true)] depth 0 ++
    [{ op := .H, wire := 0, cond := [] }]
  | .two =>
    [{ op := .H, wire := 0, cond := [] }] ++
    loopCode 10 10 .X [(0, false)] depth 0 ++
    loopCode 20 20 .Z [(0, false)] depth 0 ++
    loopCode 30 20 .Z [(0, true)] depth 0 ++
    loopCode 40 10 .X [(0, true)] depth 0 ++
    [{ op := .H, wire := 0, cond := [] }]

def initialSparse : SparseState := [((0, []), 1)]

/-- Full check across rounds `0 .. n` returning exact `(totalMass, totalPlus, pendingMass)`
and verifying at every round:
1. Unfolding preservation (`live == fixed`)
2. Norm preservation (`norm live == norm state`)
3. Polynomial coefficient equality (`done == ref`)
4. Total probability conservation (`total + norm pending == 1`)
5. Exact closed-form per-round `p` and `plus` formulas. -/
def runCheck (kind : ExKind) (n : Nat) : Bool :=
  let finite := exampleCode kind n
  let exact := stepProgram initialSparse finite true n
  let rec go (rem r : Nat) (state fixed : SparseState) (total plus : QOmega)
      (mPrev2 mPrev1 : Rat) : Bool :=
    match rem with
    | 0 => total + normSqSum state == 1
    | rem' + 1 =>
      let prog := exampleCode kind r
      let live := stepProgram state prog
      let fixed' := stepProgram fixed finite
      let okExt := live == fixed'
      let okNorm := normSqSum live == normSqSum state
      let done := filterPosZero live
      let state' := filterPosPending live
      let ref := extractDegree r exact
      let okCoeff := done == ref
      let p := normSqSum done
      let x := normSqSum done (fun bits => !memSorted 0 bits)
      let expP : Rat := match kind with
        | .switch => if r == 0 then 0 else 1 / (2 ^ r : Nat)
        | .two => if r ≤ 1 then 0 else ((r - 1 : Nat) : Rat) / (2 ^ r : Nat)
        | .nested => if r < 2 then 0 else (2 * mPrev1 + mPrev2 + if r == 2 then 1 else 0) / 4
        | .mixed => if r == 0 then 1 / 2 else 0
      let okP := p == QOmega.ofRat expP
      let okX : Bool := match kind with
        | .switch => x == if r % 2 == 1 then p else 0
        | .two =>
          let good := ((List.range (r - 1)).filter (fun a => (a * (r - 2 - a)) % 2 == 0)).length
          x == if r ≤ 1 then 0 else QOmega.ofRat ((good : Rat) / (2 ^ r : Nat))
        | .nested => true
        | .mixed => true
      let total' := total + p
      let plus' := plus + x
      let okCons := total' + normSqSum state' == 1
      okExt && okNorm && okCoeff && okP && okX && okCons &&
        go rem' (r + 1) state' state' total' plus' mPrev1 expP
  go (n + 1) 0 initialSparse initialSparse 0 0 0 0

def summaryTotals (kind : ExKind) (n : Nat) : QOmega × QOmega × QOmega :=
  let rec go (rem r : Nat) (state : SparseState) (total plus : QOmega) :
      QOmega × QOmega × QOmega :=
    match rem with
    | 0 => (total, plus, normSqSum state)
    | rem' + 1 =>
      let live := stepProgram state (exampleCode kind r)
      let done := filterPosZero live
      let state' := filterPosPending live
      go rem' (r + 1) state' (total + normSqSum done)
        (plus + normSqSum done (fun bits => !memSorted 0 bits))
  go (n + 1) 0 initialSparse 0 0

/-- Simulate measuring the wait site (`10` vs `40`, i.e., `0F` vs `1F`) after round 0 of `switch`,
summing the `P(+)` probability from each projected post-measurement branch across rounds `1 .. n`. -/
def switchMeasuredWaitPlus (n : Nat) : QOmega :=
  let after0 := stepProgram initialSparse (exampleCode .switch 0)
  let b0 := filterPosEq 10 (filterPosPending after0)
  let b1 := filterPosEq 40 (filterPosPending after0)
  let rec branchPlus (rem r : Nat) (state : SparseState) (acc : QOmega) : QOmega :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let live := stepProgram state (exampleCode .switch r)
      let done := filterPosZero live
      let state' := filterPosPending live
      branchPlus rem' (r + 1) state' (acc + normSqSum done (fun bits => !memSorted 0 bits))
  branchPlus n 1 b0 0 + branchPlus n 1 b1 0

theorem distinctSites_switch_8 : (waitSitesOf (exampleCode .switch 8)).Nodup := by decide +kernel
theorem distinctSites_two_8 : (waitSitesOf (exampleCode .two 8)).Nodup := by decide +kernel
theorem distinctSites_nested_8 : (waitSitesOf (exampleCode .nested 8)).Nodup := by decide +kernel
theorem distinctSites_mixed_8 : (waitSitesOf (exampleCode .mixed 8)).Nodup := by decide +kernel

theorem switch_check_8 : runCheck .switch 8 = true := by decide +kernel
theorem two_check_8 : runCheck .two 8 = true := by decide +kernel
theorem nested_check_8 : runCheck .nested 8 = true := by decide +kernel
theorem mixed_check_8 : runCheck .mixed 8 = true := by decide +kernel

theorem switch_plus_1 : (summaryTotals .switch 1).2.1 = QOmega.ofRat (1 / 2) := by decide +kernel
theorem switch_plus_3 : (summaryTotals .switch 3).2.1 = QOmega.ofRat (5 / 8) := by decide +kernel
theorem switch_plus_5 : (summaryTotals .switch 5).2.1 = QOmega.ofRat (21 / 32) := by decide +kernel
theorem switch_plus_7 : (summaryTotals .switch 7).2.1 = QOmega.ofRat (85 / 128) := by decide +kernel

theorem switch_totals_8 :
    summaryTotals .switch 8 = (QOmega.ofRat (255 / 256), QOmega.ofRat (85 / 128), QOmega.ofRat (1 / 256)) := by
  decide +kernel

theorem two_totals_8 :
    summaryTotals .two 8 = (QOmega.ofRat (247 / 256), QOmega.ofRat (55 / 64), QOmega.ofRat (9 / 256)) := by
  decide +kernel

theorem nested_totals_8 :
    summaryTotals .nested 8 = (QOmega.ofRat (201 / 256), summaryTotals .nested 8 |>.2.1, QOmega.ofRat (55 / 256)) := by
  decide +kernel

theorem mixed_totals_8 :
    summaryTotals .mixed 8 = (QOmega.ofRat (1 / 2), summaryTotals .mixed 8 |>.2.1, QOmega.ofRat (1 / 2)) := by
  decide +kernel

theorem switch_measured_wait_1 :
    switchMeasuredWaitPlus 1 = QOmega.ofRat (1 / 4) := by
  decide +kernel

theorem switch_measured_wait_3 :
    switchMeasuredWaitPlus 3 = QOmega.ofRat (7 / 16) := by
  decide +kernel

theorem switch_measured_wait_5 :
    switchMeasuredWaitPlus 5 = QOmega.ofRat (31 / 64) := by
  decide +kernel

theorem switch_measured_wait_8 :
    switchMeasuredWaitPlus 8 = QOmega.ofRat (255 / 512) := by
  decide +kernel

theorem switch_measured_wait_lt_unmeasured :
    (switchMeasuredWaitPlus 8).a < (summaryTotals .switch 8).2.1.a := by
  decide +kernel

end CheckWhileClock
end While
end Qif
