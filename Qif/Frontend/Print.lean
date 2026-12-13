import Qif.Frontend.Elab

/-!
# Printing elaborated derivations

* `termToString`: a readable rendering of an intrinsic derivation `Term m Γ a`.  Variables are
  positions, so names are threaded through the `Split`s and `Exchange`s: a binder introduces
  `xₖ` (`k` = binding depth) and every premise receives the names of its own sub-context.
  `mux(c, arm₀, arm₁)` lists the arms in internal order; `if c then t else e` is `cif` with arms
  `(else, then)`.
* `programToString`: the globals (in definition order) and the entry type.
* `skel`: a kernel-friendly preorder skeleton (`List Nat`) of a derivation (constructor tags,
  gates and constants; splits omitted), used to state syntactic facts about elaborated programs
  as `decide +kernel` theorems, e.g. the dialect round trip of `qif`.
-/

namespace Qif.Frontend

open Qif

/-! ## Names along splits and exchanges -/

/-- Distribute a list of names along a split. -/
def splitNames {α : Type} {Γ Γ₁ Γ₂ : Ctx} : Split Γ Γ₁ Γ₂ → List α → List α × List α
  | .nil, _ => ([], [])
  | .left s, x :: xs => let r := splitNames s xs; (x :: r.1, r.2)
  | .right s, x :: xs => let r := splitNames s xs; (r.1, x :: r.2)
  | .left s, [] => splitNames s []
  | .right s, [] => splitNames s []

/-- Permute a list of names along an exchange. -/
def exchNames {α : Type} {Γ Δ : Ctx} : Exchange Γ Δ → List α → List α
  | .refl, l => l
  | .swap, a :: b :: l => b :: a :: l
  | .swap, l => l
  | .keep e, a :: l => a :: exchNames e l
  | .keep _, [] => []
  | .comp e₁ e₂, l => exchNames e₂ (exchNames e₁ l)

/-- Gate names. -/
def gateName : Gate → String
  | .x => "X" | .y => "Y" | .z => "Z" | .h => "H" | .s => "S" | .sdg => "Sdg" | .t => "T"
  | .tdg => "Tdg" | .cx => "CX" | .cz => "CZ" | .swap => "SWAP" | .ccx => "CCX"
  | .call i _ => s!"call{i}"

/-- Render a derivation; `k` is the next fresh name index, `ns` the names of `Γ`. -/
def renderTerm : {m : Mode} → {Γ : Ctx} → {a : Ty} → Nat → List String → Term m Γ a → String
  | _, _, _, _, ns, .var .. => ns.headD "?"
  | _, _, _, _, _, .unit => "()"
  | _, _, _, k, ns, .exch e t => renderTerm k (exchNames e ns) t
  | _, _, _, k, ns, .lam (a := A) t =>
    let x := s!"x{k}"
    s!"(λ({x} : {renderTy A}). {renderTerm (k + 1) (x :: ns) t})"
  | _, _, _, k, ns, .app s f x =>
    let r := splitNames s ns
    s!"({renderTerm k r.1 f} {renderTerm k r.2 x})"
  | _, _, _, k, ns, .pair s t u =>
    let r := splitNames s ns
    s!"({renderTerm k r.1 t} ⊗ {renderTerm k r.2 u})"
  | _, _, _, k, ns, .letUnit s t u =>
    let r := splitNames s ns
    s!"(let () = {renderTerm k r.1 t} in {renderTerm k r.2 u})"
  | _, _, _, k, ns, .letPair s t u =>
    let r := splitNames s ns
    let x := s!"x{k}"
    let y := s!"x{k + 1}"
    s!"(let ({x} ⊗ {y}) = {renderTerm k r.1 t} in {renderTerm (k + 2) (x :: y :: r.2) u})"
  | _, _, _, _, _, .gate g => gateName g
  | _, _, _, _, _, .inj n N _ => s!"(inj {n} {N})"
  | _, _, _, _, _, .cast a b .. => s!"cast[{renderTy a} ≅ {renderTy b}]"
  | _, _, _, k, ns, .seq s t u =>
    let r := splitNames s ns
    s!"({renderTerm k r.1 t} ◁ {renderTerm k r.2 u})"
  | _, _, _, k, ns, .letSeq s s' M N₁ N₂ =>
    let r := splitNames s ns
    let r' := splitNames s' r.2
    let h := s!"x{k}"
    let q := s!"x{k + 1}"
    s!"(let {h} ◁ {q} = {renderTerm k r.1 M} in ({renderTerm (k + 2) (h :: r'.1) N₁} ◁ \
      {renderTerm (k + 2) (q :: r'.2) N₂}))"
  | _, _, _, k, ns, .awaitQ _ t => s!"({renderTerm k ns t} |> await)"
  | _, _, _, k, ns, .expose _ t => s!"({renderTerm k ns t} |> expose)"
  | _, _, _, k, ns, .assocL t => s!"({renderTerm k ns t} |> assocL)"
  | _, _, _, k, ns, .assocR t => s!"({renderTerm k ns t} |> assocR)"
  | _, _, _, k, ns, .interch t => s!"({renderTerm k ns t} |> interch)"
  | _, _, _, k, ns, .mux s c t e =>
    let r := splitNames s ns
    s!"mux({renderTerm k r.1 c}, {renderTerm k r.2 t}, {renderTerm k r.2 e})"
  | _, _, _, k, ns, .embed _ _ t => "embed { " ++ renderTerm k ns t ++ " }"
  | _, _, _, _, _, .meas => "meas"
  | _, _, _, _, _, .bconst b => if b then "true" else "false"
  | _, _, _, _, _, .ket b => if b then "|1⟩" else "|0⟩"
  | _, _, _, k, ns, .cif _ s c t e =>
    let r := splitNames s ns
    s!"(if {renderTerm k r.1 c} then {renderTerm k r.2 e} else {renderTerm k r.2 t})"
  | _, _, _, _, _, .glob name _ => name
  | _, _, _, k, _, .cwhile (X := X) i _ body =>
    let x := s!"x{k}"
    let tag := if i = 0 then "while" else s!"while#{i}"
    s!"({tag} ({x} : {renderTy X}) => {renderTerm (k + 1) [x] body})"

/-- Render a closed (or open, with given names) derivation. -/
def termToString {m : Mode} {Γ : Ctx} {a : Ty} (t : Term m Γ a) (names : List String := []) :
    String :=
  renderTerm 0 names t

/-- Render a program: every global with its type and elaborated body, then the entry. -/
def programToString (p : Program) : String :=
  let defs := p.globals.map fun d => s!"def {d.name} : {renderTy d.ty} :=\n  {termToString d.body}"
  "\n".intercalate defs ++ s!"\n-- entry: main : {renderTy p.ty}"

/-! ## Skeletons -/

/-- A numeric code for gates. -/
def gateCode : Gate → List Nat
  | .x => [0] | .y => [1] | .z => [2] | .h => [3] | .s => [4] | .sdg => [5] | .t => [6]
  | .tdg => [7] | .cx => [8] | .cz => [9] | .swap => [10] | .ccx => [11]
  | .call i k => [12, i, k]

/-- Prefix code of a type. -/
def tyCode : Ty → List Nat
  | .one => [0]
  | .bit => [1]
  | .qreg k => [2, k]
  | .tensor a b => 3 :: (tyCode a ++ tyCode b)
  | .seq a b => 4 :: (tyCode a ++ tyCode b)
  | .arr a b => 5 :: (tyCode a ++ tyCode b)

/-- The left/right choices of a split (`0` = left premise, `1` = right premise). -/
def splitBits {Γ Γ₁ Γ₂ : Ctx} : Split Γ Γ₁ Γ₂ → List Nat
  | .nil => []
  | .left s => 0 :: splitBits s
  | .right s => 1 :: splitBits s

/-- Prefix code of a split. -/
def splitCode {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) : List Nat :=
  (splitBits s).length :: splitBits s

/-- Prefix code of an exchange. -/
def exchCode {Γ Δ : Ctx} : Exchange Γ Δ → List Nat
  | .refl => [0]
  | .swap => [1]
  | .keep e => 2 :: exchCode e
  | .comp e₁ e₂ => 3 :: (exchCode e₁ ++ exchCode e₂)

/-- Preorder skeleton of a derivation: a tag per constructor, with the variable and binder
types, every `Split` and `Exchange`, gates and constants (only `glob` names and proofs are
omitted).  It is a prefix code, so equal skeletons mean equal derivation trees. -/
def skel : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → List Nat
  | _, _, _, .var a _ => 0 :: tyCode a
  | _, _, _, .unit => [1]
  | _, _, _, .exch e t => 2 :: (exchCode e ++ skel t)
  | _, _, _, .lam (a := A) t => 3 :: (tyCode A ++ skel t)
  | _, _, _, .app s f x => 4 :: (splitCode s ++ skel f ++ skel x)
  | _, _, _, .pair s t u => 5 :: (splitCode s ++ skel t ++ skel u)
  | _, _, _, .letUnit s t u => 6 :: (splitCode s ++ skel t ++ skel u)
  | _, _, _, .letPair s t u => 7 :: (splitCode s ++ skel t ++ skel u)
  | _, _, _, .gate g => 8 :: gateCode g
  | _, _, _, .inj n N _ => [9, n, N]
  | _, _, _, .cast a b .. => 10 :: (tyCode a ++ tyCode b)
  | _, _, _, .seq s t u => 11 :: (splitCode s ++ skel t ++ skel u)
  | _, _, _, .letSeq s s' M N₁ N₂ =>
    12 :: (splitCode s ++ splitCode s' ++ skel M ++ skel N₁ ++ skel N₂)
  | _, _, _, .awaitQ _ t => 13 :: skel t
  | _, _, _, .expose _ t => 14 :: skel t
  | _, _, _, .assocL t => 15 :: skel t
  | _, _, _, .assocR t => 16 :: skel t
  | _, _, _, .interch t => 17 :: skel t
  | _, _, _, .mux s c t e => 18 :: (splitCode s ++ skel c ++ skel t ++ skel e)
  | _, _, _, .embed _ _ t => 19 :: skel t
  | _, _, _, .meas => [20]
  | _, _, _, .bconst b => [21, if b then 1 else 0]
  | _, _, _, .ket b => [22, if b then 1 else 0]
  | _, _, _, .cif _ s c t e => 23 :: (splitCode s ++ skel c ++ skel t ++ skel e)
  | _, _, _, .glob _ t => 24 :: skel t
  | _, _, _, .cwhile (X := X) i _ t => 25 :: i :: (tyCode X ++ skel t)

/-- The skeleton of the body of the first `embed` in preorder. -/
def firstEmbedSkel? : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → Option (List Nat)
  | _, _, _, .embed _ _ t => some (skel t)
  | _, _, _, .exch _ t | _, _, _, .lam t | _, _, _, .glob _ t => firstEmbedSkel? t
  | _, _, _, .app _ t u | _, _, _, .pair _ t u | _, _, _, .letUnit _ t u
  | _, _, _, .letPair _ t u => (firstEmbedSkel? t).orElse fun _ => firstEmbedSkel? u
  | _, _, _, .cif _ _ t u v =>
    ((firstEmbedSkel? t).orElse fun _ => firstEmbedSkel? u).orElse fun _ => firstEmbedSkel? v
  | _, _, _, _ => none

/-- The skeletons of the two arms `(arm₀, arm₁)` of the first `mux` in preorder. -/
def firstMuxArms? : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → Option (List Nat × List Nat)
  | _, _, _, .mux _ _ t e => some (skel t, skel e)
  | _, _, _, .exch _ t | _, _, _, .lam t | _, _, _, .awaitQ _ t | _, _, _, .expose _ t
  | _, _, _, .assocL t | _, _, _, .assocR t | _, _, _, .interch t | _, _, _, .embed _ _ t
  | _, _, _, .glob _ t => firstMuxArms? t
  | _, _, _, .app _ t u | _, _, _, .pair _ t u | _, _, _, .letUnit _ t u
  | _, _, _, .letPair _ t u | _, _, _, .seq _ t u => (firstMuxArms? t).orElse fun _ => firstMuxArms? u
  | _, _, _, .letSeq _ _ t u v | _, _, _, .cif _ _ t u v =>
    ((firstMuxArms? t).orElse fun _ => firstMuxArms? u).orElse fun _ => firstMuxArms? v
  | _, _, _, _ => none

end Qif.Frontend
