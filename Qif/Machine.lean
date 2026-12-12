import Qif.Compile

/-!
# The fixed-strategy small-step compilation machine (`qif-machine.tex` p. 3)

Configurations follow the tex exactly:

* `⟨eval D, K⟩` — evaluate the derivation `D`;
* `⟨ret v, K⟩` — a circuit value `v` returns to the stack `K`;
* `⟨build r v⃗, K⟩` — all children of the rule instance `r` are done;
* `⟨link U w⃗, K⟩` — a cut whose positive ports are connected (`U`) with the pending negative
  leaves `w⃗` (in leaf order) still to be closed.

A stack frame `(r, v⃗, D⃗)` holds the rule instance, its completed children and its pending
derivations.  The rule instance together with its completed children is represented by the
rule's build function applied to the completed children (`Frame.k`); the pending derivations are
an explicit typed list (`Ders`).  The stack is typed (`Stack Γ₀ a₀ Γ a` expects a value of
`Γ ⊢ a` and eventually produces one of `Γ₀ ⊢ a₀`), so every step is type-correct by construction.

The strategy is the left-to-right post-order of the tex, over **all** premises: `mux` evaluates
control, arm 0, arm 1; an application builds the function first; cuts connect all positive ports
by composition (`Compiled.appU`, …) and then close the pending leaves one per step
(`closeFirst`), exactly as `closeAll` does.  Every build step uses the very combinator of
`compileM`, so the final value is `compile D` (`QifProof/Machine.lean`):

* `Machine.step` is a function: the machine is deterministic;
* `Machine.progress`: a configuration is stuck iff it is final (`⟨ret v, []⟩`);
* `Machine.run_eq_compile`: from `⟨eval D, []⟩` the machine reaches `⟨ret (compile D), []⟩` in
  exactly `Machine.cost D` steps (the tex cost: a leaf takes 1 step; a rule with `k > 0`
  children `k + 2` plus its children's costs, plus `|T⁻| + 1` for a cut).
-/

namespace Qif

namespace Machine

open Circuit

/-- A typed list of pending derivations. -/
inductive Ders : List (Ctx × Ty) → Type where
  | nil : Ders []
  | cons {Γ : Ctx} {a : Ty} {ps : List (Ctx × Ty)} (t : Term .q Γ a) (ds : Ders ps) :
      Ders ((Γ, a) :: ps)

/-- A typed list of completed children. -/
inductive Vals : List (Ctx × Ty) → Type where
  | nil : Vals []
  | cons {Γ : Ctx} {a : Ty} {ps : List (Ctx × Ty)} (v : Compiled Γ a) (vs : Vals ps) :
      Vals ((Γ, a) :: ps)

/-- The outcome of a `build`: a value (non-cut rules) or an open cut. -/
inductive Built (Γ : Ctx) (a : Ty) : Type where
  /-- A non-cut rule returns its value. -/
  | value (v : Compiled Γ a)
  /-- A cut: `U` has all positive ports of the cut formula connected; the pending negative
  leaves `ws` lead; `fin` packs the closed circuit into a value. -/
  | cut {xs ys : Ports} (ws : Ports) (U : Circuit (ws ++ xs) (ws ++ ys))
      (fin : Circuit (xs ++ borrow ws) (ys ++ borrow ws) → Compiled Γ a)

/-- A rule instance as seen by the machine: a leaf, or a first premise, the remaining premises
(in premise order) and the build function of the rule. -/
inductive View (Γ : Ctx) (a : Ty) : Type where
  | leaf (v : Compiled Γ a)
  | node {Γc : Ctx} {ac : Ty} {ps : List (Ctx × Ty)} (d : Term .q Γc ac) (ds : Ders ps)
      (build : Compiled Γc ac → Vals ps → Built Γ a)

/-- Decompose a derivation into its rule instance (premises in the printed order of the tex;
`mux`: control, arm 0, arm 1).  Every build function is the corresponding combinator of
`compileM`. -/
def view : {Γ : Ctx} → {a : Ty} → Term .q Γ a → View Γ a
  | _, _, .var a _ => .leaf (Compiled.varV a)
  | _, _, .unit => .leaf Compiled.unitV
  | _, _, .gate g => .leaf (Compiled.gateV g)
  | _, _, .inj n N hn h => .leaf (Compiled.injV n N hn h)
  | _, _, .cast a b h _ _ => .leaf (Compiled.castV a b h)
  | _, _, .exch e t => .node t .nil fun v _ => .value (Compiled.exchV e v)
  | _, _, .lam t => .node t .nil fun v _ => .value (Compiled.lamV v)
  | _, _, .awaitQ _ t => .node t .nil fun v _ => .value (Compiled.awaitV v)
  | _, _, .expose _ t => .node t .nil fun v _ => .value (Compiled.exposeV v)
  | _, _, .assocL t => .node t .nil fun v _ => .value (Compiled.assocLV v)
  | _, _, .assocR t => .node t .nil fun v _ => .value (Compiled.assocRV v)
  | _, _, .interch t => .node t .nil fun v _ => .value (Compiled.interchV v)
  | _, _, .pair s t u => .node t (.cons u .nil) fun v₁ vs =>
    match vs with | .cons v₂ .nil => .value (Compiled.pairV s v₁ v₂)
  | _, _, .seq s t u => .node t (.cons u .nil) fun v₁ vs =>
    match vs with | .cons v₂ .nil => .value (Compiled.seqV s v₁ v₂)
  | _, _, .letUnit s t u => .node t (.cons u .nil) fun v₁ vs =>
    match vs with | .cons v₂ .nil => .value (Compiled.letUnitV s v₁ v₂)
  | _, _, .mux s c t e => .node c (.cons t (.cons e .nil)) fun vc vs =>
    match vs with | .cons v₀ (.cons v₁ .nil) => .value (Compiled.muxV s vc v₀ v₁)
  | _, _, .app (a := A) s f x => .node f (.cons x .nil) fun vf vs =>
    match vs with
    | .cons vx .nil => .cut (A.ports false) (Compiled.appU s vf vx) Compiled.ofClosed
  | _, _, .letPair (a := A) (b := B) s M N => .node M (.cons N .nil) fun vm vs =>
    match vs with
    | .cons vn .nil =>
      .cut (A.ports false ++ B.ports false) (Compiled.letPairU s vm vn) Compiled.ofClosed
  | _, _, .letSeq (a := A) (b := B) (c := C) (d := D) s s' M N₁ N₂ =>
    .node M (.cons N₁ (.cons N₂ .nil)) fun vm vs =>
    match vs with
    | .cons v₁ (.cons v₂ .nil) =>
      .cut (A.ports false ++ B.ports false) (Compiled.letSeqU s s' vm v₁ v₂)
        (Compiled.ofClosed (Z := .seq C D))

/-- Typed stacks: `Stack Γ₀ a₀ Γ a` awaits a value of `Γ ⊢ a`; the bottom (`top`) is the
judgment `Γ₀ ⊢ a₀` of the initial derivation. -/
inductive Stack (Γ₀ : Ctx) (a₀ : Ty) : Ctx → Ty → Type where
  | top : Stack Γ₀ a₀ Γ₀ a₀
  /-- A frame `(r, v⃗, D⃗)`: `k` is the rule's build function applied to the completed children
  `v⃗`; it awaits the current child (of `Γc ⊢ ac`) and then the pending derivations `ds`. -/
  | frame {Γc : Ctx} {ac : Ty} {ps : List (Ctx × Ty)} {Γ : Ctx} {a : Ty} (ds : Ders ps)
      (k : Compiled Γc ac → Vals ps → Built Γ a) (K : Stack Γ₀ a₀ Γ a) : Stack Γ₀ a₀ Γc ac

/-- Machine configurations (tex p. 3). -/
inductive Config (Γ₀ : Ctx) (a₀ : Ty) : Type where
  | eval {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (K : Stack Γ₀ a₀ Γ a)
  | ret {Γ : Ctx} {a : Ty} (v : Compiled Γ a) (K : Stack Γ₀ a₀ Γ a)
  | build {Γ : Ctx} {a : Ty} (b : Built Γ a) (K : Stack Γ₀ a₀ Γ a)
  | link {Γ : Ctx} {a : Ty} {xs ys : Ports} (ws : Ports) (U : Circuit (ws ++ xs) (ws ++ ys))
      (fin : Circuit (xs ++ borrow ws) (ys ++ borrow ws) → Compiled Γ a) (K : Stack Γ₀ a₀ Γ a)

/-- One machine step; `none` exactly on final configurations.  The rules, in tex order:

* `⟨eval r(), K⟩ → ⟨ret leaf(r), K⟩`;
* `⟨eval r(D, D⃗), K⟩ → ⟨eval D, (r, [], D⃗) :: K⟩`;
* `⟨ret v, (r, v⃗, D :: D⃗) :: K⟩ → ⟨eval D, (r, v⃗ v, D⃗) :: K⟩`;
* `⟨ret v, (r, v⃗, []) :: K⟩ → ⟨build (r, v⃗ v), K⟩`;
* a non-cut build returns its value; a cut build goes to `⟨link (U, w⃗), K⟩`;
* `⟨link (U, w :: w⃗), K⟩ → ⟨link (close_w U, w⃗), K⟩` and `⟨link (U, []), K⟩ → ⟨ret U, K⟩`. -/
def step {Γ₀ : Ctx} {a₀ : Ty} : Config Γ₀ a₀ → Option (Config Γ₀ a₀)
  | .eval t K =>
    match view t with
    | .leaf v => some (.ret v K)
    | .node d ds k => some (.eval d (.frame ds k K))
  | .ret _ .top => none
  | .ret v (.frame .nil k K) => some (.build (k v .nil) K)
  | .ret v (.frame (.cons d ds) k K) => some (.eval d (.frame ds (fun v' vs => k v (.cons v' vs)) K))
  | .build (.value v) K => some (.ret v K)
  | .build (.cut ws U fin) K => some (.link ws U fin K)
  | .link (xs := xs) (ys := ys) [] U fin K =>
    some (.ret (fin (recast (List.append_nil xs) ⨾ U ⨾ recast (List.append_nil ys).symm)) K)
  | .link (xs := xs) (ys := ys) (w :: ws) U fin K =>
    some (.link ws
      (recast (List.append_assoc ws xs [w, w]).symm ⨾ closeFirst U ⨾
        recast (List.append_assoc ws ys [w, w]))
      (fun c => fin (recast (List.append_assoc xs [w, w] (borrow ws)).symm ⨾ c ⨾
        recast (List.append_assoc ys [w, w] (borrow ws))))
      K)

/-- `n` steps (`none` if the machine stops earlier). -/
def steps {Γ₀ : Ctx} {a₀ : Ty} : Nat → Config Γ₀ a₀ → Option (Config Γ₀ a₀)
  | 0, c => some c
  | n + 1, c => (step c).bind (steps n)

/-- Run until the machine stops, with fuel (the machine always stops within `cost D` steps). -/
def run {Γ₀ : Ctx} {a₀ : Ty} : Nat → Config Γ₀ a₀ → Config Γ₀ a₀
  | 0, c => c
  | n + 1, c => match step c with
    | some c' => run n c'
    | none => c

/-- The initial configuration `⟨eval D, []⟩`. -/
def init {Γ : Ctx} {a : Ty} (t : Term .q Γ a) : Config Γ a := .eval t .top

/-- Final configurations `⟨ret v, []⟩`. -/
def Config.IsFinal {Γ₀ : Ctx} {a₀ : Ty} : Config Γ₀ a₀ → Prop
  | .ret _ .top => True
  | _ => False

/-- The tex cost of a derivation: a leaf returns in 1 step; a rule with `k > 0` children costs
`k + 2` plus its children's costs; a cut adds `|T⁻| + 1` (one link step per pending leaf of the
cut formula `T`, and the final `link [] → ret`). -/
def costM : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → m = .q → Nat
  | _, _, _, .var .., rfl | _, _, _, .unit, rfl | _, _, _, .gate _, rfl | _, _, _, .inj .., rfl
  | _, _, _, .cast .., rfl => 1
  | _, _, _, .exch _ t, rfl | _, _, _, .lam t, rfl | _, _, _, .awaitQ _ t, rfl
  | _, _, _, .expose _ t, rfl | _, _, _, .assocL t, rfl | _, _, _, .assocR t, rfl
  | _, _, _, .interch t, rfl => costM t rfl + 3
  | _, _, _, .pair _ t u, rfl | _, _, _, .seq _ t u, rfl | _, _, _, .letUnit _ t u, rfl =>
    costM t rfl + costM u rfl + 4
  | _, _, _, .mux _ c t e, rfl => costM c rfl + costM t rfl + costM e rfl + 5
  | _, _, _, .app (a := A) _ f x, rfl => costM f rfl + costM x rfl + 4 + ((A.ports false).length + 1)
  | _, _, _, .letPair (a := A) (b := B) _ M N, rfl =>
    costM M rfl + costM N rfl + 4 + ((A.ports false ++ B.ports false).length + 1)
  | _, _, _, .letSeq (a := A) (b := B) _ _ M N₁ N₂, rfl =>
    costM M rfl + costM N₁ rfl + costM N₂ rfl + 5 + ((A.ports false ++ B.ports false).length + 1)

/-- The tex cost of a Q-derivation. -/
def cost {Γ : Ctx} {a : Ty} (t : Term .q Γ a) : Nat := costM t rfl

end Machine

end Qif
