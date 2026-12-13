import Qif.Compiler

/-!
# First-order (`Type 0`) side-output CEK machine

Defunctionalizes the control stack of `Qif.Machine.Stack` into a purely first-order
abstract machine (`CEKFrame`, `CEKStack`, `CEKState : Type 0`) with no host-language
closure types.  Every command rule (`eval`, `ap`, `bind`, `invoke`, `split`, `read`) and
every return continuation is represented by an explicit syntactic frame and a matching
constructor of the small-step relation `CEKStep`.
-/

namespace Qif

/-- Reply kind tag for first-order CEK stacks (in `Type 0`). -/
inductive AnsKind : Type where
  | plan (A : Ty) (n e : Nat)
  | split (A B : Ty) (n e : Nat)
  | circ (k : Nat)

/-- The reply kind expected by a command. -/
def Cmd.kind : Cmd → AnsKind
  | .eval (A := A) (n := n) (e := e) .. => .plan A n e
  | .ap (B := B) (n := n) (e := e) (d := d) (r := r) .. => .plan B (d + n) (r + e)
  | .bind (B := B) (n := n) (e := e) (d := d) (f := f) .. => .plan B (n + d) (e + f)
  | .invoke (B := B) (n := n) (e := e) (d := d) (f := f) .. => .plan B (n + d) (e + f)
  | .split (A := A) (B := B) (n := n) (e := e) .. => .split A B n e
  | .read (A := A) (n := n) .. => .circ (n + A.neg)

/-- Concrete reply data indexed by `AnsKind` (in `Type 0`). -/
@[reducible] def AnsVal : AnsKind → Type
  | .plan A n e => Plan A n e
  | .split A B n e => Plan A n (mid A n) × Plan B (mid A n) e
  | .circ k => Circ k

/-- Coerce a `Cmd.Reply` into `AnsVal c.kind`. -/
def Cmd.toAns : (c : Cmd) → c.Reply → AnsVal c.kind
  | .eval .., r => r
  | .ap .., r => r
  | .bind .., r => r
  | .invoke .., r => r
  | .split .., r => r
  | .read .., r => r

/-- First-order (`Type 0`) continuation frames for the CEK machine.  Every frame stores
only syntactic terms, environments, plans, clients, circuits, and width proofs. -/
inductive CEKFrame : AnsKind → AnsKind → Type where
  -- Root readback frame
  | rootRead {A : Ty} {n e k : Nat} (hk : n + A.neg = k) :
      CEKFrame (.plan A n e) (.circ k)
  -- `eval` frames
  | exchWrap {Γ : Ctx} {A : Ty} {n e : Nat} (x : ExchR Γ n e) :
      CEKFrame (.plan A n e) (.plan A n e)
  | wrapPlan {Γ₁ Γ₂ : Ctx} {B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e) :
      CEKFrame (.plan B (x.n₁ + x.n₂) (x.e₁ + x.e₂)) (.plan B n e)
  | appEvalArg {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (a : Term .q Γ₂ A) (ha : a.injFree = true) :
      CEKFrame (.plan (.arr A B) x.n₁ x.e₁) (.plan B n e)
  | appBind {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (Tf : Plan (.arr A B) x.n₁ x.e₁) :
      CEKFrame (.plan A x.n₂ x.e₂) (.plan B n e)
  | pairEvalR {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (u : Term .q Γ₂ B) (hu : u.injFree = true) :
      CEKFrame (.plan A x.n₁ x.e₁) (.plan (.tensor A B) n e)
  | pairBind {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (Tt : Plan A x.n₁ x.e₁) :
      CEKFrame (.plan B x.n₂ x.e₂) (.plan (.tensor A B) n e)
  | letUnitBind {Γ₁ Γ₂ : Ctx} {C : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (u : Term .q Γ₂ C) (hu : u.injFree = true) :
      CEKFrame (.plan .one x.n₁ x.e₁) (.plan C n e)
  | letPairBind {Γ₁ Γ₂ : Ctx} {A B C : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (N : Term .q (A :: B :: Γ₂) C) (hN : N.injFree = true) :
      CEKFrame (.plan (.tensor A B) x.n₁ x.e₁) (.plan C n e)
  | seqEvalR {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (u : Term .q Γ₂ B) (hu : u.injFree = true) :
      CEKFrame (.plan A x.n₁ x.e₁) (.plan (.seq A B) n e)
  | seqRet {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (T : Plan A x.n₁ x.e₁) :
      CEKFrame (.plan B x.n₂ x.e₂) (.plan (.seq A B) n e)
  | letSeqBind {Γ₁ Γ₂ Δ Θ : Ctx} {A B C D : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (y : SplitR Δ Θ x.n₂ x.e₂) (N₁ : Term .q (A :: Δ) C) (h₁ : N₁.injFree = true)
      (N₂ : Term .q (B :: Θ) D) (h₂ : N₂.injFree = true) :
      CEKFrame (.plan (.seq A B) x.n₁ x.e₁) (.plan (.seq C D) n e)
  | letSeqWrap {Γ₁ Γ₂ Δ Θ : Ctx} {C D : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (y : SplitR Δ Θ x.n₂ x.e₂) :
      CEKFrame (.plan (.seq C D) (x.n₁ + (y.n₁ + y.n₂)) (x.e₁ + (y.e₁ + y.e₂)))
        (.plan (.seq C D) n e)
  | awaitBind {A B : Ty} {n e : Nat} (hA : A.fo = true) :
      CEKFrame (.plan (.seq A B) n e) (.plan (.tensor A B) n e)
  | exposeBind {X A F : Ty} {n e : Nat} (hF : F.fo = true) :
      CEKFrame (.plan (.arr X (.seq A F)) n e) (.plan (.seq (.arr X A) F) n e)
  | assocLBind {A B C : Ty} {n e : Nat} :
      CEKFrame (.plan (.seq (.seq A B) C) n e) (.plan (.seq A (.seq B C)) n e)
  | assocRBind {A B C : Ty} {n e : Nat} :
      CEKFrame (.plan (.seq A (.seq B C)) n e) (.plan (.seq (.seq A B) C) n e)
  | interchBind {A B C D : Ty} {n e : Nat} :
      CEKFrame (.plan (.tensor (.seq A C) (.seq B D)) n e)
        (.plan (.seq (.tensor A B) (.tensor C D)) n e)
  | muxEvalT0 {Γ₀ Δ : Ctx} {A : Ty} {n e : Nat} (x : SplitR Γ₀ Δ n e)
      (t₀ : Term .q Δ A) (h₀ : t₀.injFree = true) (t₁ : Term .q Δ A) (h₁ : t₁.injFree = true) :
      CEKFrame (.plan Q x.n₁ x.e₁) (.plan (.seq A Q) n e)
  | muxEvalT1 {Γ₀ Δ : Ctx} {A : Ty} {n e : Nat} (x : SplitR Γ₀ Δ n e)
      (Tc : Plan Q x.n₁ x.e₁) (t₁ : Term .q Δ A) (h₁ : t₁.injFree = true) :
      CEKFrame (.plan A x.n₂ x.e₂) (.plan (.seq A Q) n e)
  | muxBind {Γ₀ Δ : Ctx} {A : Ty} {n e : Nat} (x : SplitR Γ₀ Δ n e)
      (Tc : Plan Q x.n₁ x.e₁) (T₀ : Plan A x.n₂ x.e₂) :
      CEKFrame (.plan A x.n₂ x.e₂) (.plan (.seq A Q) n e)
  -- `ap` frames
  | apGate (g : Gate) {d r : Nat} (v : Val g.ty d r) :
      CEKFrame (.circ (d + g.ty.neg)) (.plan g.ty (d + 0) (r + 0))
  | apCast (a b : Ty) (hn : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true)
      {d r : Nat} (v : Val a d r) :
      CEKFrame (.circ (d + a.neg)) (.plan b (d + 0) (r + 0))
  | apExposedSplit {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
      (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r) :
      CEKFrame (.plan (.seq A F) (d + n) (r + e')) (.plan A (d + n) (r + e))
  | apExposedSplitDone {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
      (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r) :
      CEKFrame (.split A F (d + n) (r + e')) (.plan A (d + n) (r + e))
  | apExposedRead {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
      (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r)
      (L : Plan A (d + n) (mid A (d + n))) :
      CEKFrame (.circ (mid A (d + n) + F.neg)) (.plan A (d + n) (r + e))
  | apFormal (A B : Ty) {d r : Nat} (v : Val A d r) :
      CEKFrame (.circ (d + A.neg)) (.plan B (d + (A.neg + B.pos)) (r + (A.pos + B.neg)))
  -- `bind` frames
  | bindPre {B : Ty} {n e d f : Nat} (P : Circ n) :
      CEKFrame (.plan B (n + d) (e + f)) (.plan B (n + d) (e + f))
  | bindPost {B : Ty} {n e d f : Nat} (P : Circ e) :
      CEKFrame (.plan B (n + d) (e + f)) (.plan B (n + d) (e + f))
  | bindKeep {B : Ty} {n' e' n e d f : Nat} (k : Nat) (hn : n' + k = n) (he : e' + k = e) :
      CEKFrame (.plan B (n' + d) (e' + f)) (.plan B (n + d) (e + f))
  | bindCaseL {A B : Ty} {n' e' n e d f : Nat} (T₁ : Plan A n' e') (K : Client A B d f)
      (hn : n' + 1 = n) (he : e' + 1 = e) :
      CEKFrame (.plan B (n' + d) (e' + f)) (.plan B (n + d) (e + f))
  | bindCaseR {B : Ty} {n' e' n e d f : Nat} (T₀' : Plan B (n' + d) (e' + f))
      (hn : n' + 1 = n) (he : e' + 1 = e) :
      CEKFrame (.plan B (n' + d) (e' + f)) (.plan B (n + d) (e + f))
  -- `invoke` frames
  | swapIOFrame {B : Ty} {n d e f : Nat} :
      CEKFrame (.plan B (d + n) (f + e)) (.plan B (n + d) (e + f))
  | castPlanFrame {C : Ty} {n' e' n e : Nat} (hn : n' = n) (he : e' = e) :
      CEKFrame (.plan C n' e') (.plan C n e)
  | letSeqInvokeR {B C D : Ty} {n m e d₁ f₁ d₂ f₂ : Nat} (R : Plan B m e)
      (H : Client B D d₂ f₂) :
      CEKFrame (.plan C (n + d₁) (m + f₁)) (.plan (.seq C D) (n + (d₁ + d₂)) (e + (f₁ + f₂)))
  | letSeqInvokeRet {C D : Ty} {n m e d₁ f₁ d₂ f₂ : Nat} (TL : Plan C (n + d₁) (m + f₁)) :
      CEKFrame (.plan D (m + d₂) (e + f₂)) (.plan (.seq C D) (n + (d₁ + d₂)) (e + (f₁ + f₂)))
  | awaitBindPair {A B : Ty} {n m e : Nat} (hA : A.fo = true)
      (L : Plan A n m) (R : Plan B m e) :
      CEKFrame (.circ (n + A.neg)) (.plan (.tensor A B) (n + 0) (e + 0))
  | awaitPlanFrame {A B : Ty} {n m e : Nat} (hA : A.fo = true)
      (L : Plan A n m) (D : Circ (n + A.neg)) :
      CEKFrame (.plan (.tensor A B) (m + A.pos) (e + A.neg)) (.plan (.tensor A B) (n + 0) (e + 0))
  | assocLSplit {A B C : Ty} {n m e : Nat} (T : Plan C m e) :
      CEKFrame (.split A B n m) (.plan (.seq A (.seq B C)) n e)
  | assocRSplit {A B C : Ty} {n m e : Nat} (L : Plan A n m) :
      CEKFrame (.split B C m e) (.plan (.seq (.seq A B) C) n e)
  | interchBindR {A B C D : Ty} {n₁ m e₁ n₂ m₂ e₂ n e : Nat}
      (R : Plan C m e₁) (M : Plan B n₂ m₂) (N : Plan D m₂ e₂)
      (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e) :
      CEKFrame (.plan (.tensor A B) (n₁ + n₂) (m + m₂))
        (.plan (.seq (.tensor A B) (.tensor C D)) n e)
  | interchRet {A B C D : Ty} {n₁ m e₁ n₂ m₂ e₂ n e : Nat}
      (LM : Plan (.tensor A B) (n₁ + n₂) (m + m₂)) (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e) :
      CEKFrame (.plan (.tensor C D) (m + m₂) (e₁ + e₂))
        (.plan (.seq (.tensor A B) (.tensor C D)) n e)
  -- `split` frames
  | splitPre {A B : Ty} {n e : Nat} (P : Circ n) :
      CEKFrame (.split A B n e) (.split A B n e)
  | splitPost {A B : Ty} {n e : Nat} (P : Circ e) :
      CEKFrame (.split A B n e) (.split A B n e)
  | splitKeep {A B : Ty} {n' e' n e : Nat} (k : Nat) (hn : n' + k = n) (he : e' + k = e) :
      CEKFrame (.split A B n' e') (.split A B n e)
  | splitCaseL {A B : Ty} {n' e' n e : Nat} (T₁ : Plan (.seq A B) n' e')
      (hn : n' + 1 = n) (he : e' + 1 = e) :
      CEKFrame (.split A B n' e') (.split A B n e)
  | splitCaseR {A B : Ty} {n' e' n e : Nat}
      (L₀ : Plan A n' (mid A n')) (R₀ : Plan B (mid A n') e')
      (hn : n' + 1 = n) (he : e' + 1 = e) :
      CEKFrame (.split A B n' e') (.split A B n e)
  -- `read` frames
  | readPairR {A B : Ty} {n₁ e₁ n₂ e₂ n : Nat}
      (v₁ : Val A n₁ e₁) (v₂ : Val B n₂ e₂) (hn : n₁ + n₂ = n) :
      CEKFrame (.circ (n₁ + A.neg)) (.circ (n + (A.neg + B.neg)))
  | readPairWrap {A B : Ty} {n₁ e₁ n₂ e₂ n : Nat}
      (v₁ : Val A n₁ e₁) (v₂ : Val B n₂ e₂) (hn : n₁ + n₂ = n) (D₁ : Circ (n₁ + A.neg)) :
      CEKFrame (.circ (n₂ + B.neg)) (.circ (n + (A.neg + B.neg)))
  | readSeqR {A B : Ty} {n m e : Nat} (L : Plan A n m) (R : Plan B m e) :
      CEKFrame (.circ (n + A.neg)) (.circ (n + (A.neg + B.neg)))
  | readSeqWrap {A B : Ty} {n m : Nat} (L : Plan A n m) (DL : Circ (n + A.neg)) :
      CEKFrame (.circ (m + B.neg)) (.circ (n + (A.neg + B.neg)))
  | readArrowRead {A B : Ty} {n e : Nat} (f : Val (.arr A B) n e) :
      CEKFrame (.plan B (A.pos + n) (A.neg + e)) (.circ (n + (A.pos + B.neg)))
  | readArrowWrap {A B : Ty} {n e : Nat} (f : Val (.arr A B) n e) :
      CEKFrame (.circ ((A.pos + n) + B.neg)) (.circ (n + (A.pos + B.neg)))
  | readPre {A : Ty} {n : Nat} (P : Circ n) :
      CEKFrame (.circ (n + A.neg)) (.circ (n + A.neg))
  | readPost {A : Ty} {n e' : Nat} (P : Circ e') (hT : n + A.neg = A.pos + e') :
      CEKFrame (.circ (n + A.neg)) (.circ (n + A.neg))
  | readKeep {A : Ty} {n' n : Nat} (k : Nat) (hn : n' + k = n) :
      CEKFrame (.circ (n' + A.neg)) (.circ (n + A.neg))
  | readCaseR {A : Ty} {n' e' n : Nat} (T₁ : Plan A n' e') (hn : n' + 1 = n) :
      CEKFrame (.circ (n' + A.neg)) (.circ (n + A.neg))
  | readCaseWrap {A : Ty} {n' n : Nat} (D₀ : Circ (n' + A.neg)) (hn : n' + 1 = n) :
      CEKFrame (.circ (n' + A.neg)) (.circ (n + A.neg))

/-- First-order continuation stack (`Type 0`). -/
inductive CEKStack : AnsKind → Nat → Type where
  | nil {w : Nat} : CEKStack (.circ w) w
  | cons {α β : AnsKind} {w : Nat} (f : CEKFrame α β) (K : CEKStack β w) : CEKStack α w

/-- First-order CEK machine state (`Type 0`). -/
inductive CEKState (w : Nat) : Type where
  | cmd (c : Cmd) (K : CEKStack c.kind w) : CEKState w
  | ret {α : AnsKind} (v : AnsVal α) (K : CEKStack α w) : CEKState w

namespace CEKState

/-- Final states are circuit answers at the empty stack. -/
def isFinal {w : Nat} : CEKState w → Prop
  | .ret _ .nil => True
  | _ => False

instance {w : Nat} (s : CEKState w) : Decidable s.isFinal :=
  match s with
  | .ret _ .nil => isTrue trivial
  | .ret _ (.cons _ _) => isFalse (by simp [isFinal])
  | .cmd _ _ => isFalse (by simp [isFinal])

/-- Extract the final circuit when halted. -/
def result {w : Nat} : CEKState w → Option (Circ w)
  | .ret D .nil => some D
  | _ => none

end CEKState

/-- Initial CEK configuration for `t : Term .q Γ A`. -/
def cekInit {Γ : Ctx} {A : Ty} (t : Term .q Γ A) : CEKState (normWidth t) :=
  .cmd (.eval t.prep t.injFree_prep (Env.quote (Γ ++ t.zctx)))
    (.cons (.rootRead rfl) .nil)

/-- Cast a `CEKStack (.circ k) w` along `n + A.neg = k` to `CEKStack (Cmd.read T).kind w`. -/
abbrev castReadStack {A : Ty} {n e k w : Nat} (T : Plan A n e) (hk : n + A.neg = k)
    (K : CEKStack (.circ k) w) : CEKStack (Cmd.read T).kind w :=
  show CEKStack (.circ (n + A.neg)) w from hk ▸ K

/-- Small-step CEK transition relation.  Each constructor corresponds to one command
dispatch or continuation frame rule. -/
inductive CEKStep {w : Nat} : CEKState w → CEKState w → Prop where
  -- `eval` rules
  | evalVar {a : Ty} {ha : Mode.q.admits a = true} {h : (Term.var (m := .q) a ha).injFree = true}
      {n e n₁ e₁ : Nat} (v : Val a n₁ e₁) (hn : n₁ + 0 = n) (he : e₁ + 0 = e)
      (K : CEKStack (.plan a n e) w) :
      CEKStep (.cmd (.eval (.var a ha) h (.cons v .nil hn he)) K)
              (.ret ((Plan.ret v).cast (by omega) (by omega)) K)
  | evalUnit {h : (Term.unit (m := .q)).injFree = true} (K : CEKStack (.plan .one 0 0) w) :
      CEKStep (.cmd (.eval .unit h .nil) K) (.ret (Plan.ret .unit) K)
  | evalExch {Γ Δ : Ctx} {A : Ty} {n e : Nat} (E : Exchange Γ Δ) (t : Term .q Γ A)
      (h : (Term.exch E t).injFree = true) (ρ : Env Δ n e) (K : CEKStack (.plan A n e) w) :
      CEKStep (.cmd (.eval (.exch E t) h ρ) K)
              (.cmd (.eval t h (Env.exch E ρ).ρ) (.cons (.exchWrap (Env.exch E ρ)) K))
  | evalLam {Γ : Ctx} {A B : Ty} {n e : Nat} (t : Term .q (A :: Γ) B)
      (h : (Term.lam t).injFree = true) (ρ : Env Γ n e) (K : CEKStack (.plan (.arr A B) n e) w) :
      CEKStep (.cmd (.eval (.lam t) h ρ) K) (.ret (Plan.ret (.lam t h ρ)) K)
  | evalApp {Γ Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (s : Split Γ Γ₁ Γ₂)
      (f : Term .q Γ₁ (.arr A B)) (a : Term .q Γ₂ A)
      (h : (Term.app s f a).injFree = true) (ρ : Env Γ n e) (K : CEKStack (.plan B n e) w) :
      CEKStep (.cmd (.eval (.app s f a) h ρ) K)
              (.cmd (.eval f (Bool.and_left h) (Env.split s ρ).ρ₁)
                (.cons (.appEvalArg (Env.split s ρ) a (Bool.and_right h)) K))
  | evalPair {Γ Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (s : Split Γ Γ₁ Γ₂)
      (t : Term .q Γ₁ A) (u : Term .q Γ₂ B)
      (h : (Term.pair s t u).injFree = true) (ρ : Env Γ n e)
      (K : CEKStack (.plan (.tensor A B) n e) w) :
      CEKStep (.cmd (.eval (.pair s t u) h ρ) K)
              (.cmd (.eval t (Bool.and_left h) (Env.split s ρ).ρ₁)
                (.cons (.pairEvalR (Env.split s ρ) u (Bool.and_right h)) K))
  | evalLetUnit {Γ Γ₁ Γ₂ : Ctx} {C : Ty} {n e : Nat} (s : Split Γ Γ₁ Γ₂)
      (t : Term .q Γ₁ .one) (u : Term .q Γ₂ C)
      (h : (Term.letUnit s t u).injFree = true) (ρ : Env Γ n e) (K : CEKStack (.plan C n e) w) :
      CEKStep (.cmd (.eval (.letUnit s t u) h ρ) K)
              (.cmd (.eval t (Bool.and_left h) (Env.split s ρ).ρ₁)
                (.cons (.letUnitBind (Env.split s ρ) u (Bool.and_right h)) K))
  | evalLetPair {Γ Γ₁ Γ₂ : Ctx} {A B C : Ty} {n e : Nat} (s : Split Γ Γ₁ Γ₂)
      (M : Term .q Γ₁ (.tensor A B)) (N : Term .q (A :: B :: Γ₂) C)
      (h : (Term.letPair s M N).injFree = true) (ρ : Env Γ n e) (K : CEKStack (.plan C n e) w) :
      CEKStep (.cmd (.eval (.letPair s M N) h ρ) K)
              (.cmd (.eval M (Bool.and_left h) (Env.split s ρ).ρ₁)
                (.cons (.letPairBind (Env.split s ρ) N (Bool.and_right h)) K))
  | evalGate (g : Gate) (h : (Term.gate g).injFree = true)
      (K : CEKStack (.plan (.arr g.ty g.ty) 0 0) w) :
      CEKStep (.cmd (.eval (.gate g) h .nil) K) (.ret (Plan.ret (.prim g)) K)
  | evalCast (a b : Ty) (hn : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true)
      (h : (Term.cast a b hn ha hb).injFree = true) (K : CEKStack (.plan (.arr a b) 0 0) w) :
      CEKStep (.cmd (.eval (.cast a b hn ha hb) h .nil) K) (.ret (Plan.ret (.castv a b hn ha hb)) K)
  | evalSeq {Γ Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (s : Split Γ Γ₁ Γ₂)
      (t : Term .q Γ₁ A) (u : Term .q Γ₂ B)
      (h : (Term.seq s t u).injFree = true) (ρ : Env Γ n e)
      (K : CEKStack (.plan (.seq A B) n e) w) :
      CEKStep (.cmd (.eval (.seq s t u) h ρ) K)
              (.cmd (.eval t (Bool.and_left h) (Env.split s ρ).ρ₁)
                (.cons (.seqEvalR (Env.split s ρ) u (Bool.and_right h)) K))
  | evalLetSeq {Γ Γ₁ Γ₂ Δ Θ : Ctx} {A B C D : Ty} {n e : Nat} (s : Split Γ Γ₁ Γ₂)
      (s' : Split Γ₂ Δ Θ) (M : Term .q Γ₁ (.seq A B)) (N₁ : Term .q (A :: Δ) C)
      (N₂ : Term .q (B :: Θ) D) (h : (Term.letSeq s s' M N₁ N₂).injFree = true)
      (ρ : Env Γ n e) (K : CEKStack (.plan (.seq C D) n e) w) :
      CEKStep (.cmd (.eval (.letSeq s s' M N₁ N₂) h ρ) K)
              (.cmd (.eval M (Bool.and_left (Bool.and_left h)) (Env.split s ρ).ρ₁)
                (.cons (.letSeqBind (Env.split s ρ) (Env.split s' (Env.split s ρ).ρ₂)
                  N₁ (Bool.and_right (Bool.and_left h)) N₂ (Bool.and_right h)) K))
  | evalAwaitQ {Γ : Ctx} {A B : Ty} {n e : Nat} (hA : A.fo = true) (t : Term .q Γ (.seq A B))
      (h : (Term.awaitQ hA t).injFree = true) (ρ : Env Γ n e)
      (K : CEKStack (.plan (.tensor A B) n e) w) :
      CEKStep (.cmd (.eval (.awaitQ hA t) h ρ) K) (.cmd (.eval t h ρ) (.cons (.awaitBind hA) K))
  | evalExpose {Γ : Ctx} {X A F : Ty} {n e : Nat} (hF : F.fo = true)
      (t : Term .q Γ (.arr X (.seq A F))) (h : (Term.expose hF t).injFree = true) (ρ : Env Γ n e)
      (K : CEKStack (.plan (.seq (.arr X A) F) n e) w) :
      CEKStep (.cmd (.eval (.expose hF t) h ρ) K) (.cmd (.eval t h ρ) (.cons (.exposeBind hF) K))
  | evalAssocL {Γ : Ctx} {A B C : Ty} {n e : Nat} (t : Term .q Γ (.seq (.seq A B) C))
      (h : (Term.assocL t).injFree = true) (ρ : Env Γ n e)
      (K : CEKStack (.plan (.seq A (.seq B C)) n e) w) :
      CEKStep (.cmd (.eval (.assocL t) h ρ) K) (.cmd (.eval t h ρ) (.cons .assocLBind K))
  | evalAssocR {Γ : Ctx} {A B C : Ty} {n e : Nat} (t : Term .q Γ (.seq A (.seq B C)))
      (h : (Term.assocR t).injFree = true) (ρ : Env Γ n e)
      (K : CEKStack (.plan (.seq (.seq A B) C) n e) w) :
      CEKStep (.cmd (.eval (.assocR t) h ρ) K) (.cmd (.eval t h ρ) (.cons .assocRBind K))
  | evalInterch {Γ : Ctx} {A B C D : Ty} {n e : Nat}
      (t : Term .q Γ (.tensor (.seq A C) (.seq B D))) (h : (Term.interch t).injFree = true)
      (ρ : Env Γ n e) (K : CEKStack (.plan (.seq (.tensor A B) (.tensor C D)) n e) w) :
      CEKStep (.cmd (.eval (.interch t) h ρ) K) (.cmd (.eval t h ρ) (.cons .interchBind K))
  | evalMux {Γ Γ₀ Δ : Ctx} {A : Ty} {n e : Nat} (s : Split Γ Γ₀ Δ) (c : Term .q Γ₀ Q)
      (t₀ t₁ : Term .q Δ A) (h : (Term.mux s c t₀ t₁).injFree = true) (ρ : Env Γ n e)
      (K : CEKStack (.plan (.seq A Q) n e) w) :
      CEKStep (.cmd (.eval (.mux s c t₀ t₁) h ρ) K)
              (.cmd (.eval c (Bool.and_left (Bool.and_left h)) (Env.split s ρ).ρ₁)
                (.cons (.muxEvalT0 (Env.split s ρ) t₀ (Bool.and_right (Bool.and_left h))
                  t₁ (Bool.and_right h)) K))
  -- `ap` rules
  | apLam {Γ : Ctx} {A B : Ty} {n e d r : Nat} (t : Term .q (A :: Γ) B) (h : t.injFree = true)
      (ρ : Env Γ n e) (v : Val A d r) (K : CEKStack (.plan B (d + n) (r + e)) w) :
      CEKStep (.cmd (.ap (.lam t h ρ) v) K) (.cmd (.eval t h (.cons v ρ rfl rfl)) K)
  | apPrim (g : Gate) {d r : Nat} (v : Val g.ty d r)
      (K : CEKStack (.plan g.ty (d + 0) (r + 0)) w) :
      CEKStep (.cmd (.ap (.prim g) v) K) (.cmd (.read (.ret v)) (.cons (.apGate g v) K))
  | apCastv (a b : Ty) (hn : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true)
      {d r : Nat} (v : Val a d r) (K : CEKStack (.plan b (d + 0) (r + 0)) w) :
      CEKStep (.cmd (.ap (.castv a b hn ha hb) v) K)
              (.cmd (.read (.ret v)) (.cons (.apCast a b hn ha hb v) K))
  | apExposed {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
      (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r)
      (K : CEKStack (.plan A (d + n) (r + e)) w) :
      CEKStep (.cmd (.ap (.exposed hF f he) v) K)
              (.cmd (.ap f v) (.cons (.apExposedSplit hF f he v) K))
  | apFormal (A B : Ty) {d r : Nat} (v : Val A d r)
      (K : CEKStack (.plan B (d + (A.neg + B.pos)) (r + (A.pos + B.neg))) w) :
      CEKStep (.cmd (.ap (.formal A B) v) K) (.cmd (.read (.ret v)) (.cons (.apFormal A B v) K))
  -- `bind` rules
  | bindRet {A B : Ty} {n e d f : Nat} (v : Val A n e) (κ : Client A B d f)
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.cmd (.bind (.ret v) κ) K) (.cmd (.invoke κ v) K)
  | bindPre {A B : Ty} {n e d f : Nat} (P : Circ n) (T : Plan A n e) (κ : Client A B d f)
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.cmd (.bind (.pre P T) κ) K) (.cmd (.bind T κ) (.cons (.bindPre P) K))
  | bindPost {A B : Ty} {n e d f : Nat} (T : Plan A n e) (P : Circ e) (κ : Client A B d f)
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.cmd (.bind (.post T P) κ) K) (.cmd (.bind T κ) (.cons (.bindPost P) K))
  | bindKeep {A B : Ty} {n' e' n e d f : Nat} (k : Nat) (T : Plan A n' e')
      (hn : n' + k = n) (he : e' + k = e) (κ : Client A B d f)
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.cmd (.bind (.keep k T hn he) κ) K)
              (.cmd (.bind T κ) (.cons (.bindKeep k hn he) K))
  | bindCase {A B : Ty} {n' e' n e d f : Nat} (T₀ T₁ : Plan A n' e')
      (hn : n' + 1 = n) (he : e' + 1 = e) (κ : Client A B d f)
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.cmd (.bind (.case T₀ T₁ hn he) κ) K)
              (.cmd (.bind T₀ κ) (.cons (.bindCaseL T₁ κ hn he) K))
  -- `invoke` rules
  | invokeAppArg {A B : Ty} {n e d f : Nat} (g : Val (.arr A B) d f) (v : Val A n e)
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.cmd (.invoke (.appArg g) v) K) (.cmd (.ap g v) K)
  | invokeAppFun {A B : Ty} {n e d f : Nat} (Tx : Plan A d f) (v : Val (.arr A B) n e)
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.cmd (.invoke (.appFun Tx) v) K) (.cmd (.bind Tx (.appArg v)) (.cons .swapIOFrame K))
  | invokePairL {A B : Ty} {n e d f : Nat} (U : Plan B d f) (v : Val A n e)
      (K : CEKStack (.plan (.tensor A B) (n + d) (e + f)) w) :
      CEKStep (.cmd (.invoke (.pairL U) v) K) (.cmd (.bind U (.pairR v)) (.cons .swapIOFrame K))
  | invokePairR {A B : Ty} {n e d f : Nat} (v₁ : Val A d f) (v : Val B n e)
      (K : CEKStack (.plan (.tensor A B) (n + d) (e + f)) w) :
      CEKStep (.cmd (.invoke (.pairR v₁) v) K) (.ret (Plan.ret (.pair v₁ v rfl rfl)).swapIO K)
  | invokeLetUnit {Γ : Ctx} {C : Ty} {d f : Nat} (N : Term .q Γ C) (hN : N.injFree = true)
      (ρ : Env Γ d f) (K : CEKStack (.plan C (0 + d) (0 + f)) w) :
      CEKStep (.cmd (.invoke (.letUnit N hN ρ) .unit) K)
              (.cmd (.eval N hN ρ) (.cons (.castPlanFrame (Nat.zero_add _).symm (Nat.zero_add _).symm) K))
  | invokeLetPair {Γ : Ctx} {A B C : Ty} {n₁ e₁ n₂ e₂ n e d f : Nat}
      (N : Term .q (A :: B :: Γ) C) (hN : N.injFree = true) (ρ : Env Γ d f)
      (v₁ : Val A n₁ e₁) (v₂ : Val B n₂ e₂) (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e)
      (K : CEKStack (.plan C (n + d) (e + f)) w) :
      CEKStep (.cmd (.invoke (.letPair N hN ρ) (.pair v₁ v₂ hn he)) K)
              (.cmd (.eval N hN (.cons v₁ (.cons v₂ ρ rfl rfl) (by omega) (by omega))) K)
  | invokeLetSeq {A B C D : Ty} {n m e d₁ f₁ d₂ f₂ : Nat}
      (κ : Client A C d₁ f₁) (η : Client B D d₂ f₂) (L : Plan A n m) (R : Plan B m e)
      (K : CEKStack (.plan (.seq C D) (n + (d₁ + d₂)) (e + (f₁ + f₂))) w) :
      CEKStep (.cmd (.invoke (.letSeq κ η) (.seqv L R)) K)
              (.cmd (.bind L κ) (.cons (.letSeqInvokeR R η) K))
  | invokeAwait {A B : Ty} {n m e : Nat} (hA : A.fo = true) (L : Plan A n m) (R : Plan B m e)
      (K : CEKStack (.plan (.tensor A B) (n + 0) (e + 0)) w) :
      CEKStep (.cmd (.invoke (.await hA) (.seqv L R)) K)
              (.cmd (.read L) (.cons (.awaitBindPair hA L R) K))
  | invokeExpose {X A F : Ty} {n e : Nat} (hF : F.fo = true) (v : Val (.arr X (.seq A F)) n e)
      (K : CEKStack (.plan (.seq (.arr X A) F) (n + 0) (e + 0)) w) :
      CEKStep (.cmd (.invoke (.expose hF) v) K) (.ret (Plan.ret (exposeVal hF v)) K)
  | invokeAssocL {A B C : Ty} {n m e : Nat} (P : Plan (.seq A B) n m) (T : Plan C m e)
      (K : CEKStack (.plan (.seq A (.seq B C)) (n + 0) (e + 0)) w) :
      CEKStep (.cmd (.invoke .assocL (.seqv P T)) K)
              (.cmd (.split P) (.cons (.assocLSplit T) K))
  | invokeAssocR {A B C : Ty} {n m e : Nat} (L : Plan A n m) (P : Plan (.seq B C) m e)
      (K : CEKStack (.plan (.seq (.seq A B) C) (n + 0) (e + 0)) w) :
      CEKStep (.cmd (.invoke .assocR (.seqv L P)) K)
              (.cmd (.split P) (.cons (.assocRSplit L) K))
  | invokeInterch {A B C D : Ty} {n₁ m e₁ n₂ m₂ e₂ n e : Nat}
      (L : Plan A n₁ m) (R : Plan C m e₁) (M : Plan B n₂ m₂) (N : Plan D m₂ e₂)
      (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e)
      (K : CEKStack (.plan (.seq (.tensor A B) (.tensor C D)) (n + 0) (e + 0)) w) :
      CEKStep (.cmd (.invoke .interch (.pair (.seqv L R) (.seqv M N) hn he)) K)
              (.cmd (.bind L (.pairL M)) (.cons (.interchBindR R M N hn he) K))
  | invokeMux {A : Ty} {d f : Nat} (T₀ T₁ : Plan A d f)
      (K : CEKStack (.plan (.seq A Q) (1 + d) (0 + f)) w) :
      CEKStep (.cmd (.invoke (.mux T₀ T₁) (.wire 1)) K) (.ret (muxPlan T₀ T₁) K)
  -- `split` rules
  | splitRet {A B : Ty} {n m e : Nat} (L : Plan A n m) (R : Plan B m e)
      (K : CEKStack (.split A B n e) w) :
      CEKStep (.cmd (.split (.ret (.seqv L R))) K)
              (.ret (L.cast rfl (mid_eq L R), R.cast (mid_eq L R) rfl) K)
  | splitPre {A B : Ty} {n e : Nat} (P : Circ n) (T : Plan (.seq A B) n e)
      (K : CEKStack (.split A B n e) w) :
      CEKStep (.cmd (.split (.pre P T)) K) (.cmd (.split T) (.cons (.splitPre P) K))
  | splitPost {A B : Ty} {n e : Nat} (T : Plan (.seq A B) n e) (P : Circ e)
      (K : CEKStack (.split A B n e) w) :
      CEKStep (.cmd (.split (.post T P)) K) (.cmd (.split T) (.cons (.splitPost P) K))
  | splitKeep {A B : Ty} {n' e' n e : Nat} (k : Nat) (T : Plan (.seq A B) n' e')
      (hn : n' + k = n) (he : e' + k = e) (K : CEKStack (.split A B n e) w) :
      CEKStep (.cmd (.split (.keep k T hn he)) K)
              (.cmd (.split T) (.cons (.splitKeep k hn he) K))
  | splitCase {A B : Ty} {n' e' n e : Nat} (T₀ T₁ : Plan (.seq A B) n' e')
      (hn : n' + 1 = n) (he : e' + 1 = e) (K : CEKStack (.split A B n e) w) :
      CEKStep (.cmd (.split (.case T₀ T₁ hn he)) K)
              (.cmd (.split T₀) (.cons (.splitCaseL T₁ hn he) K))
  -- `read` rules
  | readUnit (K : CEKStack (.circ (0 + Ty.one.neg)) w) :
      CEKStep (.cmd (.read (.ret .unit)) K) (.ret (Circ.id _) K)
  | readBitw (K : CEKStack (.circ (1 + Ty.bit.neg)) w) :
      CEKStep (.cmd (.read (.ret .bitw)) K) (.ret (Circ.id _) K)
  | readWire (k : Nat) (K : CEKStack (.circ (k + (Ty.qreg k).neg)) w) :
      CEKStep (.cmd (.read (.ret (.wire k))) K) (.ret (Circ.id _) K)
  | readPair {A B : Ty} {n₁ e₁ n₂ e₂ n e : Nat} (v₁ : Val A n₁ e₁) (v₂ : Val B n₂ e₂)
      (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e)
      (K : CEKStack (.circ (n + (Ty.tensor A B).neg)) w) :
      CEKStep (.cmd (.read (.ret (.pair v₁ v₂ hn he))) K)
              (.cmd (.read (.ret v₁)) (.cons (.readPairR v₁ v₂ hn) K))
  | readSeqv {A B : Ty} {n m e : Nat} (L : Plan A n m) (R : Plan B m e)
      (K : CEKStack (.circ (n + (Ty.seq A B).neg)) w) :
      CEKStep (.cmd (.read (.ret (.seqv L R))) K)
              (.cmd (.read L) (.cons (.readSeqR L R) K))
  | readLam {Γ : Ctx} {A B : Ty} {n e : Nat} (t : Term .q (A :: Γ) B) (h : t.injFree = true)
      (ρ : Env Γ n e) (K : CEKStack (.circ (n + (Ty.arr A B).neg)) w) :
      CEKStep (.cmd (.read (.ret (.lam t h ρ))) K)
              (.cmd (.ap (.lam t h ρ) (Val.quote _)) (.cons (.readArrowRead (.lam t h ρ)) K))
  | readPrim (g : Gate) (K : CEKStack (.circ (0 + (Ty.arr g.ty g.ty).neg)) w) :
      CEKStep (.cmd (.read (.ret (.prim g))) K)
              (.cmd (.ap (.prim g) (Val.quote _)) (.cons (.readArrowRead (.prim g)) K))
  | readCastv (a b : Ty) (hn : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true)
      (K : CEKStack (.circ (0 + (Ty.arr a b).neg)) w) :
      CEKStep (.cmd (.read (.ret (.castv a b hn ha hb))) K)
              (.cmd (.ap (.castv a b hn ha hb) (Val.quote _))
                (.cons (.readArrowRead (.castv a b hn ha hb)) K))
  | readExposed {X A F : Ty} {n e' e : Nat} (hF : F.fo = true)
      (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e)
      (K : CEKStack (.circ (n + (Ty.arr X A).neg)) w) :
      CEKStep (.cmd (.read (.ret (.exposed hF f he))) K)
              (.cmd (.ap (.exposed hF f he) (Val.quote _))
                (.cons (.readArrowRead (.exposed hF f he)) K))
  | readFormal (A B : Ty) (K : CEKStack (.circ ((A.neg + B.pos) + (Ty.arr A B).neg)) w) :
      CEKStep (.cmd (.read (.ret (.formal A B))) K)
              (.cmd (.ap (.formal A B) (Val.quote _)) (.cons (.readArrowRead (.formal A B)) K))
  | readPre {A : Ty} {n e : Nat} (P : Circ n) (T : Plan A n e)
      (K : CEKStack (.circ (n + A.neg)) w) :
      CEKStep (.cmd (.read (.pre P T)) K) (.cmd (.read T) (.cons (.readPre P) K))
  | readPost {A : Ty} {n e : Nat} (T : Plan A n e) (P : Circ e)
      (K : CEKStack (.circ (n + A.neg)) w) :
      CEKStep (.cmd (.read (.post T P)) K) (.cmd (.read T) (.cons (.readPost P T.inv) K))
  | readKeep {A : Ty} {n' e' n e : Nat} (k : Nat) (T : Plan A n' e')
      (hn : n' + k = n) (he : e' + k = e) (K : CEKStack (.circ (n + A.neg)) w) :
      CEKStep (.cmd (.read (.keep k T hn he)) K) (.cmd (.read T) (.cons (.readKeep k hn) K))
  | readCase {A : Ty} {n' e' n e : Nat} (T₀ T₁ : Plan A n' e')
      (hn : n' + 1 = n) (he : e' + 1 = e) (K : CEKStack (.circ (n + A.neg)) w) :
      CEKStep (.cmd (.read (.case T₀ T₁ hn he)) K) (.cmd (.read T₀) (.cons (.readCaseR T₁ hn) K))
  -- Return-frame rules
  | retRootRead {A : Ty} {n e k : Nat} (hk : n + A.neg = k) (T : Plan A n e)
      (K : CEKStack (.circ k) w) :
      CEKStep (.ret T (.cons (.rootRead hk) K)) (.cmd (.read T) (castReadStack T hk K))
  | retExchWrap {Γ : Ctx} {A : Ty} {n e : Nat} (x : ExchR Γ n e) (T : Plan A n e)
      (K : CEKStack (.plan A n e) w) :
      CEKStep (.ret T (.cons (.exchWrap x) K)) (.ret (Plan.pre x.πi (Plan.post T x.πo)) K)
  | retWrapPlan {Γ₁ Γ₂ : Ctx} {B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (T : Plan B (x.n₁ + x.n₂) (x.e₁ + x.e₂)) (K : CEKStack (.plan B n e) w) :
      CEKStep (.ret T (.cons (.wrapPlan x) K)) (.ret (x.wrap T) K)
  | retAppEvalArg {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (a : Term .q Γ₂ A) (ha : a.injFree = true) (Tf : Plan (.arr A B) x.n₁ x.e₁)
      (K : CEKStack (.plan B n e) w) :
      CEKStep (.ret Tf (.cons (.appEvalArg x a ha) K))
              (.cmd (.eval a ha x.ρ₂) (.cons (.appBind x Tf) K))
  | retAppBind {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (Tf : Plan (.arr A B) x.n₁ x.e₁) (Ta : Plan A x.n₂ x.e₂) (K : CEKStack (.plan B n e) w) :
      CEKStep (.ret Ta (.cons (.appBind x Tf) K))
              (.cmd (.bind Tf (.appFun Ta)) (.cons (.wrapPlan x) K))
  | retPairEvalR {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (u : Term .q Γ₂ B) (hu : u.injFree = true) (Tt : Plan A x.n₁ x.e₁)
      (K : CEKStack (.plan (.tensor A B) n e) w) :
      CEKStep (.ret Tt (.cons (.pairEvalR x u hu) K))
              (.cmd (.eval u hu x.ρ₂) (.cons (.pairBind x Tt) K))
  | retPairBind {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (Tt : Plan A x.n₁ x.e₁) (Tu : Plan B x.n₂ x.e₂)
      (K : CEKStack (.plan (.tensor A B) n e) w) :
      CEKStep (.ret Tu (.cons (.pairBind x Tt) K))
              (.cmd (.bind Tt (.pairL Tu)) (.cons (.wrapPlan x) K))
  | retLetUnitBind {Γ₁ Γ₂ : Ctx} {C : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (u : Term .q Γ₂ C) (hu : u.injFree = true) (Tt : Plan .one x.n₁ x.e₁)
      (K : CEKStack (.plan C n e) w) :
      CEKStep (.ret Tt (.cons (.letUnitBind x u hu) K))
              (.cmd (.bind Tt (.letUnit u hu x.ρ₂)) (.cons (.wrapPlan x) K))
  | retLetPairBind {Γ₁ Γ₂ : Ctx} {A B C : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (N : Term .q (A :: B :: Γ₂) C) (hN : N.injFree = true)
      (TM : Plan (.tensor A B) x.n₁ x.e₁) (K : CEKStack (.plan C n e) w) :
      CEKStep (.ret TM (.cons (.letPairBind x N hN) K))
              (.cmd (.bind TM (.letPair N hN x.ρ₂)) (.cons (.wrapPlan x) K))
  | retSeqEvalR {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (u : Term .q Γ₂ B) (hu : u.injFree = true) (T : Plan A x.n₁ x.e₁)
      (K : CEKStack (.plan (.seq A B) n e) w) :
      CEKStep (.ret T (.cons (.seqEvalR x u hu) K))
              (.cmd (.eval u hu x.ρ₂) (.cons (.seqRet x T) K))
  | retSeqRet {Γ₁ Γ₂ : Ctx} {A B : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (T : Plan A x.n₁ x.e₁) (U : Plan B x.n₂ x.e₂)
      (K : CEKStack (.plan (.seq A B) n e) w) :
      CEKStep (.ret U (.cons (.seqRet x T) K)) (.ret (x.wrap (Plan.ret (seqIntro T U))) K)
  | retLetSeqBind {Γ₁ Γ₂ Δ Θ : Ctx} {A B C D : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (y : SplitR Δ Θ x.n₂ x.e₂) (N₁ : Term .q (A :: Δ) C) (h₁ : N₁.injFree = true)
      (N₂ : Term .q (B :: Θ) D) (h₂ : N₂.injFree = true) (TM : Plan (.seq A B) x.n₁ x.e₁)
      (K : CEKStack (.plan (.seq C D) n e) w) :
      CEKStep (.ret TM (.cons (.letSeqBind x y N₁ h₁ N₂ h₂) K))
              (.cmd (.bind TM (.letSeq (.appArg (.lam N₁ h₁ y.ρ₁)) (.appArg (.lam N₂ h₂ y.ρ₂))))
                (.cons (.letSeqWrap x y) K))
  | retLetSeqWrap {Γ₁ Γ₂ Δ Θ : Ctx} {C D : Ty} {n e : Nat} (x : SplitR Γ₁ Γ₂ n e)
      (y : SplitR Δ Θ x.n₂ x.e₂)
      (T : Plan (.seq C D) (x.n₁ + (y.n₁ + y.n₂)) (x.e₁ + (y.e₁ + y.e₂)))
      (K : CEKStack (.plan (.seq C D) n e) w) :
      CEKStep (.ret T (.cons (.letSeqWrap x y) K))
              (.ret (x.wrap (Plan.pre (.par (.id _) y.πi rfl)
                (Plan.post (T.cast (by rw [y.hn]) (by rw [y.he])) (.par (.id _) y.πo rfl)))) K)
  | retAwaitBind {A B : Ty} {n e : Nat} (hA : A.fo = true) (T : Plan (.seq A B) n e)
      (K : CEKStack (.plan (.tensor A B) n e) w) :
      CEKStep (.ret T (.cons (.awaitBind hA) K)) (.cmd (.bind T (.await hA)) K)
  | retExposeBind {X A F : Ty} {n e : Nat} (hF : F.fo = true) (T : Plan (.arr X (.seq A F)) n e)
      (K : CEKStack (.plan (.seq (.arr X A) F) n e) w) :
      CEKStep (.ret T (.cons (.exposeBind hF) K)) (.cmd (.bind T (.expose hF)) K)
  | retAssocLBind {A B C : Ty} {n e : Nat} (T : Plan (.seq (.seq A B) C) n e)
      (K : CEKStack (.plan (.seq A (.seq B C)) n e) w) :
      CEKStep (.ret T (.cons .assocLBind K)) (.cmd (.bind T .assocL) K)
  | retAssocRBind {A B C : Ty} {n e : Nat} (T : Plan (.seq A (.seq B C)) n e)
      (K : CEKStack (.plan (.seq (.seq A B) C) n e) w) :
      CEKStep (.ret T (.cons .assocRBind K)) (.cmd (.bind T .assocR) K)
  | retInterchBind {A B C D : Ty} {n e : Nat} (T : Plan (.tensor (.seq A C) (.seq B D)) n e)
      (K : CEKStack (.plan (.seq (.tensor A B) (.tensor C D)) n e) w) :
      CEKStep (.ret T (.cons .interchBind K)) (.cmd (.bind T .interch) K)
  | retMuxEvalT0 {Γ₀ Δ : Ctx} {A : Ty} {n e : Nat} (x : SplitR Γ₀ Δ n e)
      (t₀ : Term .q Δ A) (h₀ : t₀.injFree = true) (t₁ : Term .q Δ A) (h₁ : t₁.injFree = true)
      (Tc : Plan Q x.n₁ x.e₁) (K : CEKStack (.plan (.seq A Q) n e) w) :
      CEKStep (.ret Tc (.cons (.muxEvalT0 x t₀ h₀ t₁ h₁) K))
              (.cmd (.eval t₀ h₀ x.ρ₂) (.cons (.muxEvalT1 x Tc t₁ h₁) K))
  | retMuxEvalT1 {Γ₀ Δ : Ctx} {A : Ty} {n e : Nat} (x : SplitR Γ₀ Δ n e)
      (Tc : Plan Q x.n₁ x.e₁) (t₁ : Term .q Δ A) (h₁ : t₁.injFree = true)
      (T₀ : Plan A x.n₂ x.e₂) (K : CEKStack (.plan (.seq A Q) n e) w) :
      CEKStep (.ret T₀ (.cons (.muxEvalT1 x Tc t₁ h₁) K))
              (.cmd (.eval t₁ h₁ x.ρ₂) (.cons (.muxBind x Tc T₀) K))
  | retMuxBind {Γ₀ Δ : Ctx} {A : Ty} {n e : Nat} (x : SplitR Γ₀ Δ n e)
      (Tc : Plan Q x.n₁ x.e₁) (T₀ : Plan A x.n₂ x.e₂) (T₁ : Plan A x.n₂ x.e₂)
      (K : CEKStack (.plan (.seq A Q) n e) w) :
      CEKStep (.ret T₁ (.cons (.muxBind x Tc T₀) K))
              (.cmd (.bind Tc (.mux T₀ T₁)) (.cons (.wrapPlan x) K))
  | retApGate (g : Gate) {d r : Nat} (v : Val g.ty d r) (D : Circ (d + g.ty.neg))
      (K : CEKStack (.plan g.ty (d + 0) (r + 0)) w) :
      CEKStep (.ret D (.cons (.apGate g v) K)) (.ret (gateApply g v D) K)
  | retApCast (a b : Ty) (hn : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true)
      {d r : Nat} (v : Val a d r) (D : Circ (d + a.neg))
      (K : CEKStack (.plan b (d + 0) (r + 0)) w) :
      CEKStep (.ret D (.cons (.apCast a b hn ha hb v) K)) (.ret (castApply hn ha hb v D) K)
  | retApExposedSplit {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
      (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r)
      (P : Plan (.seq A F) (d + n) (r + e')) (K : CEKStack (.plan A (d + n) (r + e)) w) :
      CEKStep (.ret P (.cons (.apExposedSplit hF f he v) K))
              (.cmd (.split P) (.cons (.apExposedSplitDone hF f he v) K))
  | retApExposedSplitDone {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
      (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r)
      (LR : Plan A (d + n) (mid A (d + n)) × Plan F (mid A (d + n)) (r + e'))
      (K : CEKStack (.plan A (d + n) (r + e)) w) :
      CEKStep (.ret LR (.cons (.apExposedSplitDone hF f he v) K))
              (.cmd (.read LR.2) (.cons (.apExposedRead hF f he v LR.1) K))
  | retApExposedRead {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
      (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r)
      (L : Plan A (d + n) (mid A (d + n))) (D : Circ (mid A (d + n) + F.neg))
      (K : CEKStack (.plan A (d + n) (r + e)) w) :
      CEKStep (.ret D (.cons (.apExposedRead hF f he v L) K))
              (.ret (exposeApply hF f he v L D) K)
  | retApFormal (A B : Ty) {d r : Nat} (v : Val A d r) (D : Circ (d + A.neg))
      (K : CEKStack (.plan B (d + (A.neg + B.pos)) (r + (A.pos + B.neg))) w) :
      CEKStep (.ret D (.cons (.apFormal A B v) K)) (.ret (formalApply A B v D) K)
  | retBindPre {B : Ty} {n e d f : Nat} (P : Circ n) (T' : Plan B (n + d) (e + f))
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.ret T' (.cons (.bindPre P) K)) (.ret (Plan.pre (.par P (.id d) rfl) T') K)
  | retBindPost {B : Ty} {n e d f : Nat} (P : Circ e) (T' : Plan B (n + d) (e + f))
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.ret T' (.cons (.bindPost P) K)) (.ret (Plan.post T' (.par P (.id f) rfl)) K)
  | retBindKeep {B : Ty} {n' e' n e d f : Nat} (k : Nat) (hn : n' + k = n) (he : e' + k = e)
      (T' : Plan B (n' + d) (e' + f)) (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.ret T' (.cons (.bindKeep k hn he) K)) (.ret (keepBind k T' hn he) K)
  | retBindCaseL {A B : Ty} {n' e' n e d f : Nat} (T₁ : Plan A n' e') (κ : Client A B d f)
      (hn : n' + 1 = n) (he : e' + 1 = e) (T₀' : Plan B (n' + d) (e' + f))
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.ret T₀' (.cons (.bindCaseL T₁ κ hn he) K))
              (.cmd (.bind T₁ κ) (.cons (.bindCaseR T₀' hn he) K))
  | retBindCaseR {B : Ty} {n' e' n e d f : Nat} (T₀' T₁' : Plan B (n' + d) (e' + f))
      (hn : n' + 1 = n) (he : e' + 1 = e) (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.ret T₁' (.cons (.bindCaseR T₀' hn he) K)) (.ret (caseBind T₀' T₁' hn he) K)
  | retSwapIO {B : Ty} {n d e f : Nat} (T : Plan B (d + n) (f + e))
      (K : CEKStack (.plan B (n + d) (e + f)) w) :
      CEKStep (.ret T (.cons .swapIOFrame K)) (.ret T.swapIO K)
  | retCastPlan {C : Ty} {n' e' n e : Nat} (hn : n' = n) (he : e' = e) (T : Plan C n' e')
      (K : CEKStack (.plan C n e) w) :
      CEKStep (.ret T (.cons (.castPlanFrame hn he) K)) (.ret (T.cast hn he) K)
  | retLetSeqInvokeR {B C D : Ty} {n m e d₁ f₁ d₂ f₂ : Nat} (R : Plan B m e)
      (η : Client B D d₂ f₂) (TL : Plan C (n + d₁) (m + f₁))
      (K : CEKStack (.plan (.seq C D) (n + (d₁ + d₂)) (e + (f₁ + f₂))) w) :
      CEKStep (.ret TL (.cons (.letSeqInvokeR R η) K))
              (.cmd (.bind R η) (.cons (.letSeqInvokeRet TL) K))
  | retLetSeqInvokeRet {C D : Ty} {n m e d₁ f₁ d₂ f₂ : Nat} (TL : Plan C (n + d₁) (m + f₁))
      (TR : Plan D (m + d₂) (e + f₂))
      (K : CEKStack (.plan (.seq C D) (n + (d₁ + d₂)) (e + (f₁ + f₂))) w) :
      CEKStep (.ret TR (.cons (.letSeqInvokeRet TL) K)) (.ret (Plan.ret (letSeqVal TL TR)) K)
  | retAwaitBindPair {A B : Ty} {n m e : Nat} (hA : A.fo = true)
      (L : Plan A n m) (R : Plan B m e) (D : Circ (n + A.neg))
      (K : CEKStack (.plan (.tensor A B) (n + 0) (e + 0)) w) :
      CEKStep (.ret D (.cons (.awaitBindPair hA L R) K))
              (.cmd (.bind R (.pairR (Val.quote _))) (.cons (.awaitPlanFrame hA L D) K))
  | retAwaitPlan {A B : Ty} {n m e : Nat} (hA : A.fo = true)
      (L : Plan A n m) (D : Circ (n + A.neg)) (T : Plan (.tensor A B) (m + A.pos) (e + A.neg))
      (K : CEKStack (.plan (.tensor A B) (n + 0) (e + 0)) w) :
      CEKStep (.ret T (.cons (.awaitPlanFrame hA L D) K)) (.ret (awaitPlan hA L D T) K)
  | retAssocLSplit {A B C : Ty} {n m e : Nat} (T : Plan C m e)
      (LR : Plan A n (mid A n) × Plan B (mid A n) m)
      (K : CEKStack (.plan (.seq A (.seq B C)) n e) w) :
      CEKStep (.ret LR (.cons (.assocLSplit T) K))
              (.ret (Plan.ret (.seqv LR.1 (.ret (.seqv LR.2 T)))) K)
  | retAssocRSplit {A B C : Ty} {n m e : Nat} (L : Plan A n m)
      (RT : Plan B m (mid B m) × Plan C (mid B m) e)
      (K : CEKStack (.plan (.seq (.seq A B) C) n e) w) :
      CEKStep (.ret RT (.cons (.assocRSplit L) K))
              (.ret (Plan.ret (.seqv (.ret (.seqv L RT.1)) RT.2)) K)
  | retInterchBindR {A B C D : Ty} {n₁ m e₁ n₂ m₂ e₂ n e : Nat}
      (R : Plan C m e₁) (M : Plan B n₂ m₂) (N : Plan D m₂ e₂)
      (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e) (LM : Plan (.tensor A B) (n₁ + n₂) (m + m₂))
      (K : CEKStack (.plan (.seq (.tensor A B) (.tensor C D)) n e) w) :
      CEKStep (.ret LM (.cons (.interchBindR R M N hn he) K))
              (.cmd (.bind R (.pairL N)) (.cons (.interchRet LM hn he) K))
  | retInterchRet {A B C D : Ty} {n₁ m e₁ n₂ m₂ e₂ n e : Nat}
      (LM : Plan (.tensor A B) (n₁ + n₂) (m + m₂)) (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e)
      (RN : Plan (.tensor C D) (m + m₂) (e₁ + e₂))
      (K : CEKStack (.plan (.seq (.tensor A B) (.tensor C D)) n e) w) :
      CEKStep (.ret RN (.cons (.interchRet LM hn he) K))
              (.ret (Plan.ret (.seqv (LM.cast hn rfl) (RN.cast rfl he))) K)
  | retSplitPre {A B : Ty} {n e : Nat} (P : Circ n)
      (LR : Plan A n (mid A n) × Plan B (mid A n) e) (K : CEKStack (.split A B n e) w) :
      CEKStep (.ret LR (.cons (.splitPre P) K)) (.ret (Plan.pre P LR.1, LR.2) K)
  | retSplitPost {A B : Ty} {n e : Nat} (P : Circ e)
      (LR : Plan A n (mid A n) × Plan B (mid A n) e) (K : CEKStack (.split A B n e) w) :
      CEKStep (.ret LR (.cons (.splitPost P) K)) (.ret (LR.1, Plan.post LR.2 P) K)
  | retSplitKeep {A B : Ty} {n' e' n e : Nat} (k : Nat) (hn : n' + k = n) (he : e' + k = e)
      (LR : Plan A n' (mid A n') × Plan B (mid A n') e') (K : CEKStack (.split A B n e) w) :
      CEKStep (.ret LR (.cons (.splitKeep k hn he) K))
              (.ret (Plan.keep k LR.1 hn (by have := LR.1.inv; widths),
                     Plan.keep k LR.2 (by have := LR.1.inv; widths) he) K)
  | retSplitCaseL {A B : Ty} {n' e' n e : Nat} (T₁ : Plan (.seq A B) n' e')
      (hn : n' + 1 = n) (he : e' + 1 = e)
      (LR₀ : Plan A n' (mid A n') × Plan B (mid A n') e') (K : CEKStack (.split A B n e) w) :
      CEKStep (.ret LR₀ (.cons (.splitCaseL T₁ hn he) K))
              (.cmd (.split T₁) (.cons (.splitCaseR LR₀.1 LR₀.2 hn he) K))
  | retSplitCaseR {A B : Ty} {n' e' n e : Nat}
      (L₀ : Plan A n' (mid A n')) (R₀ : Plan B (mid A n') e')
      (hn : n' + 1 = n) (he : e' + 1 = e)
      (LR₁ : Plan A n' (mid A n') × Plan B (mid A n') e') (K : CEKStack (.split A B n e) w) :
      CEKStep (.ret LR₁ (.cons (.splitCaseR L₀ R₀ hn he) K))
              (.ret (Plan.case L₀ LR₁.1 hn (by have := L₀.inv; widths),
                     Plan.case R₀ LR₁.2 (by have := L₀.inv; widths) he) K)
  | retReadPairR {A B : Ty} {n₁ e₁ n₂ e₂ n : Nat}
      (v₁ : Val A n₁ e₁) (v₂ : Val B n₂ e₂) (hn : n₁ + n₂ = n)
      (D₁ : Circ (n₁ + A.neg)) (K : CEKStack (.circ (n + (A.neg + B.neg))) w) :
      CEKStep (.ret D₁ (.cons (.readPairR v₁ v₂ hn) K))
              (.cmd (.read (.ret v₂)) (.cons (.readPairWrap v₁ v₂ hn D₁) K))
  | retReadPairWrap {A B : Ty} {n₁ e₁ n₂ e₂ n : Nat}
      (v₁ : Val A n₁ e₁) (v₂ : Val B n₂ e₂) (hn : n₁ + n₂ = n)
      (D₁ : Circ (n₁ + A.neg)) (D₂ : Circ (n₂ + B.neg))
      (K : CEKStack (.circ (n + (A.neg + B.neg))) w) :
      CEKStep (.ret D₂ (.cons (.readPairWrap v₁ v₂ hn D₁) K)) (.ret (pairRead v₁ v₂ hn D₁ D₂) K)
  | retReadSeqR {A B : Ty} {n m e : Nat} (L : Plan A n m) (R : Plan B m e)
      (DL : Circ (n + A.neg)) (K : CEKStack (.circ (n + (A.neg + B.neg))) w) :
      CEKStep (.ret DL (.cons (.readSeqR L R) K))
              (.cmd (.read R) (.cons (.readSeqWrap L DL) K))
  | retReadSeqWrap {A B : Ty} {n m : Nat} (L : Plan A n m) (DL : Circ (n + A.neg))
      (DR : Circ (m + B.neg)) (K : CEKStack (.circ (n + (A.neg + B.neg))) w) :
      CEKStep (.ret DR (.cons (.readSeqWrap L DL) K)) (.ret (seqRead L DL DR) K)
  | retReadArrowRead {A B : Ty} {n e : Nat} (f : Val (.arr A B) n e)
      (P : Plan B (A.pos + n) (A.neg + e)) (K : CEKStack (.circ (n + (A.pos + B.neg))) w) :
      CEKStep (.ret P (.cons (.readArrowRead f) K))
              (.cmd (.read P) (.cons (.readArrowWrap f) K))
  | retReadArrowWrap {A B : Ty} {n e : Nat} (f : Val (.arr A B) n e)
      (D : Circ ((A.pos + n) + B.neg)) (K : CEKStack (.circ (n + (A.pos + B.neg))) w) :
      CEKStep (.ret D (.cons (.readArrowWrap f) K)) (.ret (arrowRead f D) K)
  | retReadPre {A : Ty} {n : Nat} (P : Circ n) (D : Circ (n + A.neg))
      (K : CEKStack (.circ (n + A.neg)) w) :
      CEKStep (.ret D (.cons (.readPre P) K)) (.ret (Circ.seq (.par P (.id A.neg) rfl) D) K)
  | retReadPost {A : Ty} {n e' : Nat} (P : Circ e') (hT : n + A.neg = A.pos + e')
      (D : Circ (n + A.neg)) (K : CEKStack (.circ (n + A.neg)) w) :
      CEKStep (.ret D (.cons (.readPost P hT) K)) (.ret (Circ.seq D (.par (.id A.pos) P (by omega))) K)
  | retReadKeep {A : Ty} {n' n : Nat} (k : Nat) (hn : n' + k = n) (D : Circ (n' + A.neg))
      (K : CEKStack (.circ (n + A.neg)) w) :
      CEKStep (.ret D (.cons (.readKeep k hn) K))
              (.ret (Circ.seq (.par (.id n') (.swap k A.neg rfl) (by omega)) (.par D (.id k) (by omega))) K)
  | retReadCaseR {A : Ty} {n' e' n : Nat} (T₁ : Plan A n' e') (hn : n' + 1 = n)
      (D₀ : Circ (n' + A.neg)) (K : CEKStack (.circ (n + A.neg)) w) :
      CEKStep (.ret D₀ (.cons (.readCaseR T₁ hn) K))
              (.cmd (.read T₁) (.cons (.readCaseWrap D₀ hn) K))
  | retReadCaseWrap {A : Ty} {n' n : Nat} (D₀ : Circ (n' + A.neg)) (hn : n' + 1 = n)
      (D₁ : Circ (n' + A.neg)) (K : CEKStack (.circ (n + A.neg)) w) :
      CEKStep (.ret D₁ (.cons (.readCaseWrap D₀ hn) K))
              (.ret (Circ.seq (.par (.id n') (.swap 1 A.neg rfl) (by omega)) (.ctrl D₀ D₁ (by omega))) K)

namespace CEKState

/-- Step a return value into the top continuation frame. -/
def stepFrame {α β : AnsKind} {w : Nat} (v : AnsVal α) (f : CEKFrame α β)
    (K : CEKStack β w) : CEKState w :=
  match f with
  | .rootRead hk => .cmd (.read v) (castReadStack v hk K)
  | .exchWrap x => .ret (Plan.pre x.πi (Plan.post v x.πo)) K
  | .wrapPlan x => .ret (x.wrap v) K
  | .appEvalArg x a ha => .cmd (.eval a ha x.ρ₂) (.cons (.appBind x v) K)
  | .appBind x Tf => .cmd (.bind Tf (.appFun v)) (.cons (.wrapPlan x) K)
  | .pairEvalR x u hu => .cmd (.eval u hu x.ρ₂) (.cons (.pairBind x v) K)
  | .pairBind x Tt => .cmd (.bind Tt (.pairL v)) (.cons (.wrapPlan x) K)
  | .letUnitBind x u hu => .cmd (.bind v (.letUnit u hu x.ρ₂)) (.cons (.wrapPlan x) K)
  | .letPairBind x N hN => .cmd (.bind v (.letPair N hN x.ρ₂)) (.cons (.wrapPlan x) K)
  | .seqEvalR x u hu => .cmd (.eval u hu x.ρ₂) (.cons (.seqRet x v) K)
  | .seqRet x T => .ret (x.wrap (Plan.ret (seqIntro T v))) K
  | .letSeqBind x y N₁ h₁ N₂ h₂ =>
    .cmd (.bind v (.letSeq (.appArg (.lam N₁ h₁ y.ρ₁)) (.appArg (.lam N₂ h₂ y.ρ₂))))
      (.cons (.letSeqWrap x y) K)
  | .letSeqWrap x y =>
    .ret (x.wrap (Plan.pre (.par (.id _) y.πi rfl)
      (Plan.post (v.cast (by rw [y.hn]) (by rw [y.he])) (.par (.id _) y.πo rfl)))) K
  | .awaitBind hA => .cmd (.bind v (.await hA)) K
  | .exposeBind hF => .cmd (.bind v (.expose hF)) K
  | .assocLBind => .cmd (.bind v .assocL) K
  | .assocRBind => .cmd (.bind v .assocR) K
  | .interchBind => .cmd (.bind v .interch) K
  | .muxEvalT0 x t₀ h₀ t₁ h₁ => .cmd (.eval t₀ h₀ x.ρ₂) (.cons (.muxEvalT1 x v t₁ h₁) K)
  | .muxEvalT1 x Tc t₁ h₁ => .cmd (.eval t₁ h₁ x.ρ₂) (.cons (.muxBind x Tc v) K)
  | .muxBind x Tc T₀ => .cmd (.bind Tc (.mux T₀ v)) (.cons (.wrapPlan x) K)
  | .apGate g u => .ret (gateApply g u v) K
  | .apCast _ _ hn ha hb u => .ret (castApply hn ha hb u v) K
  | .apExposedSplit hF f he u => .cmd (.split v) (.cons (.apExposedSplitDone hF f he u) K)
  | .apExposedSplitDone hF f he u => .cmd (.read v.2) (.cons (.apExposedRead hF f he u v.1) K)
  | .apExposedRead hF f he u L => .ret (exposeApply hF f he u L v) K
  | .apFormal A B u => .ret (formalApply A B u v) K
  | .bindPre P => .ret (Plan.pre (.par P (.id _) rfl) v) K
  | .bindPost P => .ret (Plan.post v (.par P (.id _) rfl)) K
  | .bindKeep k hn he => .ret (keepBind k v hn he) K
  | .bindCaseL T₁ κ hn he => .cmd (.bind T₁ κ) (.cons (.bindCaseR v hn he) K)
  | .bindCaseR T₀' hn he => .ret (caseBind T₀' v hn he) K
  | .swapIOFrame => .ret v.swapIO K
  | .castPlanFrame hn he => .ret (v.cast hn he) K
  | .letSeqInvokeR R η => .cmd (.bind R η) (.cons (.letSeqInvokeRet v) K)
  | .letSeqInvokeRet TL => .ret (Plan.ret (letSeqVal TL v)) K
  | .awaitBindPair hA L R => .cmd (.bind R (.pairR (Val.quote _))) (.cons (.awaitPlanFrame hA L v) K)
  | .awaitPlanFrame hA L D => .ret (awaitPlan hA L D v) K
  | .assocLSplit T => .ret (Plan.ret (.seqv v.1 (.ret (.seqv v.2 T)))) K
  | .assocRSplit L => .ret (Plan.ret (.seqv (.ret (.seqv L v.1)) v.2)) K
  | .interchBindR R M N hn he => .cmd (.bind R (.pairL N)) (.cons (.interchRet v hn he) K)
  | .interchRet LM hn he => .ret (Plan.ret (.seqv (LM.cast hn rfl) (v.cast rfl he))) K
  | .splitPre P => .ret (Plan.pre P v.1, v.2) K
  | .splitPost P => .ret (v.1, Plan.post v.2 P) K
  | .splitKeep k hn he =>
    .ret (Plan.keep k v.1 hn (by have := v.1.inv; widths),
      Plan.keep k v.2 (by have := v.1.inv; widths) he) K
  | .splitCaseL T₁ hn he => .cmd (.split T₁) (.cons (.splitCaseR v.1 v.2 hn he) K)
  | .splitCaseR L₀ R₀ hn he =>
    .ret (Plan.case L₀ v.1 hn (by have := L₀.inv; widths),
      Plan.case R₀ v.2 (by have := L₀.inv; widths) he) K
  | .readPairR v₁ v₂ hn => .cmd (.read (.ret v₂)) (.cons (.readPairWrap v₁ v₂ hn v) K)
  | .readPairWrap v₁ v₂ hn D₁ => .ret (pairRead v₁ v₂ hn D₁ v) K
  | .readSeqR L R => .cmd (.read R) (.cons (.readSeqWrap L v) K)
  | .readSeqWrap L DL => .ret (seqRead L DL v) K
  | .readArrowRead f => .cmd (.read v) (.cons (.readArrowWrap f) K)
  | .readArrowWrap f => .ret (arrowRead f v) K
  | .readPre P => .ret (Circ.seq (.par P (.id _) rfl) v) K
  | .readPost (A := A) (n := n) (e' := e') P hT =>
    .ret (Circ.seq v (.par (.id A.pos) P (by omega))) K
  | .readKeep (A := A) (n' := n') (n := n) k hn =>
    .ret (Circ.seq (.par (.id n') (.swap k A.neg rfl) (by omega)) (.par v (.id k) (by omega))) K
  | .readCaseR T₁ hn => .cmd (.read T₁) (.cons (.readCaseWrap v hn) K)
  | .readCaseWrap (A := A) (n' := n') (n := n) D₀ hn =>
    .ret (Circ.seq (.par (.id n') (.swap 1 A.neg rfl) (by omega)) (.ctrl D₀ v (by omega))) K

/-- Step a command dispatch. -/
def stepCmd {w : Nat} (c : Cmd) (K : CEKStack c.kind w) : CEKState w :=
  match c, K with
  | .eval t h ρ, K =>
    match t, h, ρ with
    | .var _ _, _, .cons v .nil _ _ => .ret ((Plan.ret v).cast (by omega) (by omega)) K
    | .unit, _, .nil => .ret (Plan.ret .unit) K
    | .exch E t, h, ρ =>
      let x := Env.exch E ρ
      .cmd (.eval t h x.ρ) (.cons (.exchWrap x) K)
    | .lam t, h, ρ => .ret (Plan.ret (.lam t h ρ)) K
    | .app s f a, h, ρ =>
      let x := Env.split s ρ
      .cmd (.eval f (Bool.and_left h) x.ρ₁) (.cons (.appEvalArg x a (Bool.and_right h)) K)
    | .pair s t u, h, ρ =>
      let x := Env.split s ρ
      .cmd (.eval t (Bool.and_left h) x.ρ₁) (.cons (.pairEvalR x u (Bool.and_right h)) K)
    | .letUnit s t u, h, ρ =>
      let x := Env.split s ρ
      .cmd (.eval t (Bool.and_left h) x.ρ₁) (.cons (.letUnitBind x u (Bool.and_right h)) K)
    | .letPair s M N, h, ρ =>
      let x := Env.split s ρ
      .cmd (.eval M (Bool.and_left h) x.ρ₁) (.cons (.letPairBind x N (Bool.and_right h)) K)
    | .gate g, _, .nil => .ret (Plan.ret (.prim g)) K
    | .inj .., h, _ => absurd h (by simp [Term.injFree])
    | .cast a b hn ha hb, _, .nil => .ret (Plan.ret (.castv a b hn ha hb)) K
    | .seq s t u, h, ρ =>
      let x := Env.split s ρ
      .cmd (.eval t (Bool.and_left h) x.ρ₁) (.cons (.seqEvalR x u (Bool.and_right h)) K)
    | .letSeq s s' M N₁ N₂, h, ρ =>
      let x := Env.split s ρ
      let y := Env.split s' x.ρ₂
      .cmd (.eval M (Bool.and_left (Bool.and_left h)) x.ρ₁)
        (.cons (.letSeqBind x y N₁ (Bool.and_right (Bool.and_left h)) N₂ (Bool.and_right h)) K)
    | .awaitQ hA t, h, ρ => .cmd (.eval t h ρ) (.cons (.awaitBind hA) K)
    | .expose hF t, h, ρ => .cmd (.eval t h ρ) (.cons (.exposeBind hF) K)
    | .assocL t, h, ρ => .cmd (.eval t h ρ) (.cons .assocLBind K)
    | .assocR t, h, ρ => .cmd (.eval t h ρ) (.cons .assocRBind K)
    | .interch t, h, ρ => .cmd (.eval t h ρ) (.cons .interchBind K)
    | .mux s c t₀ t₁, h, ρ =>
      let x := Env.split s ρ
      .cmd (.eval c (Bool.and_left (Bool.and_left h)) x.ρ₁)
        (.cons (.muxEvalT0 x t₀ (Bool.and_right (Bool.and_left h)) t₁ (Bool.and_right h)) K)
  | .ap f v, K =>
    match f, v with
    | .lam t h ρ, v => .cmd (.eval t h (.cons v ρ rfl rfl)) K
    | .prim g, v => .cmd (.read (.ret v)) (.cons (.apGate g v) K)
    | .castv a b hn ha hb, v => .cmd (.read (.ret v)) (.cons (.apCast a b hn ha hb v) K)
    | .exposed hF f he, v => .cmd (.ap f v) (.cons (.apExposedSplit hF f he v) K)
    | .formal A B, v => .cmd (.read (.ret v)) (.cons (.apFormal A B v) K)
  | .bind T κ, K =>
    match T with
    | .ret v => .cmd (.invoke κ v) K
    | .pre P T => .cmd (.bind T κ) (.cons (.bindPre P) K)
    | .post T P => .cmd (.bind T κ) (.cons (.bindPost P) K)
    | .keep k T hn he => .cmd (.bind T κ) (.cons (.bindKeep k hn he) K)
    | .case T₀ T₁ hn he => .cmd (.bind T₀ κ) (.cons (.bindCaseL T₁ κ hn he) K)
  | .invoke κ v, K =>
    match κ, v with
    | .appArg g, v => .cmd (.ap g v) K
    | .appFun Tx, v => .cmd (.bind Tx (.appArg v)) (.cons .swapIOFrame K)
    | .pairL U, v => .cmd (.bind U (.pairR v)) (.cons .swapIOFrame K)
    | .pairR v₁, v => .ret (Plan.ret (.pair v₁ v rfl rfl)).swapIO K
    | .letUnit N hN ρ, .unit =>
      .cmd (.eval N hN ρ) (.cons (.castPlanFrame (Nat.zero_add _).symm (Nat.zero_add _).symm) K)
    | .letPair N hN ρ, .pair v₁ v₂ hn he =>
      .cmd (.eval N hN (.cons v₁ (.cons v₂ ρ rfl rfl) (by omega) (by omega))) K
    | .letSeq κ η, .seqv L R => .cmd (.bind L κ) (.cons (.letSeqInvokeR R η) K)
    | .await hA, .seqv L R => .cmd (.read L) (.cons (.awaitBindPair hA L R) K)
    | .expose hF, v => .ret (Plan.ret (exposeVal hF v)) K
    | .assocL, .seqv P T => .cmd (.split P) (.cons (.assocLSplit T) K)
    | .assocR, .seqv L P => .cmd (.split P) (.cons (.assocRSplit L) K)
    | .interch, .pair (.seqv L R) (.seqv M N) hn he =>
      .cmd (.bind L (.pairL M)) (.cons (.interchBindR R M N hn he) K)
    | .mux T₀ T₁, .wire _ => .ret (muxPlan T₀ T₁) K
  | .split T, K =>
    match T with
    | .ret (.seqv L R) => .ret (L.cast rfl (mid_eq L R), R.cast (mid_eq L R) rfl) K
    | .pre P T => .cmd (.split T) (.cons (.splitPre P) K)
    | .post T P => .cmd (.split T) (.cons (.splitPost P) K)
    | .keep k T hn he => .cmd (.split T) (.cons (.splitKeep k hn he) K)
    | .case T₀ T₁ hn he => .cmd (.split T₀) (.cons (.splitCaseL T₁ hn he) K)
  | .read T, K =>
    match T with
    | .ret .unit => .ret (Circ.id _) K
    | .ret .bitw => .ret (Circ.id _) K
    | .ret (.wire _) => .ret (Circ.id _) K
    | .ret (.pair v₁ v₂ hn _) => .cmd (.read (.ret v₁)) (.cons (.readPairR v₁ v₂ hn) K)
    | .ret (.seqv L R) => .cmd (.read L) (.cons (.readSeqR L R) K)
    | .ret (.lam t h ρ) =>
      .cmd (.ap (.lam t h ρ) (Val.quote _)) (.cons (.readArrowRead (.lam t h ρ)) K)
    | .ret (.prim g) =>
      .cmd (.ap (.prim g) (Val.quote _)) (.cons (.readArrowRead (.prim g)) K)
    | .ret (.castv a b hn ha hb) =>
      .cmd (.ap (.castv a b hn ha hb) (Val.quote _))
        (.cons (.readArrowRead (.castv a b hn ha hb)) K)
    | .ret (.exposed hF f he) =>
      .cmd (.ap (.exposed hF f he) (Val.quote _)) (.cons (.readArrowRead (.exposed hF f he)) K)
    | .ret (.formal A B) =>
      .cmd (.ap (.formal A B) (Val.quote _)) (.cons (.readArrowRead (.formal A B)) K)
    | .pre P T => .cmd (.read T) (.cons (.readPre P) K)
    | .post T P => .cmd (.read T) (.cons (.readPost P T.inv) K)
    | .keep k T hn _ => .cmd (.read T) (.cons (.readKeep k hn) K)
    | .case T₀ T₁ hn _ => .cmd (.read T₀) (.cons (.readCaseR T₁ hn) K)

/-- Executable deterministic single-step transition (`none` on final states). -/
def step {w : Nat} : CEKState w → Option (CEKState w)
  | .ret _ .nil => none
  | .ret v (.cons f K) => some (stepFrame v f K)
  | .cmd c K => some (stepCmd c K)

/-- Run the CEK machine for at most `fuel` steps. -/
def runFuel {w : Nat} : Nat → CEKState w → CEKState w
  | 0, s => s
  | fuel + 1, s =>
    match s.step with
    | none => s
    | some s' => runFuel fuel s'

end CEKState

/-- Execute the first-order CEK normalizer on `t` with a step budget. -/
def cekNormalizeExec {Γ : Ctx} {A : Ty} (t : Term .q Γ A) (fuel : Nat := defaultFuel) :
    Option (Circ (normWidth t)) :=
  (CEKState.runFuel fuel (cekInit t)).result

/-- Compile a Q-mode derivation using the first-order CEK machine. -/
def cekCompileQ (fuel : Nat) {Γ : Ctx} {a : Ty} (t : Term .q Γ a) : Except String (Compiled Γ a) :=
  match cekNormalizeExec t fuel with
  | none => .error s!"cekCompileQ: the machine did not finish within {fuel} steps"
  | some D => .ok ⟨t.zctx.length, arrange t D, t.zctx_length⟩

end Qif
