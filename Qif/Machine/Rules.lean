import Qif.Machine.Data

/-!
# Commands and rules (`docs/operational-semantics.tex` §4.2, `docs/manual.md` §4)

A **command** is an operation tag with evaluated data arguments: `eval`, `ap` (application (2)),
`bind` (4), `invoke` (a client at a return leaf), `split` (5) and `read` (11).  Quoting is a
pure function (`Val.quote`).  `Cmd.rule c : Prog c.Reply` is the unique matching rule of `c`:
an ordered list of immediate subcalls (`Prog.call`, which may refer to the earlier replies)
followed by an assembly that only builds syntax and performs fixed finite relabellings.

**Clients** (`Client A B d f`) are first-order data: on any `v : V_A(n, r)` a client produces a
plan `T_B(n + d, r + f)` (its extra inputs after the value's, its extra sides after the value's),
uniformly in `r`.

Positional conventions: an application `ap(f, v)` with `f : V_{A⊸B}(n, e)`, `v : V_A(d, r)`
has inputs `d, n` and sides `r, e` (argument first, as when entering a closure body with the
argument in position zero).  `read T : T_A(n, e)` is a list `n + A⁻ → A⁺ + e`.

Nothing in this file inspects a gate, asks for an inverse, or selects a schedule by trial.
-/

namespace Qif

/-- Clients `A → B` with extra inputs `d` and extra sides `f`. -/
inductive Client : Ty → Ty → Nat → Nat → Type where
  /-- Apply a function value to the received argument. -/
  | appArg {A B : Ty} {d f : Nat} (g : Val (.arr A B) d f) : Client A B d f
  /-- Bind the argument plan for the received function. -/
  | appFun {A B : Ty} {d f : Nat} (Tx : Plan A d f) : Client (.arr A B) B d f
  /-- Pairing `T ⊠ U`: bind `U` next to the received left component. -/
  | pairL {A B : Ty} {d f : Nat} (U : Plan B d f) : Client A (.tensor A B) d f
  /-- Pairing: the received value is the right component. -/
  | pairR {A B : Ty} {d f : Nat} (v : Val A d f) : Client B (.tensor A B) d f
  | letUnit {Γ : Ctx} {C : Ty} {d f : Nat} (N : Term .q Γ C) (hN : N.injFree = true)
      (ρ : Env Γ d f) : Client .one C d f
  | letPair {Γ : Ctx} {A B C : Ty} {d f : Nat} (N : Term .q (A :: B :: Γ) C)
      (hN : N.injFree = true) (ρ : Env Γ d f) : Client (.tensor A B) C d f
  /-- Mapping two independent clients over a sequence value (8). -/
  | letSeq {A B C D : Ty} {d₁ f₁ d₂ f₂ : Nat} (K : Client A C d₁ f₁) (H : Client B D d₂ f₂) :
      Client (.seq A B) (.seq C D) (d₁ + d₂) (f₁ + f₂)
  | await {A B : Ty} (hA : A.fo = true) : Client (.seq A B) (.tensor A B) 0 0
  | expose {X A F : Ty} (hF : F.fo = true) : Client (.arr X (.seq A F)) (.seq (.arr X A) F) 0 0
  | assocL {A B C : Ty} : Client (.seq (.seq A B) C) (.seq A (.seq B C)) 0 0
  | assocR {A B C : Ty} : Client (.seq A (.seq B C)) (.seq (.seq A B) C) 0 0
  | interch {A B C D : Ty} :
      Client (.tensor (.seq A C) (.seq B D)) (.seq (.tensor A B) (.tensor C D)) 0 0
  /-- Choice (10): the received guard wire controls the two (pre-evaluated) arm plans. -/
  | mux {A : Ty} {d f : Nat} (T₀ T₁ : Plan A d f) : Client Q (.seq A Q) d f

/-- Commands. -/
inductive Cmd : Type where
  | eval {Γ : Ctx} {A : Ty} {n e : Nat} (t : Term .q Γ A) (h : t.injFree = true) (ρ : Env Γ n e)
  | ap {A B : Ty} {n e d r : Nat} (f : Val (.arr A B) n e) (v : Val A d r)
  | bind {A B : Ty} {n e d f : Nat} (T : Plan A n e) (K : Client A B d f)
  | invoke {A B : Ty} {n e d f : Nat} (K : Client A B d f) (v : Val A n e)
  | split {A B : Ty} {n e : Nat} (T : Plan (.seq A B) n e)
  | read {A : Ty} {n e : Nat} (T : Plan A n e)

/-- The reply type of a command. -/
def Cmd.Reply : Cmd → Type
  | .eval (A := A) (n := n) (e := e) .. => Plan A n e
  | .ap (B := B) (n := n) (e := e) (d := d) (r := r) .. => Plan B (d + n) (r + e)
  | .bind (B := B) (n := n) (e := e) (d := d) (f := f) .. => Plan B (n + d) (e + f)
  | .invoke (B := B) (n := n) (e := e) (d := d) (f := f) .. => Plan B (n + d) (e + f)
  | .split (A := A) (B := B) (n := n) (e := e) .. => Plan A n (mid A n) × Plan B (mid A n) e
  | .read (A := A) (n := n) .. => Circ (n + A.neg)

/-- Rule bodies: subcalls whose replies feed later subcalls, then an assembly. -/
inductive Prog (α : Type) : Type where
  | ret (a : α) : Prog α
  | call (c : Cmd) (k : c.Reply → Prog α) : Prog α

/-- Unfold widths for `omega`. -/
macro "widths" : tactic =>
  `(tactic| (simp only [mid, Ty.pos, Ty.neg, Ty.cnt, ctxCnt, Bool.not_true, Bool.not_false, Q,
      ite_true, ite_false, Bool.false_eq_true] at *; omega))

theorem Bool.and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  simp only [Bool.and_eq_true] at h; exact h.1
theorem Bool.and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  simp only [Bool.and_eq_true] at h; exact h.2

/-! ## Assembly helpers (fixed finite relabellings) -/

/-- Restore the outer order after evaluating under a split environment. -/
def SplitR.wrap {Γ₁ Γ₂ : Ctx} {n e : Nat} {B : Ty} (x : SplitR Γ₁ Γ₂ n e)
    (T : Plan B (x.n₁ + x.n₂) (x.e₁ + x.e₂)) : Plan B n e :=
  .pre x.πi (.post (T.cast x.hn x.he) x.πo)

/-- Exchange the two input blocks and the two side blocks: a plan on `(d, n) / (f, e)` read on
`(n, d) / (e, f)`. -/
def Plan.swapIO {B : Ty} {n d e f : Nat} (T : Plan B (d + n) (f + e)) : Plan B (n + d) (e + f) :=
  .pre (.swap n d rfl) (.post (T.cast (Nat.add_comm _ _) (Nat.add_comm _ _)) (.swap f e (Nat.add_comm _ _)))

/-- `bind(keep_k(T), K) = keep_k(bind(T, K))`, routing the bypass past the client's `d` inputs and
back before its `f` sides. -/
def keepBind {B : Ty} {n' e' n e d f : Nat} (k : Nat) (T : Plan B (n' + d) (e' + f))
    (hn : n' + k = n) (he : e' + k = e) : Plan B (n + d) (e + f) :=
  .pre (.par (.id n') (.swap k d rfl) (by omega))
    (.post (.keep k T (by omega) (by omega)) (.par (.id e') (.swap f k rfl) (by omega)))

/-- `bind(case(T₀, T₁), K) = case(bind(T₀, K), bind(T₁, K))`, routing the guard likewise. -/
def caseBind {B : Ty} {n' e' n e d f : Nat} (T₀ T₁ : Plan B (n' + d) (e' + f))
    (hn : n' + 1 = n) (he : e' + 1 = e) : Plan B (n + d) (e + f) :=
  .pre (.par (.id n') (.swap 1 d rfl) (by omega))
    (.post (.case T₀ T₁ (by omega) (by omega)) (.par (.id e') (.swap f 1 rfl) (by omega)))

/-- A named gate applied to a read argument: run the gate on the ordinary positions, quote the
output, carry the argument's sides by `keep`. -/
def gateApply (g : Gate) {d r : Nat} (v : Val g.ty d r) (D : Circ (d + g.ty.neg)) :
    Plan g.ty (d + 0) (r + 0) :=
  have hv := v.inv
  have hg := Gate.cnt_ty g
  .pre (.seq (D.cast (by omega)) (.par (.gate g rfl) (.id r) (by omega)))
    (.keep r (.ret (Val.quote g.ty)) (by omega) (by omega))

/-- A regrouping applied to a read argument: the identity on the bit string, re-quoted. -/
def castApply {a b : Ty} (h : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true)
    {d r : Nat} (v : Val a d r) (D : Circ (d + a.neg)) : Plan b (d + 0) (r + 0) :=
  have hv := v.inv
  have h₁ : a.pos = b.pos := Ty.cnt_of_norm h true
  have h₂ : a.neg = 0 := Ty.neg_of_fo a (Bool.and_right ha)
  have h₃ : b.neg = 0 := Ty.neg_of_fo b (Bool.and_right hb)
  .pre (D.cast (by omega)) (.keep r (.ret (Val.quote b)) (by omega) (by omega))

/-- Application of the formal closure `quote_{A ⊸ B}` (p. 9): read the argument on `d, A⁻`,
giving `A⁺, r`; return `quote_B` on the reserved `B⁺`, forwarding `A⁺, r` by `keep`; sides in
order `r, A⁺, B⁻`. -/
def formalApply (A B : Ty) {d r : Nat} (v : Val A d r) (D : Circ (d + A.neg)) :
    Plan B (d + (A.neg + B.pos)) (r + (A.pos + B.neg)) :=
  have hv := v.inv
  .pre (.seq (.par D (.id B.pos) (by omega)) (.swap (A.pos + r) B.pos (by omega)))
    (.post (.keep (A.pos + r) (.ret (Val.quote B)) (by omega) (by omega))
      (.seq (.swap B.neg (A.pos + r) (by omega)) (.par (.swap A.pos r rfl) (.id B.neg) (by omega))))

/-- Application of an exposed closure (p. 7): `post(L, π ∘ read_F(R))` where
`(L, R) = split(ap(f, v))`. -/
def exposeApply {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true) (f : Val (.arr X (.seq A F)) n e')
    (he : e' + F.pos = e) (v : Val X d r)
    (L : Plan A (d + n) (mid A (d + n))) (D : Circ (mid A (d + n) + F.neg)) :
    Plan A (d + n) (r + e) :=
  have hf := f.inv
  have hv := v.inv
  have h₀ := Ty.neg_of_fo F hF
  have hm : mid A (d + n) = r + e := by widths
  .post (L.cast rfl hm) (.seq (D.cast (by omega)) (.swap F.pos (r + e') (by omega)))

/-- Read the pair of two read components. -/
def pairRead {A B : Ty} {n₁ e₁ n₂ e₂ n : Nat} (v₁ : Val A n₁ e₁) (v₂ : Val B n₂ e₂)
    (hn : n₁ + n₂ = n) (D₁ : Circ (n₁ + A.neg)) (D₂ : Circ (n₂ + B.neg)) :
    Circ (n + (A.neg + B.neg)) :=
  have h₁ := v₁.inv
  have h₂ := v₂.inv
  .seq (.par (.id n₁) (.par (.swap n₂ A.neg rfl) (.id B.neg) rfl) (by omega))
    (.seq (.par D₁ D₂ (by omega))
      (.par (.id A.pos) (.par (.swap e₁ B.pos rfl) (.id e₂) rfl) (by omega)))

/-- Read a sequence value: `read_A(L)` on `n, A⁻`, retain `A⁺`, then `read_B(R)` on `m, B⁻`. -/
def seqRead {A B : Ty} {n m : Nat} (L : Plan A n m) (DL : Circ (n + A.neg))
    (DR : Circ (m + B.neg)) : Circ (n + (A.neg + B.neg)) :=
  have h := L.inv
  .seq (.par DL (.id B.neg) (by omega)) (.par (.id A.pos) DR (by omega))

/-- Read a function value through `read_B(ap(f, quote_A))` and the boundary permutation from
`n, A⁺, B⁻` to `A⁻, B⁺, e`. -/
def arrowRead {A B : Ty} {n e : Nat} (f : Val (.arr A B) n e)
    (D : Circ (A.pos + n + B.neg)) : Circ (n + (A.pos + B.neg)) :=
  have h := f.inv
  .seq (.par (.swap n A.pos rfl) (.id B.neg) (by omega))
    (.seq (D.cast (by omega)) (.par (.swap B.pos A.neg rfl) (.id e) (by widths)))

/-- `[keep_u(bind(L, K)) | keep_f(bind(R, H))]` (8). -/
def letSeqVal {C D : Ty} {n m e d₁ f₁ d₂ f₂ : Nat} (TL : Plan C (n + d₁) (m + f₁))
    (TR : Plan D (m + d₂) (e + f₂)) : Val (.seq C D) (n + (d₁ + d₂)) (e + (f₁ + f₂)) :=
  .seqv (.post (.keep d₂ TL (by omega) rfl) (.par (.id m) (.swap f₁ d₂ rfl) (by omega)))
    (.post (.keep f₁ TR (by omega) (by omega)) (.par (.id e) (.swap f₂ f₁ rfl) (by omega)))

/-- Await: prefix `read_A(L)` to `ret(quote_A) ⊠ R`. -/
def awaitPlan {A B : Ty} {n m e : Nat} (hA : A.fo = true) (L : Plan A n m)
    (D : Circ (n + A.neg)) (T : Plan (.tensor A B) (m + A.pos) (e + A.neg)) :
    Plan (.tensor A B) (n + 0) (e + 0) :=
  have hL := L.inv
  have h₀ := Ty.neg_of_fo A hA
  .pre (.seq (D.cast (by omega)) (.swap A.pos m (by omega))) (T.cast (by omega) (by omega))

/-- Expose (9): `[ret(h_f) | J]` with `J` quoting `F` from the last `b` middle wires and
carrying the first `e` as sides. -/
def exposeVal {X A F : Ty} {n e : Nat} (hF : F.fo = true) (f : Val (.arr X (.seq A F)) n e) :
    Val (.seq (.arr X A) F) n e :=
  have h₀ := Ty.neg_of_fo F hF
  .seqv (.ret (.exposed hF f rfl))
    (.pre (.swap e F.pos rfl) (.keep e (.ret (Val.quote F)) (Nat.add_comm _ _) (by omega)))

/-- Choice (10): `[case(T₀, T₁) | J_Q]`, the guard last on the left stage and on the middle. -/
def muxPlan {A : Ty} {d f : Nat} (T₀ T₁ : Plan A d f) : Plan (.seq A Q) (1 + d) (0 + f) :=
  .pre (.swap 1 d rfl)
    (.ret (.seqv (.case T₀ T₁ (Nat.add_comm d 1) rfl)
      (.pre (.swap f 1 rfl) (.keep f (.ret (Val.quote Q)) (Nat.add_comm 1 f) rfl))))

/-! ## The rules -/

/-- Evaluation (p. 8): a deterministic recursion on the source. -/
def evalRule {Γ : Ctx} {A : Ty} {n e : Nat} (t : Term .q Γ A) (h : t.injFree = true)
    (ρ : Env Γ n e) : Prog (Plan A n e) :=
  match t, h, ρ with
  | .var _ _, _, .cons v .nil hn he => .ret ((Plan.ret v).cast (by omega) (by omega))
  | .unit, _, .nil => .ret (.ret .unit)
  | .exch E t, h, ρ =>
    let x := Env.exch E ρ
    .call (.eval t h x.ρ) fun T => .ret (.pre x.πi (.post T x.πo))
  | .lam t, h, ρ => .ret (.ret (.lam t h ρ))
  | .app s f a, h, ρ =>
    let x := Env.split s ρ
    .call (.eval f (Bool.and_left h) x.ρ₁) fun Tf =>
    .call (.eval a (Bool.and_right h) x.ρ₂) fun Ta =>
    .call (.bind Tf (.appFun Ta)) fun T => .ret (x.wrap T)
  | .pair s t u, h, ρ =>
    let x := Env.split s ρ
    .call (.eval t (Bool.and_left h) x.ρ₁) fun Tt =>
    .call (.eval u (Bool.and_right h) x.ρ₂) fun Tu =>
    .call (.bind Tt (.pairL Tu)) fun T => .ret (x.wrap T)
  | .letUnit s t u, h, ρ =>
    let x := Env.split s ρ
    .call (.eval t (Bool.and_left h) x.ρ₁) fun Tt =>
    .call (.bind Tt (.letUnit u (Bool.and_right h) x.ρ₂)) fun T => .ret (x.wrap T)
  | .letPair s M N, h, ρ =>
    let x := Env.split s ρ
    .call (.eval M (Bool.and_left h) x.ρ₁) fun TM =>
    .call (.bind TM (.letPair N (Bool.and_right h) x.ρ₂)) fun T => .ret (x.wrap T)
  | .gate g, _, .nil => .ret (.ret (.prim g))
  | .inj .., h, _ => absurd h (by simp [Term.injFree])
  | .cast a b hn ha hb, _, .nil => .ret (.ret (.castv a b hn ha hb))
  | .seq s t u, h, ρ =>
    let x := Env.split s ρ
    .call (.eval t (Bool.and_left h) x.ρ₁) fun T =>
    .call (.eval u (Bool.and_right h) x.ρ₂) fun U =>
    .ret (x.wrap (.ret (seqIntro T U)))
  | .letSeq s s' M N₁ N₂, h, ρ =>
    let x := Env.split s ρ
    let y := Env.split s' x.ρ₂
    .call (.eval M (Bool.and_left (Bool.and_left h)) x.ρ₁) fun TM =>
    .call (.bind TM (.letSeq (.appArg (.lam N₁ (Bool.and_right (Bool.and_left h)) y.ρ₁))
        (.appArg (.lam N₂ (Bool.and_right h) y.ρ₂)))) fun T =>
    .ret (x.wrap (.pre (.par (.id _) y.πi rfl)
      (.post (T.cast (by rw [y.hn]) (by rw [y.he])) (.par (.id _) y.πo rfl))))
  | .awaitQ hA t, h, ρ =>
    .call (.eval t h ρ) fun T => .call (.bind T (.await hA)) fun T' => .ret T'
  | .expose hF t, h, ρ =>
    .call (.eval t h ρ) fun T => .call (.bind T (.expose hF)) fun T' => .ret T'
  | .assocL t, h, ρ =>
    .call (.eval t h ρ) fun T => .call (.bind T .assocL) fun T' => .ret T'
  | .assocR t, h, ρ =>
    .call (.eval t h ρ) fun T => .call (.bind T .assocR) fun T' => .ret T'
  | .interch t, h, ρ =>
    .call (.eval t h ρ) fun T => .call (.bind T .interch) fun T' => .ret T'
  | .mux s c t₀ t₁, h, ρ =>
    let x := Env.split s ρ
    .call (.eval c (Bool.and_left (Bool.and_left h)) x.ρ₁) fun Tc =>
    .call (.eval t₀ (Bool.and_right (Bool.and_left h)) x.ρ₂) fun T₀ =>
    .call (.eval t₁ (Bool.and_right h) x.ρ₂) fun T₁ =>
    .call (.bind Tc (.mux T₀ T₁)) fun T => .ret (x.wrap T)

/-- Application (2) of the five kinds of code. -/
def apRule {A B : Ty} {n e d r : Nat} (f : Val (.arr A B) n e) (v : Val A d r) :
    Prog (Plan B (d + n) (r + e)) :=
  match f, v with
  | .lam t h ρ, v => .call (.eval t h (.cons v ρ rfl rfl)) fun T => .ret T
  | .prim g, v => .call (.read (.ret v)) fun D => .ret (gateApply g v D)
  | .castv _ _ hn ha hb, v => .call (.read (.ret v)) fun D => .ret (castApply hn ha hb v D)
  | .exposed hF f he, v =>
    .call (.ap f v) fun P =>
    .call (.split P) fun LR =>
    .call (.read LR.2) fun D => .ret (exposeApply hF f he v LR.1 D)
  | .formal A B, v => .call (.read (.ret v)) fun D => .ret (formalApply A B v D)

/-- Binding (4): structural on the plan; the client is invoked at return leaves. -/
def bindRule {A B : Ty} {n e d f : Nat} (T : Plan A n e) (K : Client A B d f) :
    Prog (Plan B (n + d) (e + f)) :=
  match T with
  | .ret v => .call (.invoke K v) fun T' => .ret T'
  | .pre P T => .call (.bind T K) fun T' => .ret (.pre (.par P (.id d) rfl) T')
  | .post T P => .call (.bind T K) fun T' => .ret (.post T' (.par P (.id f) rfl))
  | .keep k T hn he => .call (.bind T K) fun T' => .ret (keepBind k T' hn he)
  | .case T₀ T₁ hn he =>
    .call (.bind T₀ K) fun T₀' => .call (.bind T₁ K) fun T₁' => .ret (caseBind T₀' T₁' hn he)

/-- Clients at a return leaf. -/
def invokeRule {A B : Ty} {n e d f : Nat} (K : Client A B d f) (v : Val A n e) :
    Prog (Plan B (n + d) (e + f)) :=
  match K, v with
  | .appArg g, v => .call (.ap g v) fun T => .ret T
  | .appFun Tx, v => .call (.bind Tx (.appArg v)) fun T => .ret T.swapIO
  | .pairL U, v => .call (.bind U (.pairR v)) fun T => .ret T.swapIO
  | .pairR v₁, v => .ret (Plan.ret (.pair v₁ v rfl rfl)).swapIO
  | .letUnit N hN ρ, .unit =>
    .call (.eval N hN ρ) fun T => .ret (T.cast (Nat.zero_add _).symm (Nat.zero_add _).symm)
  | .letPair N hN ρ, .pair v₁ v₂ hn he =>
    .call (.eval N hN (.cons v₁ (.cons v₂ ρ rfl rfl) (by omega) (by omega))) fun T => .ret T
  | .letSeq K H, .seqv L R =>
    .call (.bind L K) fun TL => .call (.bind R H) fun TR => .ret (.ret (letSeqVal TL TR))
  | .await hA, .seqv L R =>
    .call (.read L) fun D =>
    .call (.bind R (.pairR (Val.quote _))) fun T => .ret (awaitPlan hA L D T)
  | .expose hF, v => .ret (.ret (exposeVal hF v))
  | .assocL, .seqv P T =>
    .call (.split P) fun LR => .ret (.ret (.seqv LR.1 (.ret (.seqv LR.2 T))))
  | .assocR, .seqv L P =>
    .call (.split P) fun RT => .ret (.ret (.seqv (.ret (.seqv L RT.1)) RT.2))
  | .interch, .pair (.seqv L R) (.seqv M N) hn he =>
    .call (.bind L (.pairL M)) fun LM =>
    .call (.bind R (.pairL N)) fun RN => .ret (.ret (.seqv (LM.cast hn rfl) (RN.cast rfl he)))
  | .mux T₀ T₁, .wire _ => .ret (muxPlan T₀ T₁)

/-- Splitting (5): structural on the plan. -/
def splitRule {A B : Ty} {n e : Nat} (T : Plan (.seq A B) n e) :
    Prog (Plan A n (mid A n) × Plan B (mid A n) e) :=
  match T with
  | .ret (.seqv L R) => .ret (L.cast rfl (mid_eq L R), R.cast (mid_eq L R) rfl)
  | .pre P T => .call (.split T) fun LR => .ret (.pre P LR.1, LR.2)
  | .post T P => .call (.split T) fun LR => .ret (LR.1, .post LR.2 P)
  | .keep k T hn he =>
    have hs := T.seqOk rfl
    .call (.split T) fun LR =>
      .ret (.keep k LR.1 hn (by widths), .keep k LR.2 (by widths) he)
  | .case T₀ T₁ hn he =>
    have hs := T₀.seqOk rfl
    .call (.split T₀) fun LR₀ => .call (.split T₁) fun LR₁ =>
      .ret (.case LR₀.1 LR₁.1 hn (by widths), .case LR₀.2 LR₁.2 (by widths) he)

/-- Reading a return leaf (p. 9). -/
def readRet {A : Ty} {n e : Nat} (v : Val A n e) : Prog (Circ (n + A.neg)) :=
  match v with
  | .unit => .ret (.id _)
  | .bitw => .ret (.id _)
  | .wire _ => .ret (.id _)
  | .pair v₁ v₂ hn _ =>
    .call (.read (.ret v₁)) fun D₁ => .call (.read (.ret v₂)) fun D₂ =>
      .ret (pairRead v₁ v₂ hn D₁ D₂)
  | .seqv L R => .call (.read L) fun DL => .call (.read R) fun DR => .ret (seqRead L DL DR)
  | .lam t h ρ =>
    .call (.ap (.lam t h ρ) (Val.quote _)) fun P => .call (.read P) fun D =>
      .ret (arrowRead (.lam t h ρ) D)
  | .prim g =>
    .call (.ap (.prim g) (Val.quote _)) fun P => .call (.read P) fun D => .ret (arrowRead (.prim g) D)
  | .castv a b hn ha hb =>
    .call (.ap (.castv a b hn ha hb) (Val.quote _)) fun P => .call (.read P) fun D =>
      .ret (arrowRead (.castv a b hn ha hb) D)
  | .exposed hF f he =>
    .call (.ap (.exposed hF f he) (Val.quote _)) fun P => .call (.read P) fun D =>
      .ret (arrowRead (.exposed hF f he) D)
  | .formal A B =>
    .call (.ap (.formal A B) (Val.quote _)) fun P => .call (.read P) fun D =>
      .ret (arrowRead (.formal A B) D)

/-- Readback (11): a first-order list `n + A⁻ → A⁺ + e`. -/
def readRule {A : Ty} {n e : Nat} (T : Plan A n e) : Prog (Circ (n + A.neg)) :=
  match T with
  | .ret v => readRet v
  | .pre P T => .call (.read T) fun D => .ret (.seq (.par P (.id A.neg) rfl) D)
  | .post T P =>
    have h := T.inv
    .call (.read T) fun D => .ret (.seq D (.par (.id A.pos) P (by omega)))
  | .keep (n := n') k T hn _ =>
    .call (.read T) fun D =>
      .ret (.seq (.par (.id n') (.swap k A.neg rfl) (by omega)) (.par D (.id k) (by omega)))
  | .case (n := n') T₀ T₁ hn _ =>
    .call (.read T₀) fun D₀ => .call (.read T₁) fun D₁ =>
      .ret (.seq (.par (.id n') (.swap 1 A.neg rfl) (by omega)) (.ctrl D₀ D₁ (by omega)))

/-- **The rule of a command.** -/
def Cmd.rule : (c : Cmd) → Prog c.Reply
  | .eval t h ρ => evalRule t h ρ
  | .ap f v => apRule f v
  | .bind T K => bindRule T K
  | .invoke K v => invokeRule K v
  | .split T => splitRule T
  | .read T => readRule T

end Qif
