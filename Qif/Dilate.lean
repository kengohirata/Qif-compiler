import Qif.Circuit.Ports

/-!
# Syntactic dilation (QC-QC arXiv paper; `docs/architecture-plan.md` §8.3)

`dilate : Term .c Γ a → Dilated Γ a` turns a C-mode derivation into a pure Q-mode derivation

`Γ♯, α₁ … α_nIn : 2, ζ₁ … ζ_nOut : 2 ⊸ I ⊢_Q M♯ : a♯`

where `♯` replaces `Bool` by a qubit, every `α` is an environment input prepared in `|1⟩` and
every `ζ` is an environment sink (a physical output wire, traced at the end; never checked for
cleanliness).  Freshness is positional: each premise's environment block is a new block of
positions, concatenated left to right in premise order (all `α`s first, then all `ζ`s), and no
counter is needed.  Consequences:

* each `glob` instantiation gets fresh positions (its own block);
* a bound linear variable that is used in both arms of a `mux` refers to the *same* positions in
  both arms (substitution never renumbers, see `Qif/Simplify.lean`).

Rules:
* `meas = λu. let v ⊗ e = CX (u ⊗ α) in (ζ e ; v)`: the original wire is the `Bool`, the copy
  (complemented, since `α = |1⟩`) goes to a fresh sink.
* `bconst true`, `ket true` ↦ `α`; `bconst false`, `ket false` ↦ `X α`.
* `cif b M₀ M₁` (first-order result) ↦ `let a ⊗ c = awaitQ (mux b♯ M₀' M₁') in (ζ_D c ; a)`.
  Both arms receive the same context: the union of both arms' environments plus a block of
  `z = max (n₁ - m₁) (n₀ - m₀)` balancing sinks.  Arm `b` routes the other arm's `α`s into the
  other arm's sinks and the balancing sinks (in order) and fills the remaining sinks with the
  constant `|0⟩ = inj 0 1 (cast ())` (needed only when the arms are unbalanced).  The control
  goes to a fresh sink `ζ_D` (the last one), so no interference between the arms survives.
-/

namespace Qif

/-- `nIn` environment inputs, then `nOut` environment sinks. -/
abbrev env (nIn nOut : Nat) : Ctx := List.replicate nIn Q ++ List.replicate nOut sink

/-- The result of dilation. Canonical context order: program variables, `α`s, `ζ`s. -/
structure Dilated (Γ : Ctx) (a : Ty) where
  nIn : Nat
  nOut : Nat
  body : Term .q (Γ.map Ty.eraseBit ++ env nIn nOut) a.eraseBit

theorem replicate_add' (a : Ty) : (n m : Nat) →
    List.replicate (n + m) a = List.replicate n a ++ List.replicate m a
  | 0, m => by simp
  | n + 1, m => by
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, replicate_add' a n m]; rfl

namespace Dilate

/-- `n` copies of a type. -/
abbrev rep (n : Nat) (a : Ty) : Ctx := List.replicate n a

/-- Normalise context equalities built from blocks of replicated types. -/
macro "ctxs" : tactic =>
  `(tactic| simp [env, rep, List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
    replicate_add', List.append_assoc, -List.replicate_append_replicate])

/-- Split an environment between two premises (first premise's wires first in each kind). -/
def envSplit (n₁ m₁ n₂ m₂ : Nat) : Split (env (n₁ + n₂) (m₁ + m₂)) (env n₁ m₁) (env n₂ m₂) :=
  (Split.blocks [(rep n₁ Q, true), (rep n₂ Q, false), (rep m₁ sink, true), (rep m₂ sink, false)]).cast
    (by ctxs) (by ctxs) (by ctxs)

/-- Context split for a binary rule. -/
def ctxSplit (s : Split Γ Γ₁ Γ₂) (n₁ m₁ n₂ m₂ : Nat) :
    Split (Γ.map Ty.eraseBit ++ env (n₁ + n₂) (m₁ + m₂)) (Γ₁.map Ty.eraseBit ++ env n₁ m₁)
      (Γ₂.map Ty.eraseBit ++ env n₂ m₂) :=
  Split.append (s.map Ty.eraseBit) (envSplit n₁ m₁ n₂ m₂)

/-- The constant `|0⟩ = inj 0 1 (cast ())` (pure, no environment): the empty register
zero-extended by one qubit. -/
def zeroQ : Term .q [] Q :=
  .app' (.inj' 0 1) (.app' (.cast' .one (.qreg 0)) .unit)

/-- `ζ e : I` for a sink `ζ` and a qubit `e` (context order `e, ζ`). -/
def sinkApp : Term .q [Q, sink] .one :=
  .app (.right (.left .nil)) (.var sink rfl) (.var Q rfl)

/-- Fill `k` sinks with `|0⟩`. -/
def fill : (k : Nat) → Term .q (List.replicate k sink) .one
  | 0 => .unit
  | k + 1 =>
    .letUnit (.left (Split.allRight _)) (.app (.left .nil) (.var sink rfl) zeroQ) (fill k)

/-- Route `n` qubits into the first `n` of `k ≥ n` sinks and fill the rest with `|0⟩`. -/
def drain : (n k : Nat) → n ≤ k → Term .q (env n k) .one
  | 0, k, _ => fill k
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h =>
    .letUnit (.left (Split.append (Split.allRight (List.replicate n Q))
        (.left (Split.allRight (List.replicate k sink)))))
      sinkApp (drain n k (by omega))

/-- Discard the control of an awaited `mux`: `(a, c, ζ_D) ↦ (ζ_D c ; a)`. -/
def discardCtrl (a : Ty) (h : a.quantum = true) : Term .q (a :: Q :: [sink]) a :=
  .letUnit (.right (.left (.left .nil))) sinkApp (.var a h)

/-- Classical `if` (QC-QC arXiv paper), with the global padding described in the module doc. -/
def cifBody {Γ Γ₀ Δ : Ctx} {a : Ty} (hfo : a.fo = true) (s : Split Γ Γ₀ Δ) {nc mc n₀ m₀ n₁ m₁ : Nat}
    (dc : Term .q (Γ₀.map Ty.eraseBit ++ env nc mc) Q)
    (d₀ : Term .q (Δ.map Ty.eraseBit ++ env n₀ m₀) a.eraseBit)
    (d₁ : Term .q (Δ.map Ty.eraseBit ++ env n₁ m₁) a.eraseBit) :
    Term .q (Γ.map Ty.eraseBit ++
      env (nc + (n₀ + n₁)) (mc + (m₀ + m₁ + max (n₁ - m₁) (n₀ - m₀)) + 1)) a.eraseBit :=
  let z := max (n₁ - m₁) (n₀ - m₀)
  let Δ' := Δ.map Ty.eraseBit
  -- arm 0: own environment (α₀, ζ₀); routes α₁ into ζ₁ ++ ζB.
  let p₀ : Term .q (rep n₁ Q ++ (rep m₁ sink ++ rep z sink)) .one :=
    (drain n₁ (m₁ + z) (by omega)).castCtx (by ctxs)
  let s₀ : Split (Δ' ++ env (n₀ + n₁) (m₀ + m₁ + z))
      (rep n₁ Q ++ (rep m₁ sink ++ rep z sink)) (Δ' ++ env n₀ m₀) :=
    (Split.blocks [(Δ', false), (rep n₀ Q, false), (rep n₁ Q, true), (rep m₀ sink, false),
      (rep m₁ sink, true), (rep z sink, true)]).cast (by ctxs) (by ctxs) (by ctxs)
  let arm₀ := Term.letUnit s₀ p₀ d₀
  -- arm 1: own environment (α₁, ζ₁); routes α₀ into ζ₀ ++ ζB.
  let p₁ : Term .q (rep n₀ Q ++ (rep m₀ sink ++ rep z sink)) .one :=
    (drain n₀ (m₀ + z) (by omega)).castCtx (by ctxs)
  let s₁ : Split (Δ' ++ env (n₀ + n₁) (m₀ + m₁ + z))
      (rep n₀ Q ++ (rep m₀ sink ++ rep z sink)) (Δ' ++ env n₁ m₁) :=
    (Split.blocks [(Δ', false), (rep n₀ Q, true), (rep n₁ Q, false), (rep m₀ sink, true),
      (rep m₁ sink, false), (rep z sink, true)]).cast (by ctxs) (by ctxs) (by ctxs)
  let arm₁ := Term.letUnit s₁ p₁ d₁
  -- the mux: control environment and arm environment interleaved kindwise
  let eMux : Split (rep nc Q ++ rep (n₀ + n₁) Q ++ rep mc sink ++ rep (m₀ + m₁ + z) sink)
      (env nc mc) (env (n₀ + n₁) (m₀ + m₁ + z)) :=
    (Split.blocks [(rep nc Q, true), (rep (n₀ + n₁) Q, false), (rep mc sink, true),
      (rep (m₀ + m₁ + z) sink, false)]).cast (by ctxs) (by ctxs) (by ctxs)
  let sMux := Split.append (s.map Ty.eraseBit) eMux
  let m := Term.awaitQ ((Ty.fo_eraseBit a).trans hfo) (.mux sMux dc arm₀ arm₁)
  -- discard the control into the last sink
  let eTop : Split (env (nc + (n₀ + n₁)) (mc + (m₀ + m₁ + z) + 1))
      (rep nc Q ++ rep (n₀ + n₁) Q ++ rep mc sink ++ rep (m₀ + m₁ + z) sink) [sink] :=
    (Split.blocks [(rep nc Q, true), (rep (n₀ + n₁) Q, true), (rep mc sink, true),
      (rep (m₀ + m₁ + z) sink, true), ([sink], false)]).cast (by ctxs) (by ctxs) (by ctxs)
  .letPair (Split.append (Split.allLeft _) eTop) m
    (discardCtrl a.eraseBit (Ty.quantum_eraseBit a))

/-- `meas`: `λu. let v ⊗ e = CX (u ⊗ α) in (ζ e ; v)`. -/
def measBody : Term .q [Q, sink] (.arr Q Q) :=
  .lam (.letPair (.left (.left (.right .nil)))
    (.app' (.gate .cx) (.pair' (.var Q rfl) (.var Q rfl)))
    (.letUnit (.right (.left (.left .nil))) sinkApp (.var Q rfl)))

/-- A basis state from one environment input `α = |1⟩`. -/
def ketBody (b : Bool) : Term .q [Q] Q :=
  if b then .var Q rfl else .app (.right .nil) (.gate .x) (.var Q rfl)

/-- The state types a loop slot can regroup into a register: `X♯` normalises to `qreg |X♯|`
(no `◁`, no `⊸`).  Every type built from `I`, `Bool`, `qreg k` and `⊗` qualifies. -/
def slotShape (X : Ty) : Prop := X.eraseBit.norm = .qreg X.eraseBit.pos ∧ X.eraseBit.qfo = true

instance (X : Ty) : Decidable (slotShape X) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The opaque slot** `V_i : X♯ ⊸ X♯` of a loop instance (`docs/while-progress.tex` p. 4):
the gate symbol `call i w` on the `w = |X♯|` qubits of the state, between the register
regroupings `X♯ ≅ qreg w`.  For a state type outside `slotShape` (one containing `◁`) the slot
is the identity; the `while` compiler rejects such states before it gets here. -/
def slotQ (i : Nat) (X : Ty) : Term .q [] (.arr X.eraseBit X.eraseBit) :=
  if h : slotShape X then
    .lam (.app' (.cast (.qreg X.eraseBit.pos) X.eraseBit h.1.symm rfl h.2)
      (.app' (.gate (.call i X.eraseBit.pos))
        (.app' (.cast X.eraseBit (.qreg X.eraseBit.pos) h.1 h.2 rfl)
          (.var X.eraseBit (Ty.quantum_eraseBit X)))))
  else .lam (.var X.eraseBit (Ty.quantum_eraseBit X))

end Dilate

open Dilate in
/-- Syntactic dilation, structurally recursive (kernel-evaluable); the mode equation rules out
the Q-only rules. -/
def dilateM : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → m = .c → Dilated Γ a
  | _, _, _, .var a _, rfl => ⟨0, 0, .var a.eraseBit (Ty.quantum_eraseBit a)⟩
  | _, _, _, .unit, rfl => ⟨0, 0, .unit⟩
  | _, _, _, .exch e t, rfl =>
    let d := dilateM t rfl
    ⟨d.nIn, d.nOut, .exch ((e.map Ty.eraseBit).appendRight _) d.body⟩
  | _, _, _, .lam t, rfl => let d := dilateM t rfl; ⟨d.nIn, d.nOut, .lam d.body⟩
  | _, _, _, .app s f x, rfl =>
    let d₁ := dilateM f rfl; let d₂ := dilateM x rfl
    ⟨d₁.nIn + d₂.nIn, d₁.nOut + d₂.nOut, .app (ctxSplit s _ _ _ _) d₁.body d₂.body⟩
  | _, _, _, .pair s f x, rfl =>
    let d₁ := dilateM f rfl; let d₂ := dilateM x rfl
    ⟨d₁.nIn + d₂.nIn, d₁.nOut + d₂.nOut, .pair (ctxSplit s _ _ _ _) d₁.body d₂.body⟩
  | _, _, _, .letUnit s f x, rfl =>
    let d₁ := dilateM f rfl; let d₂ := dilateM x rfl
    ⟨d₁.nIn + d₂.nIn, d₁.nOut + d₂.nOut, .letUnit (ctxSplit s _ _ _ _) d₁.body d₂.body⟩
  | _, _, _, .letPair s f x, rfl =>
    let d₁ := dilateM f rfl; let d₂ := dilateM x rfl
    ⟨d₁.nIn + d₂.nIn, d₁.nOut + d₂.nOut, .letPair (ctxSplit s _ _ _ _) d₁.body d₂.body⟩
  | _, _, _, .embed (Γ := Γ) (a := a) hΓ ha t, rfl =>
    ⟨0, 0, (Ty.eraseBit_of_quantum a ha).symm ▸
      t.castCtx (by rw [Ctx.map_eraseBit_of_all Γ hΓ]; simp)⟩
  | _, _, _, .meas, rfl => ⟨1, 1, measBody⟩
  | _, _, _, .bconst b, rfl => ⟨1, 0, ketBody b⟩
  | _, _, _, .ket b, rfl => ⟨1, 0, ketBody b⟩
  | _, _, _, .glob _ body, rfl => dilateM body rfl
  | _, _, _, .cif hfo s c t e, rfl =>
    let dc := dilateM c rfl; let d₀ := dilateM t rfl; let d₁ := dilateM e rfl
    ⟨_, _, cifBody hfo s dc.body d₀.body d₁.body⟩
  | _, _, _, .cwhile (X := X) i _ _, rfl => ⟨0, 0, slotQ i X⟩

/-- Syntactic dilation (total). -/
def dilate {Γ : Ctx} {a : Ty} (t : Term .c Γ a) : Dilated Γ a := dilateM t rfl

end Qif
