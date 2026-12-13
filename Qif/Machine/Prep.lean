import Qif.Circuit.Ports

/-!
# The preparation pass (`docs/manual.md` §4, `Term.prep`)

At a judgement `Γ ⊢ t : A` put `p = w(A) - w(Γ)`.  An injection `inj k K` adjoining `r = K - k`
zeros contributes `r`; disjoint premises add the counts; a choice adds the guard count to one
arm count (both arms have the same count, by their identical judgements).  `Term.prep` threads
`p` fresh qubit variables `t.zctx` (in this order, sharing the arm block between alternatives)
and replaces every injection by a closure adjoining its assigned variables:

`inj k K  ↦  λx. cast(z₁ ⊗ (z₂ ⊗ ⋯ ⊗ (z_r ⊗ x)))`.

The result is injection-free (`Term.injFree_prep`), and every injection-free derivation is
*balanced*, `w(Γ) = w(A)` (`Term.balanced`), which is what the machine's width invariant needs.
Its meaning on initialised (`|0⟩`) extra inputs is the original one
(`Qif.sem_prep`, `QifProof/Machine/PrepSem.lean`).
-/

namespace Qif

/-! ## Injection-freeness -/

/-- No `inj` occurs. -/
def Term.injFree : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → Bool
  | _, _, _, .inj .. => false
  | _, _, _, .var .. | _, _, _, .unit | _, _, _, .gate _ | _, _, _, .cast .. | _, _, _, .meas
  | _, _, _, .bconst _ | _, _, _, .ket _ => true
  | _, _, _, .exch _ t | _, _, _, .lam t | _, _, _, .awaitQ _ t | _, _, _, .expose _ t
  | _, _, _, .assocL t | _, _, _, .assocR t | _, _, _, .interch t | _, _, _, .embed _ _ t
  | _, _, _, .glob _ t | _, _, _, .cwhile _ _ t => t.injFree
  | _, _, _, .app _ t u | _, _, _, .pair _ t u | _, _, _, .letUnit _ t u
  | _, _, _, .letPair _ t u | _, _, _, .seq _ t u => t.injFree && u.injFree
  | _, _, _, .letSeq _ _ t u v | _, _, _, .mux _ t u v | _, _, _, .cif _ _ t u v =>
    t.injFree && u.injFree && v.injFree

/-! ## Counting lemmas -/

theorem Split.cnt (s : Bool) : {Γ Γ₁ Γ₂ : Ctx} → Split Γ Γ₁ Γ₂ →
    ctxCnt s Γ = ctxCnt s Γ₁ + ctxCnt s Γ₂
  | _, _, _, .nil => rfl
  | _, _, _, .left t => by simp only [ctxCnt, Split.cnt s t]; omega
  | _, _, _, .right t => by simp only [ctxCnt, Split.cnt s t]; omega

theorem Exchange.cnt (s : Bool) : {Γ Δ : Ctx} → Exchange Γ Δ → ctxCnt s Γ = ctxCnt s Δ
  | _, _, .refl => rfl
  | _, _, .swap => by simp only [ctxCnt]; omega
  | _, _, .keep e => by simp only [ctxCnt, Exchange.cnt s e]
  | _, _, .comp e₁ e₂ => (Exchange.cnt s e₁).trans (Exchange.cnt s e₂)

/-- Unfold the port counts of composite types and contexts. -/
macro "cnt_simp" : tactic =>
  `(tactic| simp only [Ty.pos, Ty.neg, Ty.cnt, ctxCnt, Bool.not_true, Bool.not_false,
    Q, ite_true, ite_false, Bool.false_eq_true] at *)

/-- Port counts of a gate's type. -/
theorem Gate.cnt_ty' (g : Gate) : g.ty.cnt true = g.arity ∧ g.ty.cnt false = 0 := Gate.cnt_ty g

/-- **Balance.**  Every injection-free pure derivation has `w(Γ) = w(A)`, in the form
`Γ⁺ + A⁻ = Γ⁻ + A⁺`. -/
theorem Term.balanced : {Γ : Ctx} → {A : Ty} → (t : Term .q Γ A) → t.injFree = true →
    ctxCnt true Γ + A.neg = ctxCnt false Γ + A.pos
  | _, _, .var a _, _ => by cnt_simp; omega
  | _, _, .unit, _ => rfl
  | _, _, .exch e t, h => by
    rw [← Exchange.cnt true e, ← Exchange.cnt false e]; exact balanced t h
  | _, _, .lam t, h => by have := balanced t h; cnt_simp; omega
  | _, _, .app s f x, h => by
    simp only [injFree, Bool.and_eq_true] at h
    have h₁ := balanced f h.1; have h₂ := balanced x h.2
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    cnt_simp; omega
  | _, _, .pair s t u, h => by
    simp only [injFree, Bool.and_eq_true] at h
    have h₁ := balanced t h.1; have h₂ := balanced u h.2
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    cnt_simp; omega
  | _, _, .letUnit s t u, h => by
    simp only [injFree, Bool.and_eq_true] at h
    have h₁ := balanced t h.1; have h₂ := balanced u h.2
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    cnt_simp; omega
  | _, _, .letPair s t u, h => by
    simp only [injFree, Bool.and_eq_true] at h
    have h₁ := balanced t h.1; have h₂ := balanced u h.2
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    cnt_simp; omega
  | _, _, .gate g, _ => by cnt_simp; omega
  | _, _, .inj .., h => by simp [injFree] at h
  | _, _, .cast a b hn _ _, _ => by
    have h₁ := Ty.cnt_of_norm hn true; have h₂ := Ty.cnt_of_norm hn false
    cnt_simp; omega
  | _, _, .seq s t u, h => by
    simp only [injFree, Bool.and_eq_true] at h
    have h₁ := balanced t h.1; have h₂ := balanced u h.2
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    cnt_simp; omega
  | _, _, .letSeq s s' M N₁ N₂, h => by
    simp only [injFree, Bool.and_eq_true] at h
    have h₁ := balanced M h.1.1; have h₂ := balanced N₁ h.1.2; have h₃ := balanced N₂ h.2
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    have c₃ := Split.cnt true s'; have c₄ := Split.cnt false s'
    cnt_simp; omega
  | _, _, .awaitQ _ t, h => by have := balanced t h; cnt_simp; omega
  | _, _, .expose _ t, h => by have := balanced t h; cnt_simp; omega
  | _, _, .assocL t, h => by have := balanced t h; cnt_simp; omega
  | _, _, .assocR t, h => by have := balanced t h; cnt_simp; omega
  | _, _, .interch t, h => by have := balanced t h; cnt_simp; omega
  | _, _, .mux s c t e, h => by
    simp only [injFree, Bool.and_eq_true] at h
    have h₁ := balanced c h.1.1; have h₂ := balanced t h.1.2
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    cnt_simp; omega

/-! ## The pass -/

/-- `Q ⊗ (Q ⊗ ⋯ ⊗ (Q ⊗ qreg k))` with `r` leading qubits. -/
def tupTy : Nat → Nat → Ty
  | 0, k => .qreg k
  | r + 1, k => .tensor Q (tupTy r k)

theorem tupTy_norm (k : Nat) : (r : Nat) → (tupTy r k).norm = .qreg (r + k)
  | 0 => by simp [tupTy, Ty.norm]
  | r + 1 => by
    simp only [tupTy, Ty.norm, tupTy_norm k r]
    congr 1; omega

theorem tupTy_qfo (k : Nat) : (r : Nat) → (tupTy r k).qfo = true
  | 0 => rfl
  | r + 1 => by
    have := tupTy_qfo k r
    simp only [Ty.qfo, Bool.and_eq_true] at this
    simp [tupTy, Ty.qfo, Ty.quantum, Ty.fo, this.1, this.2]

/-- The tuple `z₁ ⊗ (z₂ ⊗ ⋯ ⊗ (z_r ⊗ x))`, with `x` at context position `0`. -/
def injTup (k : Nat) : (r : Nat) → Term .q (.qreg k :: List.replicate r Q) (tupTy r k)
  | 0 => .var (.qreg k) rfl
  | r + 1 =>
    .pair (Split.right (Split.left (Split.allRight (List.replicate r Q)))) (.var Q rfl)
      (injTup k r)

/-- The closure replacing `inj k K`: `λx. cast(z₁ ⊗ ⋯ ⊗ z_{K-k} ⊗ x)`. -/
def injClosure (k K : Nat) (h : k ≤ K) :
    Term .q (List.replicate (K - k) Q) (.arr (.qreg k) (.qreg K)) :=
  .lam (.app' (.cast (tupTy (K - k) k) (.qreg K)
      (by rw [tupTy_norm]; simp only [Ty.norm]; congr 1; omega) (tupTy_qfo k _) rfl)
    (injTup k (K - k)))

/-- The fresh zero-initialised qubit variables threaded by `prep` (all of type `Q`).  Defined
for both modes (so that it is structurally recursive); the C-only constructors thread nothing. -/
def Term.zctx : {m : Mode} → {Γ : Ctx} → {A : Ty} → Term m Γ A → Ctx
  | _, _, _, .inj k K _ => List.replicate (K - k) Q
  | _, _, _, .var .. | _, _, _, .unit | _, _, _, .gate _ | _, _, _, .cast .. => []
  | _, _, _, .exch _ t | _, _, _, .lam t | _, _, _, .awaitQ _ t | _, _, _, .expose _ t
  | _, _, _, .assocL t | _, _, _, .assocR t | _, _, _, .interch t => t.zctx
  | _, _, _, .app _ t u | _, _, _, .pair _ t u | _, _, _, .letUnit _ t u
  | _, _, _, .letPair _ t u | _, _, _, .seq _ t u => t.zctx ++ u.zctx
  | _, _, _, .letSeq _ _ t u v => t.zctx ++ (u.zctx ++ v.zctx)
  | _, _, _, .mux _ c t _ => c.zctx ++ t.zctx
  | _, _, _, .embed .. | _, _, _, .meas | _, _, _, .bconst _ | _, _, _, .ket _ | _, _, _, .cif ..
  | _, _, _, .glob .. | _, _, _, .cwhile .. => []

theorem Term.zctx_Q : {m : Mode} → {Γ : Ctx} → {A : Ty} → (t : Term m Γ A) →
    ∀ a ∈ t.zctx, a = Q
  | _, _, _, .inj .., a, h => List.eq_of_mem_replicate h
  | _, _, _, .var .., _, h | _, _, _, .unit, _, h | _, _, _, .gate _, _, h
  | _, _, _, .cast .., _, h | _, _, _, .embed .., _, h | _, _, _, .meas, _, h
  | _, _, _, .bconst _, _, h | _, _, _, .ket _, _, h | _, _, _, .cif .., _, h
  | _, _, _, .glob .., _, h | _, _, _, .cwhile .., _, h => by simp [zctx] at h
  | _, _, _, .exch _ t, a, h | _, _, _, .lam t, a, h | _, _, _, .awaitQ _ t, a, h
  | _, _, _, .expose _ t, a, h | _, _, _, .assocL t, a, h | _, _, _, .assocR t, a, h
  | _, _, _, .interch t, a, h => zctx_Q t a h
  | _, _, _, .app _ t u, a, h | _, _, _, .pair _ t u, a, h | _, _, _, .letUnit _ t u, a, h
  | _, _, _, .letPair _ t u, a, h | _, _, _, .seq _ t u, a, h | _, _, _, .mux _ t u _, a, h => by
    simp only [zctx, List.mem_append] at h
    rcases h with h | h
    · exact zctx_Q t a h
    · exact zctx_Q u a h
  | _, _, _, .letSeq _ _ t u v, a, h => by
    simp only [zctx, List.mem_append] at h
    rcases h with h | h | h
    · exact zctx_Q t a h
    · exact zctx_Q u a h
    · exact zctx_Q v a h

theorem ctx_eq_replicate : (Z : Ctx) → (∀ a ∈ Z, a = Q) → Z = List.replicate Z.length Q
  | [], _ => rfl
  | a :: Z, h => by
    rw [h a (by simp), List.length_cons, List.replicate_succ,
      ctx_eq_replicate Z (fun b hb => h b (by simp [hb]))]
    simp

theorem ctxCnt_replicateQ (s : Bool) : (r : Nat) →
    ctxCnt s (List.replicate r Q) = if s then r else 0
  | 0 => by cases s <;> rfl
  | r + 1 => by
    simp only [List.replicate_succ, ctxCnt, ctxCnt_replicateQ s r]
    cases s <;> simp [Ty.cnt]; omega

/-- **The preparation count.**  `Γ⁺ + A⁻ + |zctx t| = Γ⁻ + A⁺`, i.e. `|zctx t| = w(A) - w(Γ)`. -/
theorem Term.zctx_length : {Γ : Ctx} → {A : Ty} → (t : Term .q Γ A) →
    ctxCnt true Γ + A.neg + t.zctx.length = ctxCnt false Γ + A.pos
  | _, _, .var a _ => by simp only [zctx, List.length_nil]; cnt_simp; omega
  | _, _, .unit => rfl
  | _, _, .exch e t => by
    rw [← Exchange.cnt true e, ← Exchange.cnt false e]; exact zctx_length t
  | _, _, .lam t => by have := zctx_length t; simp only [zctx] at *; cnt_simp; omega
  | _, _, .app s f x => by
    have h₁ := zctx_length f; have h₂ := zctx_length x
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    simp only [zctx, List.length_append] at *; cnt_simp; omega
  | _, _, .pair s t u => by
    have h₁ := zctx_length t; have h₂ := zctx_length u
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    simp only [zctx, List.length_append] at *; cnt_simp; omega
  | _, _, .letUnit s t u => by
    have h₁ := zctx_length t; have h₂ := zctx_length u
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    simp only [zctx, List.length_append] at *; cnt_simp; omega
  | _, _, .letPair s t u => by
    have h₁ := zctx_length t; have h₂ := zctx_length u
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    simp only [zctx, List.length_append] at *; cnt_simp; omega
  | _, _, .gate g => by simp only [zctx, List.length_nil]; cnt_simp; omega
  | _, _, .inj k K h => by
    simp only [zctx, List.length_replicate]; cnt_simp; omega
  | _, _, .cast a b hn _ _ => by
    have h₁ := Ty.cnt_of_norm hn true; have h₂ := Ty.cnt_of_norm hn false
    simp only [zctx, List.length_nil]; cnt_simp; omega
  | _, _, .seq s t u => by
    have h₁ := zctx_length t; have h₂ := zctx_length u
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    simp only [zctx, List.length_append] at *; cnt_simp; omega
  | _, _, .letSeq s s' M N₁ N₂ => by
    have h₁ := zctx_length M; have h₂ := zctx_length N₁; have h₃ := zctx_length N₂
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    have c₃ := Split.cnt true s'; have c₄ := Split.cnt false s'
    simp only [zctx, List.length_append] at *; cnt_simp; omega
  | _, _, .awaitQ _ t => by have := zctx_length t; simp only [zctx] at *; cnt_simp; omega
  | _, _, .expose _ t => by have := zctx_length t; simp only [zctx] at *; cnt_simp; omega
  | _, _, .assocL t => by have := zctx_length t; simp only [zctx] at *; cnt_simp; omega
  | _, _, .assocR t => by have := zctx_length t; simp only [zctx] at *; cnt_simp; omega
  | _, _, .interch t => by have := zctx_length t; simp only [zctx] at *; cnt_simp; omega
  | _, _, .mux s c t _ => by
    have h₁ := zctx_length c; have h₂ := zctx_length t
    have c₁ := Split.cnt true s; have c₂ := Split.cnt false s
    simp only [zctx, List.length_append] at *; cnt_simp; omega

/-- Two derivations of the same judgement thread the same preparation block. -/
theorem Term.zctx_eq {Γ : Ctx} {A : Ty} (t u : Term .q Γ A) : u.zctx = t.zctx := by
  have ht := t.zctx_length; have hu := u.zctx_length
  rw [ctx_eq_replicate _ u.zctx_Q, ctx_eq_replicate _ t.zctx_Q]
  congr 1; omega

/-- **The preparation pass.**  Injections become closures over fresh zero variables, threaded
after the context.  Both arms of a choice share the arm block.  (Defined for both modes so that
it is structurally recursive; the C-only constructors are left unchanged.) -/
def Term.prep : {m : Mode} → {Γ : Ctx} → {A : Ty} → (t : Term m Γ A) → Term m (Γ ++ t.zctx) A
  | _, _, _, .inj k K h => injClosure k K h
  | _, _, _, .var a h => .var a h
  | _, _, _, .unit => .unit
  | _, _, _, .gate g => .gate g
  | _, _, _, .cast a b h ha hb => .cast a b h ha hb
  | _, _, _, .exch e t => .exch (e.appendRight t.zctx) t.prep
  | _, _, _, .lam t => .lam t.prep
  | _, _, _, .app s f x => .app (Split.append s (Split.cat _ _)) f.prep x.prep
  | _, _, _, .pair s t u => .pair (Split.append s (Split.cat _ _)) t.prep u.prep
  | _, _, _, .letUnit s t u => .letUnit (Split.append s (Split.cat _ _)) t.prep u.prep
  | _, _, _, .letPair s t u => .letPair (Split.append s (Split.cat _ _)) t.prep u.prep
  | _, _, _, .seq s t u => .seq (Split.append s (Split.cat _ _)) t.prep u.prep
  | _, _, _, .letSeq s s' M N₁ N₂ =>
    .letSeq (Split.append s (Split.cat _ _)) (Split.append s' (Split.cat _ _)) M.prep N₁.prep
      N₂.prep
  | _, _, _, .awaitQ h t => .awaitQ h t.prep
  | _, _, _, .expose h t => .expose h t.prep
  | _, _, _, .assocL t => .assocL t.prep
  | _, _, _, .assocR t => .assocR t.prep
  | _, _, _, .interch t => .interch t.prep
  | _, _, _, .mux s c t e =>
    .mux (Split.append s (Split.cat _ _)) c.prep t.prep
      (e.prep.castCtx (congrArg (_ ++ ·) (Term.zctx_eq t e)))
  | _, _, _, .embed hΓ ha t => (Term.embed hΓ ha t).castCtx (List.append_nil _).symm
  | _, _, _, .meas => .meas
  | _, _, _, .bconst b => .bconst b
  | _, _, _, .ket b => .ket b
  | _, _, _, .cif h s c t e => (Term.cif h s c t e).castCtx (List.append_nil _).symm
  | _, _, _, .glob n b => .glob n b
  | _, _, _, .cwhile i h b => .cwhile i h b

theorem Term.injFree_castCtx {m : Mode} {Γ Γ' : Ctx} {a : Ty} (h : Γ = Γ') (t : Term m Γ a) :
    (t.castCtx h).injFree = t.injFree := by
  subst h; rfl

theorem injFree_injTup (k : Nat) : (r : Nat) → (injTup k r).injFree = true
  | 0 => rfl
  | r + 1 => by simp [injTup, Term.injFree, injFree_injTup k r]

/-- The pass removes every injection from a pure derivation. -/
theorem Term.injFree_prep {Γ : Ctx} {A : Ty} (t : Term .q Γ A) : t.prep.injFree = true := by
  suffices H : ∀ {m : Mode} {Γ : Ctx} {A : Ty} (t : Term m Γ A), m = .q → t.prep.injFree = true
    from H t rfl
  intro m Γ A t hm
  induction t with
  | inj k K h => simp [prep, injClosure, Term.app', injFree, injFree_injTup]
  | var _ _ => rfl
  | unit => rfl
  | gate _ => rfl
  | cast _ _ _ _ _ => rfl
  | exch _ t ih => simp only [prep, injFree]; exact ih hm
  | lam t ih => simp only [prep, injFree]; exact ih hm
  | awaitQ _ t ih => simp only [prep, injFree]; exact ih rfl
  | expose _ t ih => simp only [prep, injFree]; exact ih rfl
  | assocL t ih => simp only [prep, injFree]; exact ih rfl
  | assocR t ih => simp only [prep, injFree]; exact ih rfl
  | interch t ih => simp only [prep, injFree]; exact ih rfl
  | app _ t u iht ihu => simp [prep, injFree, iht hm, ihu hm]
  | pair _ t u iht ihu => simp [prep, injFree, iht hm, ihu hm]
  | letUnit _ t u iht ihu => simp [prep, injFree, iht hm, ihu hm]
  | letPair _ t u iht ihu => simp [prep, injFree, iht hm, ihu hm]
  | seq _ t u iht ihu => simp [prep, injFree, iht rfl, ihu rfl]
  | letSeq _ _ t u v iht ihu ihv => simp [prep, injFree, iht rfl, ihu rfl, ihv rfl]
  | mux _ c t e ihc iht ihe =>
    simp [prep, injFree, ihc rfl, iht rfl, Term.injFree_castCtx, ihe rfl]
  | embed _ _ _ _ => cases hm
  | meas => cases hm
  | bconst _ => cases hm
  | ket _ => cases hm
  | cif _ _ _ _ _ _ _ _ => cases hm
  | glob _ _ _ => cases hm
  | cwhile _ _ _ _ => cases hm

end Qif
