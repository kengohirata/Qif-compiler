import QifProof.Compile.Cut

/-!
# Loops through trace-preserving kernels (T10/T11, matrix level)

The causal argument (`QifProof/Causal/Cut.lean`) shows that closing the pending block `ws` of an
open cut through **arbitrary per-leaf trace-preserving kernels** yields a trace-preserving map
(`LoopTP`).  This file turns that statement into the hypothesis of iterated Lemma 1:

* `nonSignal_of_loopTP` (Lemma A): `LoopTP (w :: ws) U` ⇒ the first pending wire `w` is
  non-signalling (`Mat.NonSignal`, eq. (3) of `qif-machine.tex`);
* `loopTP_close` (Lemma B): closing `w` (`closeFirst`, Lemma 1) preserves `LoopTP` for the
  remaining block, using the identity kernel on `w`;
* `closesLegal_of_loopTP`: hence every closure step of `closeAll ws U` is legal.

Kernels are affine (no positivity): a kernel `k o o' i i'` is trace preserving iff
`Σ_o k o o i i' = δ_{i i'}`.  States are trace-one matrices.  All statements are over the exact
scalars `K` and use only finite sums.
-/

namespace Qif

open Basis (split append)
open scoped Mat
open Circuit

/-- A trace-preserving kernel on one wire of dimension `d`: input `(i, i')`, output `(o, o')`. -/
structure TPK (K : Type) [Lean.Grind.CommRing K] (d : Nat) where
  k : Fin d → Fin d → Fin d → Fin d → K
  tp : ∀ i i', fsum d (fun o => k o o i i') = if i = i' then 1 else 0

/-- Per-leaf trace-preserving kernels on a port list. -/
def Chans (K : Type) [Lean.Grind.CommRing K] : Ports → Type
  | [] => Unit
  | d :: ds => TPK K d × Chans K ds

/-- The product kernel of per-leaf kernels: output `(o, o')`, input `(i, i')`. -/
def Chans.eval {K : Type} [Lean.Grind.CommRing K] :
    {ws : Ports} → Chans K ws → Basis ws → Basis ws → Basis ws → Basis ws → K
  | [], _, _, _, _, _ => 1
  | _ :: _, (k, ks), (o, os), (o', os'), (i, is), (i', is') =>
    k.k o o' i i' * Chans.eval ks os os' is is'

/-- A trace-one matrix on one wire. -/
structure TrOne (K : Type) [Lean.Grind.CommRing K] (d : Nat) where
  m : Fin d → Fin d → K
  tr : fsum d (fun i => m i i) = 1

/-- Per-leaf trace-one states on a port list. -/
def PState (K : Type) [Lean.Grind.CommRing K] : Ports → Type
  | [] => Unit
  | d :: ds => TrOne K d × PState K ds

/-- The product of per-leaf states (ket index, bra index). -/
def PState.eval {K : Type} [Lean.Grind.CommRing K] :
    {xs : Ports} → PState K xs → Basis xs → Basis xs → K
  | [], _, _, _ => 1
  | _ :: _, (τ, τs), (i, is), (i', is') => τ.m i i' * PState.eval τs is is'

/-! ## Auxiliary lemmas (ring level) -/

section LoopRing
variable {K : Type} [Lean.Grind.CommRing K]

theorem loop_fsum_add (n : Nat) (f g : Fin n → K) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := lsum_add _ _ _

theorem loop_fsum_mul_left (c : K) (n : Nat) (f : Fin n → K) :
    c * fsum n f = fsum n (fun i => c * f i) := lsum_mul_left _ _ _

/-- Pairing of a one-wire kernel array `k o o' i i'` with a coefficient array. -/
def loop_sum4 {w : Nat} (k g : Fin w → Fin w → Fin w → Fin w → K) : K :=
  fsum w (fun a => fsum w (fun b => fsum w (fun c => fsum w (fun d => k a b c d * g a b c d))))

theorem loop_sum4_add {w : Nat} (k e g : Fin w → Fin w → Fin w → Fin w → K) :
    loop_sum4 (fun a b c d => k a b c d + e a b c d) g = loop_sum4 k g + loop_sum4 e g := by
  simp only [loop_sum4, Lean.Grind.Semiring.right_distrib, loop_fsum_add]

theorem loop_sum4_smul {w : Nat} (s : K) (k g : Fin w → Fin w → Fin w → Fin w → K) :
    loop_sum4 (fun a b c d => s * k a b c d) g = s * loop_sum4 k g := by
  simp only [loop_sum4, loop_fsum_mul_left, Lean.Grind.Semiring.mul_assoc]

/-- The matrix unit at `(a, b, c, d)` of a four-index array. -/
def loop_ind4 {w : Nat} (a b c d : Fin w) (t t' u u' : Fin w) : K :=
  if t = a then (if t' = b then (if u = c then (if u' = d then 1 else 0) else 0) else 0) else 0

theorem loop_sum4_ind4 {w : Nat} (a b c d : Fin w) (g : Fin w → Fin w → Fin w → Fin w → K) :
    loop_sum4 (loop_ind4 a b c d) g = g a b c d := by
  simp only [loop_sum4, loop_ind4, K_ite_mul, K_one_mul, K_zero_mul, fsum_ite_const, fsum_ite_eq]

/-- The identity kernel on one wire. -/
def loop_idK (w : Nat) : TPK K w where
  k o o' i i' := if o = i then (if o' = i' then 1 else 0) else 0
  tp i i' := fsum_ite_eq w i (fun o => if o = i' then (1 : K) else 0)

/-- A trace-preserving kernel plus a traceless perturbation. -/
def loop_perturb {w : Nat} (k : TPK K w) (e : Fin w → Fin w → Fin w → Fin w → K)
    (he : ∀ i i', fsum w (fun o => e o o i i') = 0) : TPK K w where
  k o o' i i' := k.k o o' i i' + e o o' i i'
  tp i i' := by rw [loop_fsum_add, k.tp, he, K_add_zero]

/-- **Lemma A (one wire).**  A coefficient array whose pairing with every trace-preserving
kernel is the same is diagonal in the kernel output `(t, t')`, with a `t`-independent value. -/
theorem loop_lemmaA {w : Nat} (z : Fin w) (g : Fin w → Fin w → Fin w → Fin w → K) (c : K)
    (h : ∀ k : TPK K w, loop_sum4 k.k g = c) (a b c' d : Fin w) :
    g a b c' d = if a = b then g z z c' d else 0 := by
  have he : ∀ i i', fsum w (fun o => loop_ind4 a b c' d o o i i' +
      (if a = b then -1 else 0) * loop_ind4 z z c' d o o i i') = (0 : K) := by
    intro i i'
    simp only [loop_ind4, loop_fsum_add, K_mul_ite, K_mul_zero, K_mul_one, fsum_ite_eq]
    by_cases hab : a = b <;> by_cases h1 : i = c' <;> by_cases h2 : i' = d <;>
      simp [hab, h1, h2] <;> grind
  have h1 := h (loop_perturb (loop_idK w) (fun t t' u u' => loop_ind4 a b c' d t t' u u' +
      (if a = b then -1 else 0) * loop_ind4 z z c' d t t' u u') he)
  have h0 := h (loop_idK w)
  simp only [loop_perturb, loop_sum4_add, loop_sum4_smul, loop_sum4_ind4] at h1
  rw [h0] at h1
  by_cases hab : a = b
  · simp only [hab, ite_true] at h1 ⊢
    grind
  · simp only [hab, ite_false, K_zero_mul, K_add_zero] at h1 ⊢
    grind

/-- The trace-one matrix `|i⟩⟨i|`. -/
def loop_tr1 {d : Nat} (i : Fin d) : TrOne K d where
  m a b := if a = i then (if b = i then 1 else 0) else 0
  tr := by simp only [fsum_ite_eq, ite_true]

/-- The trace-one matrix `|i⟩⟨i| + |i⟩⟨j|` (`i ≠ j`). -/
def loop_tr2 {d : Nat} (i j : Fin d) (hij : i ≠ j) : TrOne K d where
  m a b := if a = i then (if b = i then 1 else 0) + (if b = j then 1 else 0) else 0
  tr := by simp only [fsum_ite_eq, ite_true, hij, ite_false, K_add_zero]

/-- The span lemma on one wire. -/
theorem loop_span1 {d : Nat} (h : Fin d → Fin d → K) (c : K)
    (hyp : ∀ τ : TrOne K d, fsum d (fun i => fsum d (fun i' => τ.m i i' * h i i')) = c)
    (i i' : Fin d) : h i i' = if i = i' then c else 0 := by
  have e1 : ∀ j, h j j = c := by
    intro j
    have := hyp (loop_tr1 j)
    simp only [loop_tr1, K_ite_mul, K_one_mul, K_zero_mul, fsum_ite_const, fsum_ite_eq] at this
    exact this
  by_cases hii : i = i'
  · subst hii; simp only [ite_true, e1]
  · have := hyp (loop_tr2 i i' hii)
    simp only [loop_tr2, K_ite_mul, K_zero_mul, Lean.Grind.Semiring.right_distrib, K_one_mul,
      loop_fsum_add, fsum_ite_const, fsum_ite_eq, e1] at this
    simp only [hii, ite_false]
    grind

/-- **Span lemma.**  Product states separate coefficient matrices: if the pairing of `H` with
every per-leaf trace-one state is `c`, then `H = c · I`. -/
theorem loop_span : {zs : Ports} → (H : Basis zs → Basis zs → K) → (c : K) →
    (∀ ψ : PState K zs, bsum zs (fun z => bsum zs (fun z' => ψ.eval z z' * H z z')) = c) →
    ∀ z z', H z z' = if z = z' then c else 0
  | [], H, c, hyp, (), () => by
    have := hyp ()
    simp only [bsum_nil, PState.eval, K_one_mul] at this
    simp only [ite_true]
    exact this
  | d :: ds, H, c, hyp, (i, z), (i', z') => by
    have h1 : ∀ (τ₁ : TrOne K d) (z z' : Basis ds),
        fsum d (fun i => fsum d (fun i' => τ₁.m i i' * H (i, z) (i', z'))) =
          if z = z' then c else 0 := by
      intro τ₁
      refine loop_span
        (fun z z' => fsum d (fun i => fsum d (fun i' => τ₁.m i i' * H (i, z) (i', z'))))
        c (fun ψ => ?_)
      refine Eq.trans ?_ (hyp (τ₁, ψ))
      simp only [bsum_cons, PState.eval]
      simp only [loop_fsum_mul_left, bsum_fsum_comm]
      refine fsum_congr fun _ => fsum_congr fun _ => bsum_congr fun _ => bsum_congr fun _ => ?_
      grind
    have := loop_span1 (fun i i' => H (i, z) (i', z')) (if z = z' then c else 0)
      (fun τ₁ => h1 τ₁ z z') i i'
    refine this.trans ?_
    by_cases e1 : i = i' <;> by_cases e2 : z = z' <;> simp [e1, e2]

/-- Split a product state along `ws ++ xs`. -/
def loop_psplit : {ws xs : Ports} → PState K (ws ++ xs) → PState K ws × PState K xs
  | [], _, ψ => ((), ψ)
  | _ :: _, _, (τ, ψ) => ((τ, (loop_psplit ψ).1), (loop_psplit ψ).2)

theorem loop_psplit_eval : {ws xs : Ports} → (ψ : PState K (ws ++ xs)) → (a a' : Basis ws) →
    (b b' : Basis xs) → ψ.eval (append a b) (append a' b') =
      (loop_psplit ψ).1.eval a a' * (loop_psplit ψ).2.eval b b'
  | [], _, _, (), (), _, _ => (K_one_mul _).symm
  | _ :: _, _, (τ, ψ), (i, a), (i', a'), b, b' => by
    show τ.m i i' * ψ.eval (append a b) (append a' b') =
      τ.m i i' * (loop_psplit ψ).1.eval a a' * (loop_psplit ψ).2.eval b b'
    rw [loop_psplit_eval ψ, Lean.Grind.Semiring.mul_assoc]

/-- A product state has trace one. -/
theorem loop_ptrace : {zs : Ports} → (ψ : PState K zs) → bsum zs (fun z => ψ.eval z z) = 1
  | [], _ => by simp only [bsum_nil]; rfl
  | _ :: _, (τ, ψ) => by
    rw [bsum_cons]
    show fsum _ (fun i => bsum _ (fun b => τ.m i i * ψ.eval b b)) = 1
    simp only [← bsum_mul_left, loop_ptrace ψ, K_mul_one, τ.tr]

theorem loop_pull {zs : Ports} (a b : K) (f : Basis zs → K) :
    bsum zs (fun z => a * f z * b) = a * b * bsum zs f := by
  rw [bsum_mul_left]
  exact bsum_congr fun _ => by grind

/-- `bsum_ite_eq` for an arbitrary decidability instance. -/
theorem loop_bsum_ite_eq {zs : Ports} (b₀ : Basis zs) (f : Basis zs → K)
    {dec : ∀ b : Basis zs, Decidable (b = b₀)} :
    bsum zs (fun b => @ite K (b = b₀) (dec b) (f b) 0) = f b₀ := by
  rw [← bsum_ite_eq zs b₀ f]
  exact bsum_congr fun b => by by_cases h : b = b₀ <;> simp [h]

/-- `bsum_ite_eq'` for an arbitrary decidability instance. -/
theorem loop_bsum_ite_eq' {zs : Ports} (b₀ : Basis zs) (f : Basis zs → K)
    {dec : ∀ b : Basis zs, Decidable (b₀ = b)} :
    bsum zs (fun b => @ite K (b₀ = b) (dec b) (f b) 0) = f b₀ := by
  rw [← bsum_ite_eq' zs b₀ f]
  exact bsum_congr fun b => by by_cases h : b₀ = b <;> simp [h]

theorem loop_fsum_mul_fsum (n m : Nat) (f : Fin n → K) (g : Fin m → K) :
    fsum n f * fsum m g = fsum n (fun i => fsum m (fun j => f i * g j)) := lsum_mul_lsum _ _ _ _

/-- The replacement kernel `ρ ↦ tr(ρ) σ` on one wire. -/
def loop_replK {d : Nat} (σ : TrOne K d) : TPK K d where
  k o o' i i' := σ.m o o' * (if i = i' then 1 else 0)
  tp i i' := by rw [← fsum_mul_right, σ.tr, K_one_mul]

/-- Per-leaf replacement kernels. -/
def loop_repl : {ws : Ports} → PState K ws → Chans K ws
  | [], _ => ()
  | _ :: _, (σ, σs) => (loop_replK σ, loop_repl σs)

theorem loop_repl_eval : {ws : Ports} → (σ : PState K ws) → (o o' i i' : Basis ws) →
    (loop_repl σ).eval o o' i i' = σ.eval o o' * (if i = i' then 1 else 0)
  | [], _, (), (), (), () => by simp [Chans.eval, PState.eval]
  | _ :: _, (σ, σs), (o, os), (o', os'), (i, is), (i', is') => by
    show σ.m o o' * (if i = i' then 1 else 0) * (loop_repl σs).eval os os' is is' =
      σ.m o o' * σs.eval os os' * (if (i, is) = (i', is') then 1 else 0)
    rw [loop_repl_eval σs]
    by_cases h1 : i = i' <;> by_cases h2 : is = is' <;> simp [h1, h2] <;> grind

/-- Kernels on `w :: ws` from a kernel on `w` and kernels on `ws`. -/
def loop_chcons {w : Nat} {ws : Ports} (k : TPK K w) (ks : Chans K ws) : Chans K (w :: ws) :=
  (k, ks)

theorem loop_chcons_eval {w : Nat} {ws : Ports} (k : TPK K w) (ks : Chans K ws)
    (t0 t0' u0 u0' : Fin w) (t1 t1' u1 u1' : Basis ws) :
    (loop_chcons k ks).eval (t0, t1) (t0', t1') (u0, u1) (u0', u1') =
      k.k t0 t0' u0 u0' * ks.eval t1 t1' u1 u1' := rfl

theorem loop_sum4_cons {w : Nat} {ws : Ports} (k : TPK K w) (ks : Chans K ws)
    (f : Basis (w :: ws) → Basis (w :: ws) → Basis (w :: ws) → Basis (w :: ws) → K) :
    bsum (w :: ws) (fun t => bsum (w :: ws) (fun t' => bsum (w :: ws) (fun u =>
      bsum (w :: ws) (fun u' => (loop_chcons k ks).eval t t' u u' * f t t' u u')))) =
    loop_sum4 k.k (fun t0 t0' u0 u0' => bsum ws (fun t1 => bsum ws (fun t1' => bsum ws (fun u1 =>
      bsum ws (fun u1' =>
        ks.eval t1 t1' u1 u1' * f (t0, t1) (t0', t1') (u0, u1) (u0', u1')))))) := by
  simp only [bsum_cons, loop_chcons_eval]
  simp only [loop_sum4, bsum_mul_left, bsum_fsum_comm, Lean.Grind.Semiring.mul_assoc]

theorem loop_repl_elim {ws : Ports} (σ : PState K ws)
    (g : Basis ws → Basis ws → Basis ws → Basis ws → K) :
    bsum ws (fun t => bsum ws (fun t' => bsum ws (fun u => bsum ws (fun u' =>
      (loop_repl σ).eval t t' u u' * g t t' u u')))) =
    bsum ws (fun t => bsum ws (fun t' => bsum ws (fun u => σ.eval t t' * g t t' u u))) := by
  simp only [loop_repl_eval, K_mul_ite, K_ite_mul, K_mul_one, K_mul_zero, K_zero_mul, bsum_ite_eq']

theorem loop_idK_elim {w : Nat} (g : Fin w → Fin w → Fin w → Fin w → K) :
    loop_sum4 (loop_idK w).k g = fsum w (fun i => fsum w (fun i' => g i i' i i')) := by
  simp only [loop_sum4, loop_idK, K_ite_mul, K_one_mul, K_zero_mul, fsum_ite_const, fsum_ite_eq']

end LoopRing

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- **Loop trace preservation.**  Feed per-leaf trace-one states into the open inputs `xs`,
discard the open outputs `ys`, and close the pending block `ws` (output `u` → kernel → input `t`)
through per-leaf trace-preserving kernels: the total weight is `1`. -/
def LoopTP (ws : Ports) {xs ys : Ports} (M : Mat K (ws ++ xs) (ws ++ ys)) : Prop :=
  ∀ (τ : PState K xs) (ks : Chans K ws),
    bsum xs (fun x => bsum xs (fun x' => bsum ys (fun y => bsum ws (fun t => bsum ws (fun t' =>
      bsum ws (fun u => bsum ws (fun u' =>
        τ.eval x x' * ks.eval t t' u u' * M (append u y) (append t x) *
          star (M (append u' y) (append t' x'))))))))) = 1

/-- The weight of `LoopTP`. -/
def loop_S (ws : Ports) {xs ys : Ports} (M : Mat K (ws ++ xs) (ws ++ ys)) (τ : PState K xs)
    (ks : Chans K ws) : K :=
  bsum xs (fun x => bsum xs (fun x' => bsum ys (fun y => bsum ws (fun t => bsum ws (fun t' =>
    bsum ws (fun u => bsum ws (fun u' =>
      τ.eval x x' * ks.eval t t' u u' * M (append u y) (append t x) *
        star (M (append u' y) (append t' x')))))))))

/-- The coefficient of the kernel entry `(t, t', u, u')` in the `LoopTP` weight. -/
def loop_Q {ws xs ys : Ports} (M : Mat K (ws ++ xs) (ws ++ ys)) (τ : PState K xs)
    (t t' u u' : Basis ws) : K :=
  bsum xs (fun x => bsum xs (fun x' => τ.eval x x' *
    bsum ys (fun y => M (append u y) (append t x) * star (M (append u' y) (append t' x')))))

omit [CliffordT K] in
theorem loop_S_kfirst (ws : Ports) {xs ys : Ports} (M : Mat K (ws ++ xs) (ws ++ ys))
    (τ : PState K xs) (ks : Chans K ws) :
    loop_S ws M τ ks = bsum ws (fun t => bsum ws (fun t' => bsum ws (fun u => bsum ws (fun u' =>
      ks.eval t t' u u' * loop_Q M τ t t' u u')))) := by
  have e : ∀ a b c d : K, a * b * c * d = b * (a * (c * d)) := fun a b c d => by grind
  simp only [loop_S, loop_Q, bsum_mul_left, bsum_comm ys ws, bsum_comm xs ws, e]

/-- The blocks `Σ_s U((u₀,s),(t₀,r)) U((u₀',s),(t₀',r'))^*` of `U U†`-type sums. -/
def loop_G {w : Nat} {ws xs ys : Ports} (M : Mat K (w :: (ws ++ xs)) (w :: (ws ++ ys)))
    (u0 u0' t0 t0' : Fin w) (r r' : Basis (ws ++ xs)) : K :=
  bsum (ws ++ ys) (fun s => M (u0, s) (t0, r) * star (M (u0', s) (t0', r')))

/-- The candidate blocks `B_{pq}` of the non-signalling condition. -/
def loop_B {w : Nat} {ws xs ys : Ports} (M : Mat K (w :: (ws ++ xs)) (w :: (ws ++ ys)))
    (p q : Fin w) : Mat K (ws ++ xs) (ws ++ xs) :=
  fun z' x => loop_G M q p p p x z'

omit [CliffordT K] in
theorem loop_QG {w : Nat} {ws xs ys : Ports} (M : Mat K ((w :: ws) ++ xs) ((w :: ws) ++ ys))
    (ψ : PState K (ws ++ xs)) (t0 t0' u0 u0' : Fin w) :
    bsum ws (fun t1 => bsum ws (fun t1' => bsum ws (fun u1 => (loop_psplit ψ).1.eval t1 t1' *
      loop_Q M (loop_psplit ψ).2 (t0, t1) (t0', t1') (u0, u1) (u0', u1)))) =
    bsum (ws ++ xs) (fun r => bsum (ws ++ xs) (fun r' =>
      ψ.eval r r' * loop_G M u0 u0' t0 t0' r r')) := by
  simp only [loop_Q, loop_G, bsum_append, loop_psplit_eval, Basis.append_cons]
  simp only [bsum_mul_left, bsum_comm xs ws, Lean.Grind.Semiring.mul_assoc]

omit [CliffordT K] in
theorem loop_key {w : Nat} {ws xs ys : Ports} (M : Mat K ((w :: ws) ++ xs) ((w :: ws) ++ ys))
    (k : TPK K w) (ψ : PState K (ws ++ xs)) :
    loop_S (w :: ws) M (loop_psplit ψ).2 (loop_chcons k (loop_repl (loop_psplit ψ).1)) =
      bsum (ws ++ xs) (fun r => bsum (ws ++ xs) (fun r' => ψ.eval r r' *
        loop_sum4 k.k (fun t0 t0' u0 u0' => loop_G M u0 u0' t0 t0' r r'))) := by
  rw [loop_S_kfirst, loop_sum4_cons]
  simp only [loop_repl_elim, loop_QG]
  simp only [loop_sum4, bsum_mul_left, loop_fsum_mul_left, bsum_fsum_comm]
  refine fsum_congr fun _ => fsum_congr fun _ => fsum_congr fun _ => fsum_congr fun _ =>
    bsum_congr fun _ => bsum_congr fun _ => ?_
  grind

omit [CliffordT K] in
/-- **Lemma A** (`nonSignal_of_loopTP`): loop trace preservation makes the first pending wire
non-signalling. -/
theorem loop_nonSignal {w : Nat} {ws xs ys : Ports} (M : Mat K ((w :: ws) ++ xs) ((w :: ws) ++ ys))
    (h : LoopTP (w :: ws) M) : Mat.NonSignal (M : Mat K (w :: (ws ++ xs)) (w :: (ws ++ ys))) := by
  have h1 : ∀ (k : TPK K w) (r r' : Basis (ws ++ xs)),
      loop_sum4 k.k (fun t0 t0' u0 u0' => loop_G M u0 u0' t0 t0' r r') =
        if r = r' then 1 else 0 := by
    intro k
    refine loop_span (fun r r' => loop_sum4 k.k (fun t0 t0' u0 u0' => loop_G M u0 u0' t0 t0' r r'))
      1 (fun ψ => ?_)
    exact (loop_key M k ψ).symm.trans
      (h (loop_psplit ψ).2 (loop_chcons k (loop_repl (loop_psplit ψ).1)))
  have h2 : ∀ (p q j l : Fin w) (r r' : Basis (ws ++ xs)),
      loop_G M q p l j r r' = if l = j then loop_G M q p p p r r' else 0 :=
    fun p q j l r r' => loop_lemmaA p (fun t0 t0' u0 u0' => loop_G M u0 u0' t0 t0' r r') _
      (fun k => h1 k r r') l j q p
  refine Mat.nonSignal_of_blocks (loop_B M) (fun p q j l => ?_)
  ext z' x
  have e : ((Mat.blk (M : Mat K (w :: (ws ++ xs)) (w :: (ws ++ ys))) p j)† ⬝
      Mat.blk (M : Mat K (w :: (ws ++ xs)) (w :: (ws ++ ys))) q l) z' x =
      loop_G M q p l j x z' := by
    simp only [Mat.mul_apply, Mat.adj_apply, Mat.blk_apply, loop_G]
    exact bsum_congr fun _ => Lean.Grind.CommRing.mul_comm _ _
  rw [e, h2]
  by_cases hjl : j = l
  · subst hjl
    simp only [ite_true]
    rfl
  · simp only [hjl, Ne.symm hjl, ite_false, Mat.zero_apply]

theorem loop_close_apply {w : Nat} {ws xs ys : Ports}
    (U : Circuit ((w :: ws) ++ xs) ((w :: ws) ++ ys))
    (hN : Mat.NonSignal (U.denote : Mat K (w :: (ws ++ xs)) (w :: (ws ++ ys))))
    (u t : Basis ws) (y : Basis ys) (x : Basis xs) (yw xw : Basis [w, w]) :
    ((recast (List.append_assoc ws xs [w, w]).symm ⨾ closeFirst U ⨾
      recast (List.append_assoc ws ys [w, w])).denote : Mat K _ _)
        (append u (append y yw)) (append t (append x xw)) =
      fsum w (fun i => (U.denote : Mat K _ _) (i, append u y) (i, append t x)) *
        (if yw = xw then 1 else 0) := by
  have eV : ∀ {as bs cs : Ports} (h : (as ++ (bs ++ cs)).prod = ((as ++ bs) ++ cs).prod)
      (a : Basis as) (b : Basis bs) (c : Basis cs),
      Basis.regroup h (append a (append b c)) = append (append a b) c := by
    intro as bs cs h a b c
    rw [Basis.regroup_unassoc, Basis.unassoc_append]
  refine ((recast_sandwich_apply _ _ (closeFirst U) _ _).trans
    (mat_congr _ (eV _ u y yw) (eV _ t x xw))).trans ?_
  rw [closeFirst_denote U hN, Mat.kron_apply_append, Mat.id_apply]
  simp only [Mat.ptrace1, Mat.msum_apply, Mat.blk_apply]
  rfl

omit [CliffordT K] in
theorem loop_fsum_star (n : Nat) (f : Fin n → K) :
    star (fsum n f) = fsum n (fun i => star (f i)) := lsum_star _ _

theorem loop_Q_close {w : Nat} {ws xs ys : Ports} (U : Circuit ((w :: ws) ++ xs) ((w :: ws) ++ ys))
    (hN : Mat.NonSignal (U.denote : Mat K (w :: (ws ++ xs)) (w :: (ws ++ ys))))
    (τ' : PState K (xs ++ [w, w])) (t t' u u' : Basis ws) :
    loop_Q ((recast (List.append_assoc ws xs [w, w]).symm ⨾ closeFirst U ⨾
      recast (List.append_assoc ws ys [w, w])).denote : Mat K _ _) τ' t t' u u' =
    fsum w (fun i => fsum w (fun i' => loop_Q (U.denote : Mat K _ _) (loop_psplit τ').1
      (i, t) (i', t') (i, u) (i', u'))) := by
  unfold loop_Q
  simp only [bsum_append, loop_psplit_eval, loop_close_apply U hN, Mat.star_ite, star_zero,
    K_mul_ite, K_ite_mul, K_mul_one, K_mul_zero, K_zero_mul, loop_bsum_ite_eq, bsum_ite_const]
  simp only [bsum_comm [w, w] xs, loop_pull, loop_ptrace, K_mul_one]
  simp only [loop_fsum_star, loop_fsum_mul_fsum]
  simp only [loop_fsum_mul_left, bsum_mul_left, bsum_fsum_comm, Basis.append_cons]

/-- **Lemma B** (`loopTP_close`): closing the first pending wire preserves `LoopTP`. -/
theorem loop_close_loopTP {w : Nat} {ws xs ys : Ports}
    (U : Circuit ((w :: ws) ++ xs) ((w :: ws) ++ ys))
    (hN : Mat.NonSignal (U.denote : Mat K (w :: (ws ++ xs)) (w :: (ws ++ ys))))
    (h : LoopTP (w :: ws) (U.denote : Mat K _ _)) :
    LoopTP ws ((recast (List.append_assoc ws xs [w, w]).symm ⨾ closeFirst U ⨾
      recast (List.append_assoc ws ys [w, w])).denote : Mat K _ _) := by
  intro τ' ks
  have h1 : loop_S (w :: ws) (U.denote : Mat K _ _) (loop_psplit τ').1
      (loop_chcons (loop_idK w) ks) = 1 := h _ _
  change loop_S ws _ τ' ks = 1
  refine Eq.trans ?_ h1
  rw [loop_S_kfirst, loop_S_kfirst, loop_sum4_cons, loop_idK_elim]
  simp only [loop_Q_close U hN, loop_fsum_mul_left, bsum_fsum_comm]

/-- **T10/T11 (matrix level).**  Loop trace preservation makes every closure step legal. -/
theorem closesLegal_of_loopTP : (ws : Ports) → {xs ys : Ports} →
    (U : Circuit (ws ++ xs) (ws ++ ys)) → LoopTP ws (U.denote : Mat K _ _) → ClosesLegal K ws U := by
  intro ws
  induction ws with
  | nil => intro xs ys U _; trivial
  | cons w ws ih =>
    intro xs ys U h
    have hN := loop_nonSignal (U.denote : Mat K _ _) h
    exact ⟨hN, ih _ (loop_close_loopTP U hN h)⟩

end

end Qif
