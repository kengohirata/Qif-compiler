import QifProof.Machine.Witness

/-!
# Command specifications and rule soundness (`docs/operational-semantics.tex` §4)

`Cmd.Spec c r` is the semantic content of a reply `r` to the command `c`, in terms of witness
tensors (`Witness.lean`):

* `eval t ρ ↦ T`:   `W(T) = Σ_γ W(ρ)(γ) · ⟦t⟧(γ)` (the environment contracted with the term);
* `ap f v ↦ T`:     `W(T) = Σ_α W(v)(α) · W(f)(α ⊸ β)` (application is contraction);
* `bind T K ↦ T'`, `invoke K v ↦ T'`: the client kernel contracted with `T` (resp. `v`);
* `split T ↦ (L, R)`: `W(T) = Σ_j W(L)(j) · W(R)(j)` — `T` is semantically `⟨L | R⟩`;
* `read T ↦ D`:     `⟨A⁺, e | D | n, A⁻⟩ = W(T)` — the list *is* the witness, read as a map.

`Prog.WP p Q` is the weakest precondition of a rule body: every subcall reply may be assumed to
meet its specification.  `Runs p a` is the big-step evaluation of the machine (`Stack.lean`
runs exactly these derivations).  `Runs.sound`: if every rule establishes the specification
of its command (`Cmd.rule_wp`, proved rule by rule in `Sound*.lean`), every terminating run
does.
-/

namespace Qif

open Basis Circ

/-! ## Big-step runs -/

/-- `Runs p a`: the rule body `p` evaluates to `a`, every subcall being run by its own rule. -/
inductive Runs : {α : Type} → Prog α → α → Prop
  | ret {α : Type} (a : α) : Runs (.ret a) a
  | call {α : Type} (c : Cmd) (k : c.Reply → Prog α) (r : c.Reply) (a : α) :
      Runs c.rule r → Runs (k r) a → Runs (.call c k) a

/-- A command evaluates to a reply. -/
abbrev Cmd.Eval (c : Cmd) (r : c.Reply) : Prop := Runs c.rule r

section
variable {K : Type} [Scalar K] [GateInterp K]

/-! ## Specifications -/

/-- **The specification of a command's reply.** -/
def Cmd.Spec : (c : Cmd) → c.Reply → Prop
  | .eval (Γ := Γ) (A := A) (n := n) (e := e) t _ ρ, T =>
    ∀ (i o : List Bool) (β : Asn A), i.length = n → o.length = e →
      (Plan.W (K := K) (T : Plan A n e) i β o) = csum Γ (fun γ => ρ.W i γ o * sem t γ β)
  | .ap (A := A) (B := B) (n := n) (e := e) (d := d) (r := r) f v, T =>
    ∀ (i₁ i₂ o₁ o₂ : List Bool) (β : Asn B), i₁.length = d → i₂.length = n →
      o₁.length = r → o₂.length = e →
      (Plan.W (K := K) (T : Plan B (d + n) (r + e)) (i₁ ++ i₂) β (o₁ ++ o₂)) =
        asum A (fun α => v.W i₁ α o₁ * f.W i₂ (Asn.arrMk α β) o₂)
  | .bind (A := A) (B := B) (n := n) (e := e) (d := d) (f := f) T κ, T' =>
    ∀ (i₁ i₂ o₁ o₂ : List Bool) (β : Asn B), i₁.length = n → i₂.length = d →
      o₁.length = e → o₂.length = f →
      (Plan.W (K := K) (T' : Plan B (n + d) (e + f)) (i₁ ++ i₂) β (o₁ ++ o₂)) =
        asum A (fun α => T.W i₁ α o₁ * κ.ker i₂ α β o₂)
  | .invoke (A := A) (B := B) (n := n) (e := e) (d := d) (f := f) κ v, T' =>
    ∀ (i₁ i₂ o₁ o₂ : List Bool) (β : Asn B), i₁.length = n → i₂.length = d →
      o₁.length = e → o₂.length = f →
      (Plan.W (K := K) (T' : Plan B (n + d) (e + f)) (i₁ ++ i₂) β (o₁ ++ o₂)) =
        asum A (fun α => v.W i₁ α o₁ * κ.ker i₂ α β o₂)
  | .split (A := A) (B := B) (n := n) (e := e) T, LR =>
    ∀ (i o : List Bool) (αA : Asn A) (αB : Asn B), i.length = n → o.length = e →
      (Plan.W (K := K) T i (Asn.mk2 αA αB) o) =
        bitsum (mid A n) (fun j =>
          (LR : Plan A n (mid A n) × Plan B (mid A n) e).1.W i αA j * LR.2.W j αB o)
  | .read (A := A) (n := n) (e := e) T, D =>
    ∀ (i o : List Bool) (α : Asn A), i.length = n → o.length = e →
      ((D : Circ (n + A.neg)).amp (bits α.1 ++ o) (i ++ bits α.2) : K) = T.W i α o

/-- Weakest precondition of a rule body: every subcall reply meets its specification. -/
def Prog.WP {α : Type} : Prog α → (α → Prop) → Prop
  | .ret a, Q => Q a
  | .call c k, Q => ∀ r, Cmd.Spec (K := K) c r → (k r).WP Q

/-- **Soundness of runs**: if every rule establishes its specification, so does every run. -/
theorem Runs.sound (hrule : ∀ c : Cmd, c.rule.WP (K := K) (Cmd.Spec (K := K) c)) :
    ∀ {α : Type} {p : Prog α} {a : α}, Runs p a → ∀ Q, p.WP (K := K) Q → Q a := by
  intro α p a hr
  induction hr with
  | ret a => intro Q h; exact h
  | call c k r a _ _ ih₁ ih₂ =>
    intro Q h
    exact ih₂ Q (h r (ih₁ _ (hrule c)))

/-! ## Sums -/

omit [GateInterp K] in
theorem bitsum_asum_comm (n : Nat) (A : Ty) (F : List Bool → Asn A → K) :
    bitsum n (fun j => asum A (fun α => F j α)) = asum A (fun α => bitsum n (fun j => F j α)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [bitsum]
    rw [ih (fun j => F (false :: j)), ih (fun j => F (true :: j)), ← asum_add]

omit [GateInterp K] in
theorem bitsum_csum_comm (n : Nat) (Γ : Ctx) (F : List Bool → CAsn Γ → K) :
    bitsum n (fun j => csum Γ (fun γ => F j γ)) = csum Γ (fun γ => bitsum n (fun j => F j γ)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [bitsum]
    rw [ih (fun j => F (false :: j)), ih (fun j => F (true :: j)), ← csum_add]

omit [GateInterp K] in
/-- Every list of length `a + b` splits. -/
theorem exists_split (l : List Bool) {a b : Nat} (h : l.length = a + b) :
    ∃ l₁ l₂ : List Bool, l = l₁ ++ l₂ ∧ l₁.length = a ∧ l₂.length = b :=
  ⟨l.take a, l.drop a, (List.take_append_drop a l).symm, len_take h (by omega), len_drop h rfl⟩

/-! ## Fixed relabellings on appended lists -/

theorem W_pre_swap {B : Ty} {a b k e : Nat} (h : a + b = k) (T : Plan B k e) {x y : List Bool}
    (hx : x.length = a) (hy : y.length = b) (β : Asn B) (o : List Bool) :
    ((Plan.pre (.swap a b h) T).W (x ++ y) β o : K) = T.W (y ++ x) β o := by
  rw [Plan.W_pre (IsPerm.swap a b k h) T (by simp; omega)]
  simp only [List.drop_left' hx, List.take_left' hx]

theorem W_post_swap {B : Ty} {a b k n : Nat} (h : a + b = k) (T : Plan B n k) {x y : List Bool}
    (hx : x.length = a) (hy : y.length = b) (i : List Bool) (β : Asn B) :
    ((Plan.post T (.swap a b h)).W i β (y ++ x) : K) = T.W i β (x ++ y) := by
  rw [Plan.W_post (IsPerm.swap a b k h) T i β (by simp; omega)]
  simp only [List.drop_left' hy, List.take_left' hy]

theorem W_pre_idswap {B : Ty} {a b c k e : Nat} (h : a + (b + c) = k) (T : Plan B k e)
    {x y z : List Bool} (hx : x.length = a) (hy : y.length = b) (hz : z.length = c) (β : Asn B)
    (o : List Bool) :
    ((Plan.pre (.par (.id a) (.swap b c rfl) h) T).W (x ++ (y ++ z)) β o : K) =
      T.W (x ++ (z ++ y)) β o := by
  rw [Plan.W_pre (IsPerm.par h (IsPerm.id a) (IsPerm.swap b c _ rfl)) T (by simp; omega)]
  simp only [List.drop_left' hx, List.take_left' hx, List.drop_left' hy, List.take_left' hy]

theorem W_post_idswap {B : Ty} {a b c k n : Nat} (h : a + (b + c) = k) (T : Plan B n k)
    {x y z : List Bool} (hx : x.length = a) (hy : y.length = b) (hz : z.length = c)
    (i : List Bool) (β : Asn B) :
    ((Plan.post T (.par (.id a) (.swap b c rfl) h)).W i β (x ++ (z ++ y)) : K) =
      T.W i β (x ++ (y ++ z)) := by
  rw [Plan.W_post (IsPerm.par h (IsPerm.id a) (IsPerm.swap b c _ rfl)) T i β (by simp; omega)]
  simp only [List.drop_left' hx, List.take_left' hx, List.drop_left' hz, List.take_left' hz]

theorem W_pre_swapid {B : Ty} {a b c k e : Nat} (h : (a + b) + c = k) (T : Plan B k e)
    {x y z : List Bool} (hx : x.length = a) (hy : y.length = b) (hz : z.length = c) (β : Asn B)
    (o : List Bool) :
    ((Plan.pre (.par (.swap a b rfl) (.id c) h) T).W ((x ++ y) ++ z) β o : K) =
      T.W ((y ++ x) ++ z) β o := by
  have hxy : (x ++ y).length = a + b := by simp; omega
  rw [Plan.W_pre (IsPerm.par h (IsPerm.swap a b _ rfl) (IsPerm.id c)) T (by simp; omega)]
  simp only [List.drop_left' hxy, List.take_left' hxy, List.drop_left' hx, List.take_left' hx]

theorem W_post_swapid {B : Ty} {a b c k n : Nat} (h : (a + b) + c = k) (T : Plan B n k)
    {x y z : List Bool} (hx : x.length = a) (hy : y.length = b) (hz : z.length = c)
    (i : List Bool) (β : Asn B) :
    ((Plan.post T (.par (.swap a b rfl) (.id c) h)).W i β ((y ++ x) ++ z) : K) =
      T.W i β ((x ++ y) ++ z) := by
  have hyx : (y ++ x).length = a + b := by simp; omega
  rw [Plan.W_post (IsPerm.par h (IsPerm.swap a b _ rfl) (IsPerm.id c)) T i β (by simp; omega)]
  simp only [List.drop_left' hyx, List.take_left' hyx, List.drop_left' hy, List.take_left' hy]

/-- `pre` with a list acting on the first block only. -/
theorem W_pre_par {B : Ty} {n d e : Nat} (P : Circ n) (T : Plan B (n + d) e) {x y : List Bool}
    (hx : x.length = n) (hy : y.length = d) (β : Asn B) (o : List Bool) :
    ((Plan.pre (.par P (.id d) rfl) T).W (x ++ y) β o : K) =
      bitsum n (fun j => T.W (j ++ y) β o * P.amp j x) := by
  show bitsum (n + d) (fun j => Plan.W (K := K) T j β o * (Circ.par P (.id d) rfl).amp j (x ++ y)) = _
  rw [bitsum_append]
  refine bitsum_congr (fun j hj => ?_)
  refine bitsum_delta (K := K) y hy (fun z => T.W (j ++ z) β o * P.amp j x) _ (fun z hz => ?_)
  rw [amp_par_append _ _ _ hj hx, amp_id]
  by_cases e : z = y
  · subst e; simp
  · simp [e]

/-- `post` with a list acting on the first block only. -/
theorem W_post_par {B : Ty} {n e f : Nat} (P : Circ e) (T : Plan B n (e + f)) (i : List Bool)
    (β : Asn B) {x y : List Bool} (hx : x.length = e) (hy : y.length = f) :
    ((Plan.post T (.par P (.id f) rfl)).W i β (x ++ y) : K) =
      bitsum e (fun j => P.amp x j * T.W i β (j ++ y)) := by
  show bitsum (e + f) (fun j => Circ.amp (K := K) (Circ.par P (.id f) rfl) (x ++ y) j * T.W i β j) = _
  rw [bitsum_append]
  refine bitsum_congr (fun j hj => ?_)
  refine bitsum_delta (K := K) y hy (fun z => P.amp x j * T.W i β (j ++ z)) _ (fun z hz => ?_)
  rw [amp_par_append _ _ _ hx hj, amp_id]
  by_cases e : z = y
  · subst e; simp
  · simp [e, Ne.symm e]

end

end Qif
