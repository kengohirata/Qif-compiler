import QifProof.Machine.Spec

/-!
# Soundness of application (`docs/operational-semantics.tex` §4.2)

`apRule_wp`: the application rule establishes the specification of `ap f v`,
`W(T) = Σ_α W(v)(α) · W(f)(α ⊸ β)`, for each of the five kinds of code:

* a source closure `lam t ρ`: evaluation of the body in `v, ρ` (`ap_lam`);
* a named gate: the read argument followed by the gate on the ordinary positions, with the
  interpreted matrix read off the bit images of basis states (`ap_prim`, `amp_gate_bits`);
* a register regrouping: the identity on bit strings (`ap_castv`, via `flat_eq_iff`);
* an exposed closure `h_f`: `post(L, π ∘ read_F(R))` with `(L, R) = split(ap(f, v))`
  (`ap_exposed`);
* the formal closure `quote_{A ⊸ B}`: read the argument, re-quote the result (`ap_formal`).

The gate names stay uninterpreted: everything holds for an arbitrary `[GateInterp K]`.
-/

namespace Qif
open Basis Circ

section
variable {K : Type} [Scalar K] [GateInterp K]

namespace SoundAp

theorem W_pre_seq {B : Ty} {n e : Nat} (P₁ P₂ : Circ n) (T : Plan B n e) (i : List Bool)
    (β : Asn B) (o : List Bool) :
    ((Plan.pre (.seq P₁ P₂) T).W i β o : K) = (Plan.pre P₁ (.pre P₂ T)).W i β o := by
  show bitsum n (fun j => Plan.W (K := K) T j β o * bitsum n (fun z => P₂.amp j z * P₁.amp z i)) =
    bitsum n (fun z => bitsum n (fun j => Plan.W (K := K) T j β o * P₂.amp j z) * P₁.amp z i)
  rw [show (fun j => Plan.W (K := K) T j β o * bitsum n (fun z => P₂.amp j z * P₁.amp z i)) =
      (fun j => bitsum n (fun z => Plan.W (K := K) T j β o * (P₂.amp j z * P₁.amp z i))) from
    funext fun j => bitsum_mul_left _ _ _]
  rw [bitsum_comm]
  refine bitsum_congr (fun z _ => ?_)
  rw [bitsum_mul_right]
  refine bitsum_congr (fun j _ => ?_)
  rw [Lean.Grind.Semiring.mul_assoc]

theorem W_post_seq {B : Ty} {n e : Nat} (Q₁ Q₂ : Circ e) (T : Plan B n e) (i : List Bool)
    (β : Asn B) (o : List Bool) :
    ((Plan.post T (.seq Q₁ Q₂)).W i β o : K) = (Plan.post (.post T Q₁) Q₂).W i β o := by
  show bitsum e (fun j => bitsum e (fun z => Q₂.amp o z * Q₁.amp z j) * Plan.W (K := K) T i β j) =
    bitsum e (fun z => Q₂.amp o z * bitsum e (fun j => Q₁.amp z j * Plan.W (K := K) T i β j))
  rw [show (fun j => bitsum e (fun z => Q₂.amp o z * Q₁.amp z j) * Plan.W (K := K) T i β j) =
      (fun j => bitsum e (fun z => Q₂.amp o z * Q₁.amp z j * Plan.W (K := K) T i β j)) from
    funext fun j => bitsum_mul_right _ _ _]
  rw [bitsum_comm]
  refine bitsum_congr (fun z _ => ?_)
  rw [bitsum_mul_left]
  refine bitsum_congr (fun j _ => ?_)
  rw [Lean.Grind.Semiring.mul_assoc]

theorem W_pre_par' {B : Ty} {a c N e : Nat} (P : Circ a) (h : a + c = N) (T : Plan B N e)
    {x y : List Bool} (hx : x.length = a) (hy : y.length = c) (β : Asn B) (o : List Bool) :
    ((Plan.pre (.par P (.id c) h) T).W (x ++ y) β o : K) =
      bitsum a (fun j => T.W (j ++ y) β o * P.amp j x) := by
  subst h; exact W_pre_par P T hx hy β o

theorem W_post_par' {B : Ty} {a c N n : Nat} (P : Circ a) (h : a + c = N) (T : Plan B n N)
    (i : List Bool) (β : Asn B) {x y : List Bool} (hx : x.length = a) (hy : y.length = c) :
    ((Plan.post T (.par P (.id c) h)).W i β (x ++ y) : K) =
      bitsum a (fun j => P.amp x j * T.W i β (j ++ y)) := by
  subst h; exact W_post_par P T i β hx hy

/-- Application of a source closure. -/
theorem ap_lam {A B : Ty} {Γ : Ctx} {n e d r : Nat} (t : Term .q (A :: Γ) B)
    (h : t.injFree = true) (ρ : Env Γ n e) (v : Val A d r) (T : Plan B (d + n) (r + e))
    (hT : Cmd.Spec (K := K) (.eval t h (.cons v ρ rfl rfl)) T) :
    Cmd.Spec (K := K) (.ap (.lam t h ρ) v) T := by
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  simp only [Cmd.Spec] at hT
  rw [hT _ _ β (by simp; omega) (by simp; omega)]
  simp only [csum, Val.W, Env.W, sem, split_append, List.take_left' h₁, List.take_left' h₃,
    List.drop_left' h₁, List.drop_left' h₃]
  refine asum_congr (fun α => ?_)
  rw [csum_mul_left]
  refine csum_congr (fun γ => ?_)
  rw [Lean.Grind.Semiring.mul_assoc]

omit [Scalar K] [GateInterp K] in
theorem app_eq_app_iff {s₁ t₁ s₂ t₂ : List Bool} (h : s₁.length = s₂.length) :
    s₁ ++ t₁ = s₂ ++ t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ :=
  ⟨fun e => List.append_inj e h, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

omit [GateInterp K] in
theorem ite_mul_left' {l : List Bool} (j : List Bool) (X Y : K) :
    (if j = l then X else 0) * Y = if j = l then X * Y else 0 := by
  by_cases h : j = l <;> simp [h]

/-- Application of the formal input closure (p. 9). -/
theorem ap_formal (A B : Ty) {d r : Nat} (v : Val A d r) (D : Circ (d + A.neg))
    (hD : Cmd.Spec (K := K) (.read (.ret v)) D) :
    Cmd.Spec (K := K) (.ap (.formal A B) v) (formalApply A B v D) := by
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  simp only [Cmd.Spec] at hD
  have hv := v.inv
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split i₂ h₂
  obtain ⟨c, z, rfl, hc, hz⟩ := exists_split o₂ h₄
  obtain ⟨α₀, hα₁, hα₂⟩ := exists_asn A hc ha
  subst hα₁ hα₂
  -- the right-hand side
  have rhs : ∀ α : Asn A, (v.W i₁ α o₁ * (Val.formal A B).W (bits α₀.2 ++ b) (Asn.arrMk α β)
      (bits α₀.1 ++ z) : K) = if bits α.1 = bits α₀.1 ∧ bits α.2 = bits α₀.2 then
        v.W i₁ α o₁ * (if bits β.1 = b ∧ bits β.2 = z then 1 else 0) else 0 := by
    intro α
    show v.W i₁ α o₁ * (if bits (append α.2 β.1) = bits α₀.2 ++ b ∧
      bits (append α.1 β.2) = bits α₀.1 ++ z then 1 else 0) = _
    simp only [bits_append, app_eq_app_iff (s₁ := bits α.2) (s₂ := bits α₀.2) (by simp),
      app_eq_app_iff (s₁ := bits α.1) (s₂ := bits α₀.1) (by simp)]
    by_cases p : bits α.1 = bits α₀.1 <;> by_cases q : bits α.2 = bits α₀.2 <;> simp [p, q]
  rw [asum_congr rhs, asum_bits_ite α₀]
  -- the left-hand side
  show (Plan.pre (.seq (.par D (.id B.pos) _) (.swap (A.pos + r) B.pos _))
    (.post (.keep (A.pos + r) (.ret (Val.quote B)) _ _)
      (.seq (.swap B.neg (A.pos + r) _) (.par (.swap A.pos r rfl) (.id B.neg) _)))).W
        (i₁ ++ (bits α₀.2 ++ b)) β (o₁ ++ (bits α₀.1 ++ z)) = _
  rw [W_pre_seq, ← List.append_assoc i₁ (bits α₀.2) b,
    W_pre_par' D _ _ (by simp [len_ports]; omega) hb]
  rw [bitsum_delta (K := K) (bits α₀.1 ++ o₁) (by rw [List.length_append, bits_pos_length, h₃]; omega)
    (fun j => (if bits β.1 = b ∧ bits β.2 = z then 1 else 0) * D.amp j (i₁ ++ bits α₀.2)) _
    (fun j hj => ?_)]
  · rw [hD i₁ o₁ α₀ h₁ h₃, Plan.W_ret, Lean.Grind.CommSemiring.mul_comm]
  · rw [W_pre_swap _ _ (by omega) hb, W_post_seq, ← List.append_assoc o₁ (bits α₀.1) z,
      W_post_swapid _ _ (by simp [len_ports]) h₃ hz, W_post_swap _ _ hz (by simp [len_ports]; omega),
      Plan.W_keep _ _ _ hb hz, Plan.W_ret, Val.W_quote B hb hz β, ite_mul_left']

omit [GateInterp K] in
theorem bitsum_cast' {n m : Nat} (h : n = m) (f : List Bool → K) : bitsum n f = bitsum m f := by
  subst h; rfl

theorem W_keep_nil {A : Ty} {n e n' e' k : Nat} (T : Plan A n e) (hn : n + k = n')
    (he : e + k = e') {i₁ i₂ o : List Bool} (h₁ : i₁.length = n) (h₂ : e = 0) (α : Asn A) :
    ((Plan.keep k T hn he).W (i₁ ++ i₂) α o : K) = if i₂ = o then T.W i₁ α [] else 0 := by
  have := Plan.W_keep (K := K) T hn he (i₁ := i₁) (i₂ := i₂) (o₁ := []) (o₂ := o) h₁
    (by simp; omega) α
  simpa using this

omit [Scalar K] in
theorem tyMat_eq (g : Gate) (b a : Basis (g.ty.ports true)) :
    (Gate.tyMat g b a : K) =
      GateInterp.gmat g ((Gate.ports_ty g).1 ▸ b) ((Gate.ports_ty g).1 ▸ a) := by
  cases g <;> rfl

/-- A named gate on the bit images of basis states is its interpreted matrix. -/
theorem amp_gate_bits (g : Gate) (b a : Basis (g.ty.ports true)) :
    ((Circ.gate g rfl).amp (bits b) (bits a) : K) = Gate.tyMat g b a := by
  rw [tyMat_eq, ← bits_cast (Gate.ports_ty g).1 b, ← bits_cast (Gate.ports_ty g).1 a]
  exact bsum2_bits_ite (allTwo_gate g) (allTwo_gate g) _ _ _

/-- Application of a named gate. -/
theorem ap_prim (g : Gate) {d r : Nat} (v : Val g.ty d r) (D : Circ (d + g.ty.neg))
    (hD : Cmd.Spec (K := K) (.read (.ret v)) D) :
    Cmd.Spec (K := K) (.ap (.prim g) v) (gateApply g v D) := by
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  simp only [Cmd.Spec] at hD
  have hv := v.inv
  have hg := Gate.cnt_ty g
  have hneg : (g.ty.ports false).length = 0 := by rw [len_ports]; exact hg.2
  have hβ : bits β.2 = [] := bits_nil_of β.2 hneg
  rw [eq_nil_of_len h₂, eq_nil_of_len h₄, List.append_nil, List.append_nil]
  -- the right-hand side
  have rhs : ∀ α : Asn g.ty, (v.W i₁ α o₁ * (Val.prim g).W [] (Asn.arrMk α β) [] : K) =
      (Circ.gate g rfl).amp (bits β.1) (bits α.1) * D.amp (bits α.1 ++ o₁) (i₁ ++ bits α.2) := by
    intro α
    rw [hD i₁ o₁ α h₁ h₃, Plan.W_ret, amp_gate_bits]
    show v.W i₁ α o₁ * (if ([] : List Bool) = [] ∧ ([] : List Bool) = [] then
      sem (.gate g) () (Asn.arrMk α β) else 0) = _
    simp only [and_self, ↓reduceIte, sem, split_append]
    exact Lean.Grind.CommSemiring.mul_comm _ _
  have e := asum_bits (K := K) g.ty
    (fun p q => (Circ.gate g rfl).amp (bits β.1) p * D.amp (p ++ o₁) (i₁ ++ q))
  rw [asum_congr rhs, e]
  simp only [bitsum_cast' hg.2, bitsum, List.append_nil]
  rw [bitsum_cast' hg.1]
  -- the left-hand side
  show (Plan.pre (.seq (D.cast _) (.par (.gate g rfl) (.id r) _))
    (.keep r (.ret (Val.quote g.ty)) _ _)).W i₁ β o₁ = _
  rw [W_pre_seq]
  show bitsum (d + 0) (fun z => Plan.W (K := K) (Plan.pre (.par (.gate g rfl) (.id r) _)
    (.keep r (.ret (Val.quote g.ty)) _ _)) z β o₁ * (D.cast _).amp z i₁) = _
  simp only [amp_cast]
  rw [bitsum_cast' (show d + 0 = g.arity + r by omega), bitsum_append]
  refine bitsum_congr (fun z₁ hz₁ => ?_)
  refine bitsum_delta (K := K) o₁ h₃
    (fun z₂ => (Circ.gate g rfl).amp (bits β.1) z₁ * D.amp (z₁ ++ z₂) i₁) _ (fun z₂ hz₂ => ?_)
  rw [W_pre_par' _ _ _ hz₁ hz₂]
  rw [bitsum_delta (K := K) (bits β.1) (by rw [bits_pos_length]; exact hg.1)
    (fun w => if z₂ = o₁ then (Circ.gate g rfl).amp w z₁ else 0) _ (fun w hw => ?_)]
  · by_cases h : z₂ = o₁
    · subst h; simp
    · simp [h]
  · rw [W_keep_nil _ _ _ (by omega) hg.2, Plan.W_ret, Val.W_quote g.ty (by omega) (by simp; omega),
      hβ]
    by_cases h : z₂ = o₁ <;> by_cases h' : w = bits β.1
    · subst h h'; simp
    · simp [h, h', Ne.symm h']
    · simp [h]
    · simp [h]

omit [Scalar K] [GateInterp K] in
theorem prod_allTwo : {xs : Ports} → AllTwo xs → xs.prod = 2 ^ xs.length
  | [], _ => rfl
  | d :: xs, h => by
    have hd : d = 2 := h d (by simp)
    subst hd
    rw [List.prod_cons, prod_allTwo h.tail, List.length_cons, Nat.pow_succ, Nat.mul_comm]

omit [Scalar K] [GateInterp K] in
/-- On qubit wires, flat indices agree exactly when the bit images do. -/
theorem flat_eq_iff : {xs ys : Ports} → AllTwo xs → AllTwo ys → xs.length = ys.length →
    (x : Basis xs) → (y : Basis ys) → (Basis.flat x = Basis.flat y ↔ bits x = bits y)
  | [], [], _, _, _, _, _ => by simp [Basis.flat]
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | d :: xs, d' :: ys, hx, hy, hl, (i, b), (j, c) => by
    have hd : d = 2 := hx d (by simp)
    have hd' : d' = 2 := hy d' (by simp)
    subst hd hd'
    have hl' : xs.length = ys.length := by simpa using hl
    have ih := flat_eq_iff hx.tail hy.tail hl' b c
    have hP : xs.prod = ys.prod := by rw [prod_allTwo hx.tail, prod_allTwo hy.tail, hl']
    have hb := Basis.flat_lt b
    have hc := Basis.flat_lt c
    rw [hP] at hb
    simp only [Basis.flat, bits_cons, List.cons.injEq]
    rw [← ih, hP]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp <;> omega

/-- Application of a register regrouping. -/
theorem ap_castv (a b : Ty) (h : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true)
    {d r : Nat} (v : Val a d r) (D : Circ (d + a.neg))
    (hD : Cmd.Spec (K := K) (.read (.ret v)) D) :
    Cmd.Spec (K := K) (.ap (.castv a b h ha hb) v) (castApply h ha hb v D) := by
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  simp only [Cmd.Spec] at hD
  have hv := v.inv
  have e₁ : a.pos = b.pos := Ty.cnt_of_norm h true
  have e₂ : a.neg = 0 := Ty.neg_of_fo a (Bool.and_right ha)
  have e₃ : b.neg = 0 := Ty.neg_of_fo b (Bool.and_right hb)
  have hβ : bits β.2 = [] := bits_nil_of β.2 (by rw [len_ports]; exact e₃)
  rw [eq_nil_of_len h₂, eq_nil_of_len h₄, List.append_nil, List.append_nil]
  obtain ⟨α₀, hα₁, hα₂⟩ := exists_asn a (p := bits β.1) (q := [])
    (by rw [bits_pos_length]; exact e₁.symm) (by simp; omega)
  -- the right-hand side
  have rhs : ∀ α : Asn a, (v.W i₁ α o₁ * (Val.castv a b h ha hb).W [] (Asn.arrMk α β) [] : K) =
      if bits α.1 = bits α₀.1 ∧ bits α.2 = bits α₀.2 then v.W i₁ α o₁ else 0 := by
    intro α
    show v.W i₁ α o₁ * (if ([] : List Bool) = [] ∧ ([] : List Bool) = [] then
      sem (.cast a b h ha hb) () (Asn.arrMk α β) else 0) = _
    simp only [and_self, ↓reduceIte, sem, split_append]
    have c1 : Basis.flat β.1 = Basis.flat α.1 ↔ bits α.1 = bits α₀.1 := by
      rw [flat_eq_iff (Ty.allTwo b true) (Ty.allTwo a true)
        (by rw [len_ports, len_ports]; exact e₁.symm), hα₁]
      exact eq_comm
    have c2 : Basis.flat α.2 = Basis.flat β.2 ↔ bits α.2 = bits α₀.2 := by
      rw [flat_eq_iff (Ty.allTwo a false) (Ty.allTwo b false)
        (by rw [len_ports, len_ports]; exact e₂.trans e₃.symm), hα₂, hβ,
        bits_nil_of α.2 (by rw [len_ports]; exact e₂)]
    simp only [c1, c2]
    split <;> simp
  rw [asum_congr rhs, asum_bits_ite α₀]
  have hD₀ := hD i₁ o₁ α₀ h₁ h₃
  rw [Plan.W_ret, hα₁, hα₂, List.append_nil] at hD₀
  rw [← hD₀]
  -- the left-hand side
  show bitsum (d + 0) (fun z => Plan.W (K := K) (Plan.keep r (.ret (Val.quote b)) _ _) z β o₁ *
    (D.cast _).amp z i₁) = _
  simp only [amp_cast]
  rw [bitsum_cast' (show d + 0 = b.pos + r by omega), bitsum_append]
  rw [bitsum_delta (K := K) (bits β.1) (by simp [len_ports]) (fun z₁ => D.amp (z₁ ++ o₁) i₁) _
    (fun z₁ hz₁ => ?_)]
  rw [bitsum_delta (K := K) o₁ h₃ (fun z₂ => if z₁ = bits β.1 then D.amp (z₁ ++ z₂) i₁ else 0) _
    (fun z₂ hz₂ => ?_)]
  rw [W_keep_nil _ _ _ hz₁ e₃, Plan.W_ret, Val.W_quote b hz₁ (by simp; omega), hβ]
  by_cases p : z₂ = o₁ <;> by_cases q : z₁ = bits β.1
  · subst p q; simp
  · simp [p, q, Ne.symm q]
  · simp [p]
  · simp [p]

omit [Scalar K] [GateInterp K] in
theorem mid_exposed {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
    (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r) :
    mid A (d + n) = r + e := by
  have hf := f.inv
  have hv := v.inv
  have h₀ := Ty.neg_of_fo F hF
  widths

/-- Application of an exposed closure (p. 7): `post(L, π ∘ read_F(R))`. -/
theorem ap_exposed {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
    (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r)
    (P : Plan (.seq A F) (d + n) (r + e')) (hP : Cmd.Spec (K := K) (.ap f v) P)
    (LR : Plan A (d + n) (mid A (d + n)) × Plan F (mid A (d + n)) (r + e'))
    (hLR : Cmd.Spec (K := K) (.split P) LR)
    (D : Circ (mid A (d + n) + F.neg)) (hD : Cmd.Spec (K := K) (.read LR.2) D) :
    Cmd.Spec (K := K) (.ap (.exposed hF f he) v) (exposeApply hF f he v LR.1 D) := by
  intro i₁ i₂ o₁ o₂ β h₁ h₂ h₃ h₄
  simp only [Cmd.Spec] at hP hLR hD
  have h₀ := Ty.neg_of_fo F hF
  have hm := mid_exposed hF f he v
  obtain ⟨oa, ob, rfl, hoa, hob⟩ := exists_split o₂ (a := e') (b := F.pos) (by omega)
  obtain ⟨φ₀, hφ₁, hφ₂⟩ := exists_asn F (p := ob) (q := []) hob (by simp; omega)
  have hnil : ∀ φ : Asn F, bits φ.2 = [] := fun φ => bits_nil_of φ.2 (by rw [len_ports]; exact h₀)
  -- the right-hand side
  have rhs : ∀ α : Asn X, (v.W i₁ α o₁ * (Val.exposed hF f he).W i₂ (Asn.arrMk α β) (oa ++ ob) : K) =
      v.W i₁ α o₁ * f.W i₂ (Asn.arrMk α (Asn.mk2 β φ₀ : Asn (.seq A F))) oa := by
    intro α
    congr 1
    show asum F (fun φ => if bits φ.1 = (oa ++ ob).drop e' then
      f.W i₂ (assoc (append (Asn.arrMk α β).1 φ.1), assoc (append (Asn.arrMk α β).2 φ.2))
        ((oa ++ ob).take e') else 0) = _
    rw [List.drop_left' hoa, List.take_left' hoa]
    have e₁ := asum_bits_ite (K := K) φ₀ (fun φ =>
      f.W i₂ (assoc (append (Asn.arrMk α β).1 φ.1), assoc (append (Asn.arrMk α β).2 φ.2)) oa)
    rw [← hφ₁]
    refine (asum_congr (fun φ => ?_)).trans (e₁.trans ?_)
    · simp only [hnil φ, hnil φ₀, and_true]
    · simp only [Basis.assoc_append]; rfl
  rw [asum_congr rhs, ← hP i₁ i₂ o₁ oa (Asn.mk2 β φ₀) h₁ h₂ h₃ hoa,
    hLR (i₁ ++ i₂) (o₁ ++ oa) β φ₀ (by simp; omega) (by simp; omega)]
  -- the left-hand side
  show (Plan.post (LR.1.cast rfl _) (.seq (D.cast _) (.swap F.pos (r + e') _))).W (i₁ ++ i₂) β
    (o₁ ++ (oa ++ ob)) = _
  rw [W_post_seq, ← List.append_assoc o₁ oa ob, W_post_swap _ _ hob (by simp; omega)]
  show bitsum (r + e) (fun j => Circ.amp (K := K) (D.cast _) (ob ++ (o₁ ++ oa)) j *
    Plan.W (K := K) (LR.1.cast rfl _) (i₁ ++ i₂) β j) = _
  simp only [amp_cast, Plan.W_cast]
  rw [bitsum_cast' hm]
  refine bitsum_congr (fun j hj => ?_)
  rw [← hD j (o₁ ++ oa) φ₀ (by omega) (by simp; omega), hφ₁, hφ₂, List.append_nil,
    Lean.Grind.CommSemiring.mul_comm]

end SoundAp

open SoundAp in
/-- **Soundness of application (2)** for the five kinds of code: source closures, named
gates, register regroupings, exposed closures and formal input closures. -/
theorem apRule_wp {A B : Ty} {n e d r : Nat} (f : Val (.arr A B) n e) (v : Val A d r) :
    (apRule f v).WP (K := K) (Cmd.Spec (K := K) (.ap f v)) := by
  cases f with
  | lam t h ρ => intro T hT; exact ap_lam t h ρ v T hT
  | prim g => intro D hD; exact ap_prim g v D hD
  | castv _ _ h ha hb => intro D hD; exact ap_castv _ _ h ha hb v D hD
  | exposed hF f he =>
    intro P hP LR hLR D hD; exact ap_exposed hF f he v P hP LR hLR D hD
  | formal _ _ => intro D hD; exact ap_formal _ _ v D hD


end

end Qif
