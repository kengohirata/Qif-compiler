import QifProof.Circuit.Semantics
import QifProof.Linear.Block

/-!
# Lemma 1: the negative-port closure macro

`Qif.Circuit.closeFirst U` emits `U_{data,s} ; U†_{data,t} ; SWAP_{s,t} ; U_{data,t}`
(`qif-machine.tex`, eq. (4)) with explicit block-swap routing.  Headline results:

* `Circuit.closeFirst_denote` (**Lemma 1**): if the closed input of `U` cannot signal to its closed
  output (`Mat.NonSignal`, eq. (3)), then `⟦closeFirst U⟧ = F ⊗ I_s ⊗ I_t` with
  `F = Σᵢ U_{ii} = Mat.ptrace1 ⟦U⟧`, exactly, on all inputs (including entangled borrowed wires).
* `Circuit.closeFirst_ptrace1_unitary`: consequently `F` is unitary.
* `Circuit.closeFirst_swapThen`: the swap-type instance `U = (I ⊗ G) ∘ SWAP` satisfies (3) and its
  closure is `G ⊗ I ⊗ I`.

Proof outline (`Mat.close_comm` … `Mat.close_core`): from unitarity and (3) in block form
(`U_{pj}† U_{ql} = δ_{jl} B_{pq}`) one gets `U_{qi} U_{lj}† = δ_{ql} U_{pi} U_{pj}†` (the operator
`h(E_{ij})` of the paper) and `h(E_{ij}) U_{kl} = δ_{jl} U_{ki}`; the macro's entries are
`Σ_k U_{bk} U_{ma}† U_{kl}` (`Mat.closeMat_apply`), which collapse to `δ_{bm} δ_{al} F`.
-/

namespace Qif

open Mat

namespace Mat

section Close
variable {K : Type} [Scalar K] {w : Nat} {xs ys zs : Ports}

/-! ### The layout of `closeFirst` -/

/-- Step 1 of `closeFirst`: `data s t ↦ s t data`. -/
def cl1 : Mat K (xs ++ [w, w]) (w :: w :: xs) := bswapMat xs [w, w]
/-- Step 2: `s t data ↦ s data t`. -/
def cl2 : Mat K (w :: w :: xs) (w :: (xs ++ [w])) := id [w] ⊗ₖ bswapMat [w] xs
/-- Step 3: `U` on `(s, data)`. -/
def cl3 (V : Mat K (w :: xs) (w :: ys)) : Mat K (w :: (xs ++ [w])) (w :: (ys ++ [w])) :=
  V ⊗ₖ id [w]
/-- Step 4: `s data' t ↦ s t data'`. -/
def cl4 : Mat K (w :: (ys ++ [w])) (w :: w :: ys) := id [w] ⊗ₖ bswapMat ys [w]
/-- Step 5: `U†` on `(t, data')`. -/
def cl5 (V : Mat K (w :: xs) (w :: ys)) : Mat K (w :: w :: ys) (w :: w :: xs) := id [w] ⊗ₖ V†
/-- Step 6: `SWAP` on `(s, t)`. -/
def cl6 : Mat K (w :: w :: xs) (w :: w :: xs) := bswapMat [w] [w] ⊗ₖ id xs
/-- Step 7: `U` on `(t, data)`. -/
def cl7 (V : Mat K (w :: xs) (w :: ys)) : Mat K (w :: w :: xs) (w :: w :: ys) := id [w] ⊗ₖ V
/-- Step 8: `s t data' ↦ data' s t`. -/
def cl8 : Mat K (w :: w :: ys) (ys ++ [w, w]) := bswapMat [w, w] ys

/-- The matrix of `closeFirst`, with each step's wire list fixed syntactically
(`closeFirst_denote_eq` is `rfl`). -/
def closeMat (V : Mat K (w :: xs) (w :: ys)) : Mat K (xs ++ [w, w]) (ys ++ [w, w]) :=
  cl8 ⬝ cl7 V ⬝ cl6 ⬝ cl5 V ⬝ cl4 ⬝ cl3 V ⬝ cl2 ⬝ cl1

theorem mul_cl1 (X : Mat K (w :: w :: xs) zs) (z : Basis zs) (x : Basis xs) (l m : Fin w) :
    (X ⬝ cl1) z (Basis.append x ((l, (m, ())) : Basis [w, w])) =
      X z ((l, (m, x)) : Basis (w :: w :: xs)) :=
  (mul_ofFun_apply X (Basis.bswap (xs := xs) (ys := [w, w])) z _).trans
    (congrArg (X z) (Basis.bswap_append x _))

theorem mul_cl2 (X : Mat K (w :: (xs ++ [w])) zs) (z : Basis zs) (x : Basis xs) (l m : Fin w) :
    (X ⬝ cl2) z ((l, (m, x)) : Basis (w :: w :: xs)) =
      X z ((l, Basis.append x ((m, ()) : Basis [w])) : Basis (w :: (xs ++ [w]))) := by
  show bsum (w :: (xs ++ [w])) (fun q => X z q *
    ((id [w] : Mat K [w] [w]) (q.1, ()) (l, ()) *
      (bswapMat [w] xs : Mat K ([w] ++ xs) (xs ++ [w])) q.2
        (Basis.append ((m, ()) : Basis [w]) x))) = _
  simp only [bswapMat, ofFun_apply, Basis.bswap_append, id_apply]
  rw [bsum_cons]
  simp only [Prod.mk.injEq, and_true, K_mul_ite, K_mul_one, K_mul_zero, bsum_ite_eq', fsum_ite_eq]

theorem mul_id_kron_apply {u : Nat} {as bs : Ports} (X : Mat K (u :: bs) zs) (A : Mat K as bs)
    (z : Basis zs) (i : Fin u) (p : Basis as) :
    (X ⬝ (id [u] ⊗ₖ A : Mat K ([u] ++ as) ([u] ++ bs))) z ((i, p) : Basis (u :: as)) =
      bsum bs (fun q => X z ((i, q) : Basis (u :: bs)) * A q p) := by
  show bsum (u :: bs) (fun q => X z q * ((id [u] : Mat K [u] [u]) (q.1, ()) (i, ()) * A q.2 p)) = _
  rw [bsum_cons]
  simp only [id_apply, Prod.mk.injEq, and_true, K_ite_mul, K_one_mul, K_zero_mul, K_mul_ite,
    K_mul_zero]
  rw [fsum_congr (fun _ => bsum_ite_const _ _ _), fsum_ite_eq]

theorem mul_id_kron_ofFun {u : Nat} {as bs : Ports} (X : Mat K (u :: bs) zs)
    (σ : Basis as → Basis bs) (z : Basis zs) (i : Fin u) (p : Basis as) :
    (X ⬝ (id [u] ⊗ₖ ofFun σ : Mat K ([u] ++ as) ([u] ++ bs))) z ((i, p) : Basis (u :: as)) =
      X z ((i, σ p) : Basis (u :: bs)) := by
  rw [mul_id_kron_apply]
  simp only [ofFun_apply, K_mul_ite, K_mul_one, K_mul_zero, bsum_ite_eq']

theorem mul_kron_id_apply {u : Nat} {as bs : Ports} (X : Mat K (bs ++ [u]) zs) (A : Mat K as bs)
    (z : Basis zs) (p : Basis as) (t : Fin u) :
    (X ⬝ (A ⊗ₖ id [u])) z (Basis.append p ((t, ()) : Basis [u])) =
      bsum bs (fun q => X z (Basis.append q ((t, ()) : Basis [u])) * A q p) := by
  rw [mul_apply, bsum_append]
  apply bsum_congr; intro q
  simp only [kron_apply_append, bsum_single, id_apply, Prod.mk.injEq, and_true, K_mul_ite,
    K_mul_one, K_mul_zero]
  rw [fsum_ite_eq]

theorem mul_ofFun_kron_id {as bs cs : Ports} (X : Mat K (bs ++ as) zs) (σ : Basis cs → Basis bs)
    (z : Basis zs) (p : Basis cs) (r : Basis as) :
    (X ⬝ (ofFun σ ⊗ₖ id as)) z (Basis.append p r) = X z (Basis.append (σ p) r) := by
  rw [mul_apply, bsum_append]
  simp only [kron_apply_append, ofFun_apply, id_apply, K_mul_ite, K_mul_one, K_mul_zero,
    bsum_ite_eq, bsum_ite_eq']

theorem mul_cl3 (V : Mat K (w :: xs) (w :: ys)) (X : Mat K (w :: (ys ++ [w])) zs) (z : Basis zs)
    (x : Basis xs) (l m : Fin w) :
    (X ⬝ cl3 V) z ((l, Basis.append x ((m, ()) : Basis [w])) : Basis (w :: (xs ++ [w]))) =
      fsum w (fun k => bsum ys (fun y₁ =>
        X z ((k, Basis.append y₁ ((m, ()) : Basis [w])) : Basis (w :: (ys ++ [w]))) *
          V ((k, y₁) : Basis (w :: ys)) ((l, x) : Basis (w :: xs)))) := by
  refine (mul_kron_id_apply (bs := w :: ys) (u := w) X V z ((l, x) : Basis (w :: xs)) m).trans ?_
  rw [bsum_cons]
  rfl

theorem mul_cl4 (X : Mat K (w :: w :: ys) zs) (z : Basis zs) (y₁ : Basis ys) (k m : Fin w) :
    (X ⬝ cl4) z ((k, Basis.append y₁ ((m, ()) : Basis [w])) : Basis (w :: (ys ++ [w]))) =
      X z ((k, (m, y₁)) : Basis (w :: w :: ys)) :=
  (mul_id_kron_ofFun X (Basis.bswap (xs := ys) (ys := [w])) z k _).trans
    (congrArg (fun q => X z ((k, q) : Basis ([w] ++ ([w] ++ ys)))) (Basis.bswap_append y₁ _))

theorem mul_cl5 (V : Mat K (w :: xs) (w :: ys)) (X : Mat K (w :: w :: xs) zs) (z : Basis zs)
    (y₁ : Basis ys) (k m : Fin w) :
    (X ⬝ cl5 V) z ((k, (m, y₁)) : Basis (w :: w :: ys)) =
      fsum w (fun j => bsum xs (fun x₂ => X z ((k, (j, x₂)) : Basis (w :: w :: xs)) *
        star (V ((m, y₁) : Basis (w :: ys)) ((j, x₂) : Basis (w :: xs))))) := by
  refine (mul_id_kron_apply X (V†) z k ((m, y₁) : Basis (w :: ys))).trans ?_
  rw [bsum_cons]
  rfl

theorem mul_cl6 (X : Mat K (w :: w :: xs) zs) (z : Basis zs) (x₂ : Basis xs) (k j : Fin w) :
    (X ⬝ cl6) z ((k, (j, x₂)) : Basis (w :: w :: xs)) =
      X z ((j, (k, x₂)) : Basis (w :: w :: xs)) :=
  mul_ofFun_kron_id (bs := [w] ++ [w]) X (Basis.bswap (xs := [w]) (ys := [w])) z
    ((k, (j, ())) : Basis [w, w]) x₂

theorem cl8_mul (M : Mat K zs (w :: w :: ys)) (y : Basis ys) (a b : Fin w) (p : Basis zs) :
    (cl8 ⬝ M) (Basis.append y ((a, (b, ())) : Basis [w, w])) p =
      M ((a, (b, y)) : Basis (w :: w :: ys)) p :=
  (bswapMat_mul_apply (xs := [w, w]) (ys := ys) M _ p).trans
    (congrArg (fun q => M q p) (Basis.bswap_append y _))

theorem cl7_apply (V : Mat K (w :: xs) (w :: ys)) (y : Basis ys) (a b j k : Fin w)
    (x₂ : Basis xs) :
    cl7 V ((a, (b, y)) : Basis (w :: w :: ys)) ((j, (k, x₂)) : Basis (w :: w :: xs)) =
      (if a = j then 1 else 0) * V ((b, y) : Basis (w :: ys)) ((k, x₂) : Basis (w :: xs)) := by
  show (id [w] : Mat K [w] [w]) (a, ()) (j, ()) * V (b, y) (k, x₂) = _
  simp only [id_apply, Prod.mk.injEq, and_true]

/-- The entries of the closure macro:
`⟨y a b| C |x l m⟩ = (Σ_k U_{bk} U_{ma}† U_{kl}) y x`. -/
theorem closeMat_apply (V : Mat K (w :: xs) (w :: ys)) (y : Basis ys) (a b : Fin w)
    (x : Basis xs) (l m : Fin w) :
    closeMat V (Basis.append y ((a, (b, ())) : Basis [w, w]))
        (Basis.append x ((l, (m, ())) : Basis [w, w])) =
      msum w (fun k => blk V b k ⬝ (blk V m a)† ⬝ blk V k l) y x := by
  unfold closeMat
  rw [mul_cl1, mul_cl2, mul_cl3, msum_apply]
  apply fsum_congr; intro k
  rw [mul_apply]
  apply bsum_congr; intro y₁
  rw [mul_cl4, mul_cl5, mul_apply]
  congr 1
  have h : ∀ (j : Fin w) (x₂ : Basis xs),
      (cl8 ⬝ cl7 V ⬝ cl6) (Basis.append y ((a, (b, ())) : Basis [w, w]))
        ((k, (j, x₂)) : Basis (w :: w :: xs)) = (if a = j then 1 else 0) * V (b, y) (k, x₂) := by
    intro j x₂
    rw [mul_cl6, cl8_mul, cl7_apply]
  simp only [h, K_ite_mul, K_one_mul, K_zero_mul, bsum_ite_const, fsum_ite_eq', blk_apply,
    adj_apply]

/-! ### Non-signalling and the block identities of Lemma 1 -/

/-- **Non-signalling** (`qif-machine.tex`, eq. (3), with the closed wire first):
the closed input cannot signal to the closed output, `U†(a ⊗ I)U = I ⊗ b_a` for all `a`. -/
def NonSignal (V : Mat K (w :: xs) (w :: ys)) : Prop :=
  ∀ e : Mat K [w] [w], ∃ b : Mat K xs xs, V† ⬝ liftL e ⬝ V = liftR b

variable {V : Mat K (w :: xs) (w :: ys)}

theorem Unitary.blk_left (hU : Unitary V) (j l : Fin w) :
    msum w (fun r => (blk V r j)† ⬝ blk V r l) = if j = l then Mat.id xs else zero := by
  have := congrArg (fun M : Mat K (w :: xs) (w :: xs) => blk M j l) hU.1
  simp only [blk_mul, blk_adj, blk_id] at this
  exact this

theorem Unitary.blk_right (hU : Unitary V) (i k : Fin w) :
    msum w (fun r => blk V i r ⬝ (blk V k r)†) = if i = k then Mat.id ys else zero := by
  have := congrArg (fun M : Mat K (w :: ys) (w :: ys) => blk M i k) hU.2
  simp only [blk_mul, blk_adj, blk_id] at this
  exact this

/-- Block form of (3): `U_{pj}† U_{ql} = δ_{jl} B_{pq}`. -/
theorem NonSignal.blocks (hN : NonSignal V) (p q : Fin w) :
    ∃ B : Mat K xs xs, ∀ j l, (blk V p j)† ⬝ blk V q l = if j = l then B else zero := by
  obtain ⟨b, hb⟩ := hN (munit p q)
  refine ⟨b, fun j l => ?_⟩
  have := congrArg (fun M : Mat K (w :: xs) (w :: xs) => blk M j l) hb
  simp only [blk_mul, blk_adj, blk_liftL_munit, blk_liftR, mul_ite, ite_mul, mul_zero, zero_mul,
    mul_id, msum_ite_eq] at this
  exact this

/-- The commutation step of Lemma 1, in blocks. -/
theorem close_comm (hU : Unitary V) (hN : NonSignal V) (p q b i l j : Fin w) :
    (if b = p then blk V q i ⬝ (blk V l j)† else zero) =
      (if q = l then blk V b i ⬝ (blk V p j)† else zero) := by
  obtain ⟨B, hB⟩ := hN.blocks p q
  have h1 : (if b = p then blk V q i ⬝ (blk V l j)† else zero) = blk V b i ⬝ B ⬝ (blk V l j)† := by
    calc (if b = p then blk V q i ⬝ (blk V l j)† else zero)
        = (if b = p then id ys else zero) ⬝ (blk V q i ⬝ (blk V l j)†) := by
          by_cases h : b = p <;> simp [h]
      _ = msum w (fun c => blk V b c ⬝ (blk V p c)†) ⬝ (blk V q i ⬝ (blk V l j)†) := by
          rw [hU.blk_right]
      _ = msum w (fun c => blk V b c ⬝ ((blk V p c)† ⬝ blk V q i) ⬝ (blk V l j)†) := by
          rw [msum_mul]; apply msum_congr; intro c; simp only [mul_assoc]
      _ = msum w (fun c => blk V b c ⬝ (if c = i then B else zero) ⬝ (blk V l j)†) := by
          simp only [hB]
      _ = blk V b i ⬝ B ⬝ (blk V l j)† := by
          simp only [mul_ite, ite_mul, mul_zero, zero_mul, msum_ite_eq]
  have h2 : (if q = l then blk V b i ⬝ (blk V p j)† else zero) = blk V b i ⬝ B ⬝ (blk V l j)† := by
    calc (if q = l then blk V b i ⬝ (blk V p j)† else zero)
        = (blk V b i ⬝ (blk V p j)†) ⬝ (if q = l then id ys else zero) := by
          by_cases h : q = l <;> simp [h]
      _ = (blk V b i ⬝ (blk V p j)†) ⬝ msum w (fun c => blk V q c ⬝ (blk V l c)†) := by
          rw [hU.blk_right]
      _ = msum w (fun c => blk V b i ⬝ ((blk V p j)† ⬝ blk V q c) ⬝ (blk V l c)†) := by
          rw [mul_msum]; apply msum_congr; intro c; simp only [mul_assoc]
      _ = msum w (fun c => blk V b i ⬝ (if j = c then B else zero) ⬝ (blk V l c)†) := by
          simp only [hB]
      _ = blk V b i ⬝ B ⬝ (blk V l j)† := by
          simp only [mul_ite, ite_mul, mul_zero, zero_mul, msum_ite_eq']
  rw [h1, h2]

/-- `U_{qi} U_{lj}† = δ_{ql} h(E_{ij})` with `h(E_{ij}) = U_{pi} U_{pj}†` for any `p`. -/
theorem close_S (hU : Unitary V) (hN : NonSignal V) (q i l j p : Fin w) :
    blk V q i ⬝ (blk V l j)† = if q = l then blk V p i ⬝ (blk V p j)† else zero := by
  have := close_comm hU hN p q p i l j
  simp only [ite_true] at this
  exact this

/-- `h(E_{ij}) U_{kl} = δ_{jl} U_{ki}` (the intertwining equation of Lemma 1). -/
theorem close_H (hU : Unitary V) (hN : NonSignal V) (a i j k l : Fin w) :
    blk V a i ⬝ (blk V a j)† ⬝ blk V k l = if j = l then blk V k i else zero := by
  calc blk V a i ⬝ (blk V a j)† ⬝ blk V k l
      = msum w (fun r => (if k = r then blk V a i ⬝ (blk V a j)† else zero) ⬝ blk V r l) := by
        simp only [ite_mul, zero_mul, msum_ite_eq']
    _ = msum w (fun r => blk V k i ⬝ (blk V r j)† ⬝ blk V r l) := by
        apply msum_congr; intro r; rw [close_S hU hN k i r j a]
    _ = blk V k i ⬝ msum w (fun r => (blk V r j)† ⬝ blk V r l) := by
        rw [mul_msum]; apply msum_congr; intro r; rw [mul_assoc]
    _ = if j = l then blk V k i else zero := by
        rw [hU.blk_left]; by_cases h : j = l <;> simp [h]

/-- The block identity behind Lemma 1: `Σ_k U_{bk} U_{ma}† U_{kl} = δ_{bm} δ_{al} F`. -/
theorem close_core (hU : Unitary V) (hN : NonSignal V) (a b l m : Fin w) :
    msum w (fun k => blk V b k ⬝ (blk V m a)† ⬝ blk V k l) =
      if b = m then (if a = l then ptrace1 V else zero) else zero := by
  calc msum w (fun k => blk V b k ⬝ (blk V m a)† ⬝ blk V k l)
      = msum w (fun k => (if b = m then blk V k k ⬝ (blk V k a)† else zero) ⬝ blk V k l) := by
        apply msum_congr; intro k; rw [close_S hU hN b k m a k]
    _ = msum w (fun k => if b = m then (if a = l then blk V k k else zero) else zero) := by
        apply msum_congr; intro k; rw [ite_mul, zero_mul, close_H hU hN k k a k l]
    _ = _ := by
        unfold ptrace1
        by_cases h1 : b = m <;> by_cases h2 : a = l <;> simp [h1, h2, msum_zero]

/-- **Lemma 1** (matrix form). -/
theorem closeMat_eq (hU : Unitary V) (hN : NonSignal V) :
    closeMat V = ptrace1 V ⊗ₖ id [w, w] := by
  ext z x
  have hz := Basis.append_split z
  have hx := Basis.append_split x
  generalize Basis.split z = sz at hz
  generalize Basis.split x = sx at hx
  obtain ⟨y, a, b, ⟨⟩⟩ := sz
  obtain ⟨x', l, m, ⟨⟩⟩ := sx
  dsimp only at hz hx
  subst hz hx
  rw [closeMat_apply, kron_apply_append, close_core hU hN, id_apply]
  by_cases h1 : b = m <;> by_cases h2 : a = l <;> simp [h1, h2]

/-- Conversely, the block form implies (3). -/
theorem nonSignal_of_blocks (B : Fin w → Fin w → Mat K xs xs)
    (h : ∀ p q j l, (blk V p j)† ⬝ blk V q l = if j = l then B p q else zero) : NonSignal V := by
  intro e
  refine ⟨msum w (fun p => msum w (fun q => e (p, ()) (q, ()) •ₘ B p q)), ?_⟩
  apply blk_ext; intro j l
  rw [blk_mul, blk_liftR]
  calc msum w (fun r => blk (V† ⬝ liftL e) j r ⬝ blk V r l)
      = msum w (fun r => msum w (fun s => e (s, ()) (r, ()) •ₘ ((blk V s j)† ⬝ blk V r l))) := by
        apply msum_congr; intro r
        rw [blk_mul, msum_mul]; apply msum_congr; intro s
        rw [blk_adj, blk_liftL, mul_smul, mul_id, smul_mul]
    _ = msum w (fun r => msum w (fun s => e (s, ()) (r, ()) •ₘ (if j = l then B s r else zero))) := by
        simp only [h]
    _ = _ := by
        by_cases hjl : j = l
        · simp only [hjl, ite_true]; exact msum_comm _ _ _
        · simp only [hjl, ite_false, smul_zero, msum_zero]

end Close

/-! ### The swap-type example: `U = (I ⊗ G) ∘ SWAP`, so `F = G` -/
section SwapType
variable {K : Type} [Scalar K] {w : Nat}

/-- `|j⟩|x⟩ ↦ |x⟩ G|j⟩`: the closed input is fed to `G`, the data goes to the closed output. -/
def swapThenMat (G : Mat K [w] [w]) : Mat K (w :: [w]) (w :: [w]) := (id [w] ⊗ₖ G) ⬝ bswapMat [w] [w]

theorem swapThenMat_apply (G : Mat K [w] [w]) (z x : Basis (w :: [w])) :
    swapThenMat G z x = (if z.1 = x.2.1 then 1 else 0) * G z.2 (x.1, ()) := by
  unfold swapThenMat
  rw [mul_bswapMat_apply]
  show (id [w] : Mat K [w] [w]) (z.1, ()) (x.2.1, ()) * G z.2 (x.1, ()) = _
  simp only [id_apply, Prod.mk.injEq, and_true]

theorem swapThenMat_nonSignal {G : Mat K [w] [w]} (hG : G.Isometry) :
    NonSignal (swapThenMat G) := by
  refine nonSignal_of_blocks (fun p q => munit p q) (fun p q j l => ?_)
  have hG' : bsum [w] (fun y => star (G y (j, ())) * G y (l, ())) = if j = l then 1 else 0 := by
    have := congrArg (fun M : Mat K [w] [w] => M (j, ()) (l, ())) hG
    simpa only [mul_apply, adj_apply, id_apply, Prod.mk.injEq, and_true] using this
  ext x' x
  simp only [mul_apply, adj_apply, blk_apply, swapThenMat_apply, star_mul', star_ite, star_one',
    star_zero]
  calc bsum [w] (fun y => (if p = x'.1 then 1 else 0) * star (G y (j, ())) *
          ((if q = x.1 then 1 else 0) * G y (l, ())))
      = (if p = x'.1 then 1 else 0) * (if q = x.1 then 1 else 0) *
          bsum [w] (fun y => star (G y (j, ())) * G y (l, ())) := by
        rw [bsum_mul_left]; apply bsum_congr; intro y; grind
    _ = _ := by
        rw [hG']
        by_cases h1 : j = l
        · simp only [h1, ite_true, K_mul_one, munit]
          grind
        · simp [h1]

theorem ptrace1_swapThenMat (G : Mat K [w] [w]) : ptrace1 (swapThenMat G) = G := by
  ext y x
  simp only [ptrace1, msum_apply, blk_apply, swapThenMat_apply, K_ite_mul, K_one_mul, K_zero_mul]
  exact fsum_ite_eq _ _ _

end SwapType

end Mat

namespace Circuit
variable {K : Type} [Scalar K] [CliffordT K] {w : Nat} {xs ys : Ports}

theorem closeFirst_denote_eq (U : Circuit (w :: xs) (w :: ys)) :
    (closeFirst U).denote = Mat.closeMat (U.denote : Mat K (w :: xs) (w :: ys)) := rfl

/-- **Lemma 1** (`qif-machine.tex` §5). -/
theorem closeFirst_denote (U : Circuit (w :: xs) (w :: ys))
    (hN : Mat.NonSignal (U.denote : Mat K (w :: xs) (w :: ys))) :
    (closeFirst U).denote =
      (Mat.ptrace1 U.denote ⊗ₖ Mat.id [w, w] : Mat K (xs ++ [w, w]) (ys ++ [w, w])) := by
  rw [closeFirst_denote_eq]
  exact Mat.closeMat_eq (denote_unitary U) hN

/-- ... consequently `F = Σᵢ U_{ii}` is unitary (for a non-empty closed wire). -/
theorem closeFirst_ptrace1_unitary [NeZero w] (U : Circuit (w :: xs) (w :: ys))
    (hN : Mat.NonSignal (U.denote : Mat K (w :: xs) (w :: ys))) :
    (Mat.ptrace1 (U.denote : Mat K (w :: xs) (w :: ys))).Unitary := by
  have h := denote_unitary (K := K) (closeFirst U)
  rw [closeFirst_denote U hN] at h
  exact Mat.Unitary.of_kron_id ((0, (0, ())) : Basis [w, w]) h

/-- The swap-type circuit `SWAP ; (I ⊗ g)`. -/
def swapThen (g : Circuit [w] [w]) : Circuit [w, w] [w, w] := bswap [w] [w] ⨾ onTail w g

theorem swapThen_denote (g : Circuit [w] [w]) :
    (swapThen g).denote = Mat.swapThenMat (g.denote : Mat K [w] [w]) := rfl

/-- Lemma 1 for the swap-type example: closing `SWAP ; (I ⊗ g)` gives `g ⊗ I_s ⊗ I_t`. -/
theorem closeFirst_swapThen (g : Circuit [w] [w]) :
    (closeFirst (swapThen g)).denote =
      (g.denote ⊗ₖ Mat.id [w, w] : Mat K ([w] ++ [w, w]) ([w] ++ [w, w])) := by
  rw [closeFirst_denote (swapThen g)
    (by rw [swapThen_denote]; exact Mat.swapThenMat_nonSignal (denote_unitary g).1),
    swapThen_denote, Mat.ptrace1_swapThenMat]

end Circuit

end Qif
