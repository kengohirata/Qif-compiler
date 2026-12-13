import QifProof.Machine.Bits
import QifProof.Circuit.Semantics
import Qif.Machine.Circ

/-!
# Semantics of instruction lists

`Circ.amp c y x` is the amplitude `⟨y|c|x⟩` on bit lists, for an **arbitrary** interpretation
`[GateInterp K]` of the gate names (the compiler never looks inside a gate).  A gate's amplitude
is read off its interpreted matrix through the bit images of basis states.

* `Circ.IsPerm c f g`: `c` is the permutation `x ↦ f x` (inverse `g`) on lists of its width;
  shuffles are built from `id`, `swap`, `par`, `seq` and `cast` (`IsPerm.id` …).
* `Circ.denote_toCircuit`: the structured circuit of a list denotes its amplitudes:
  `⟦c.toCircuit⟧ y x = c.amp (bits y) (bits x)`.
-/

namespace Qif

open Basis

section
variable {K : Type} [Scalar K] [GateInterp K]

/-- The amplitude `⟨y|c|x⟩` of an instruction list on bit lists. -/
def Circ.amp : {k : Nat} → Circ k → List Bool → List Bool → K
  | _, .id _, y, x => if y = x then 1 else 0
  | _, .gate g _, y, x =>
    bsum g.ports (fun b => bsum g.ports (fun a =>
      if bits b = y ∧ bits a = x then GateInterp.gmat g b a else 0))
  | _, .swap a _ _, y, x => if y = x.drop a ++ x.take a then 1 else 0
  | k, .seq c₁ c₂, y, x => bitsum k (fun z => c₂.amp y z * c₁.amp z x)
  | _, .par (a := a) c₁ c₂ _, y, x => c₁.amp (y.take a) (x.take a) * c₂.amp (y.drop a) (x.drop a)
  | _, .ctrl (j := j) c₀ c₁ _, y, x =>
    if y.drop j = x.drop j then
      (if x.drop j = [true] then c₁.amp (y.take j) (x.take j) else c₀.amp (y.take j) (x.take j))
    else 0

namespace Circ

@[simp] theorem amp_cast {k k' : Nat} (h : k = k') (c : Circ k) (y x : List Bool) :
    ((c.cast h).amp y x : K) = c.amp y x := by
  subst h; rfl

theorem amp_id (k : Nat) (y x : List Bool) : ((Circ.id k).amp y x : K) = if y = x then 1 else 0 :=
  rfl

theorem amp_seq {k : Nat} (c₁ c₂ : Circ k) (y x : List Bool) :
    ((Circ.seq c₁ c₂).amp y x : K) = bitsum k (fun z => c₂.amp y z * c₁.amp z x) := rfl

theorem amp_par {a b k : Nat} (c₁ : Circ a) (c₂ : Circ b) (h : a + b = k) (y x : List Bool) :
    ((Circ.par c₁ c₂ h).amp y x : K) = c₁.amp (y.take a) (x.take a) * c₂.amp (y.drop a) (x.drop a) :=
  rfl

theorem amp_par_append {a b k : Nat} (c₁ : Circ a) (c₂ : Circ b) (h : a + b = k)
    {y₁ y₂ x₁ x₂ : List Bool} (hy : y₁.length = a) (hx : x₁.length = a) :
    ((Circ.par c₁ c₂ h).amp (y₁ ++ y₂) (x₁ ++ x₂) : K) = c₁.amp y₁ x₁ * c₂.amp y₂ x₂ := by
  rw [amp_par, List.take_left' hy, List.take_left' hx, List.drop_left' hy, List.drop_left' hx]

theorem amp_ctrl_append {j k : Nat} (c₀ c₁ : Circ j) (h : j + 1 = k) {y x : List Bool}
    (hy : y.length = j) (hx : x.length = j) (b b' : Bool) :
    ((Circ.ctrl c₀ c₁ h).amp (y ++ [b']) (x ++ [b]) : K) =
      if b' = b then (if b = true then c₁.amp y x else c₀.amp y x) else 0 := by
  show (if (y ++ [b']).drop j = (x ++ [b]).drop j then
      (if (x ++ [b]).drop j = [true] then c₁.amp ((y ++ [b']).take j) ((x ++ [b]).take j)
        else c₀.amp ((y ++ [b']).take j) ((x ++ [b]).take j)) else 0) = _
  rw [List.take_left' hy, List.take_left' hx, List.drop_left' hy, List.drop_left' hx]
  cases b <;> cases b' <;> simp

/-! ## Permutations -/

/-- `c` is the permutation `f` (inverse `g`) of bit lists of length `k`. -/
structure IsPerm {k : Nat} (c : Circ k) (f g : List Bool → List Bool) : Prop where
  len_f : ∀ x, x.length = k → (f x).length = k
  len_g : ∀ y, y.length = k → (g y).length = k
  gf : ∀ x, x.length = k → g (f x) = x
  fg : ∀ y, y.length = k → f (g y) = y
  amp : ∀ y x, x.length = k → (c.amp y x : K) = if y = f x then 1 else 0

namespace IsPerm

variable {k : Nat} {c : Circ k} {f g : List Bool → List Bool}

theorem amp' (h : IsPerm (K := K) c f g) {y x : List Bool} (hy : y.length = k) (hx : x.length = k) :
    (c.amp y x : K) = if x = g y then 1 else 0 := by
  rw [h.amp y x hx]
  by_cases e : y = f x
  · subst e; simp [h.gf x hx]
  · have : x ≠ g y := fun e' => e (by rw [e', h.fg y hy])
    simp [e, this]

/-- Summing over the output of a permutation. -/
theorem sum_out (h : IsPerm (K := K) c f g) {x : List Bool} (hx : x.length = k) (F : List Bool → K) :
    bitsum k (fun y => c.amp y x * F y) = F (f x) := by
  rw [← bitsum_ite_eq (f x) (h.len_f x hx) F]
  exact bitsum_congr (fun y _ => by rw [h.amp y x hx]; split <;> simp)

/-- Summing over the input of a permutation. -/
theorem sum_in (h : IsPerm (K := K) c f g) {y : List Bool} (hy : y.length = k) (F : List Bool → K) :
    bitsum k (fun x => c.amp y x * F x) = F (g y) := by
  rw [← bitsum_ite_eq (g y) (h.len_g y hy) F]
  exact bitsum_congr (fun x hx => by rw [h.amp' hy hx]; split <;> simp)

theorem sum_out' (h : IsPerm (K := K) c f g) {x : List Bool} (hx : x.length = k) (F : List Bool → K) :
    bitsum k (fun y => F y * c.amp y x) = F (f x) := by
  rw [← sum_out h hx F]; exact bitsum_congr (fun _ _ => by grind)

theorem sum_in' (h : IsPerm (K := K) c f g) {y : List Bool} (hy : y.length = k) (F : List Bool → K) :
    bitsum k (fun x => F x * c.amp y x) = F (g y) := by
  rw [← sum_in h hy F]; exact bitsum_congr (fun _ _ => by grind)

theorem id (k : Nat) : IsPerm (K := K) (Circ.id k) (fun x => x) (fun x => x) :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem swap (a b k : Nat) (h : a + b = k) :
    IsPerm (K := K) (Circ.swap a b h) (fun x => x.drop a ++ x.take a)
      (fun y => y.drop b ++ y.take b) where
  len_f x hx := by simp; omega
  len_g y hy := by simp; omega
  gf x hx := by
    have h₁ : (x.drop a).length = b := by simp; omega
    rw [List.drop_left' h₁, List.take_left' h₁, List.take_append_drop]
  fg y hy := by
    have h₁ : (y.drop b).length = a := by simp; omega
    rw [List.drop_left' h₁, List.take_left' h₁, List.take_append_drop]
  amp _ _ _ := rfl

theorem seq {c₁ c₂ : Circ k} {f₁ g₁ f₂ g₂ : List Bool → List Bool}
    (h₁ : IsPerm (K := K) c₁ f₁ g₁) (h₂ : IsPerm (K := K) c₂ f₂ g₂) :
    IsPerm (K := K) (Circ.seq c₁ c₂) (fun x => f₂ (f₁ x)) (fun y => g₁ (g₂ y)) where
  len_f x hx := h₂.len_f _ (h₁.len_f x hx)
  len_g y hy := h₁.len_g _ (h₂.len_g y hy)
  gf x hx := by rw [h₂.gf _ (h₁.len_f x hx), h₁.gf x hx]
  fg y hy := by rw [h₁.fg _ (h₂.len_g y hy), h₂.fg y hy]
  amp y x hx := by
    rw [amp_seq]
    rw [show (fun z => c₂.amp y z * c₁.amp z x) = (fun z => c₁.amp z x * (c₂.amp y z : K)) by
      funext z; grind]
    rw [sum_out h₁ hx, h₂.amp y _ (h₁.len_f x hx)]

theorem par {a b : Nat} {c₁ : Circ a} {c₂ : Circ b} {f₁ g₁ f₂ g₂ : List Bool → List Bool}
    (hk : a + b = k) (h₁ : IsPerm (K := K) c₁ f₁ g₁) (h₂ : IsPerm (K := K) c₂ f₂ g₂) :
    IsPerm (K := K) (Circ.par c₁ c₂ hk) (fun x => f₁ (x.take a) ++ f₂ (x.drop a))
      (fun y => g₁ (y.take a) ++ g₂ (y.drop a)) where
  len_f x hx := by
    rw [List.length_append, h₁.len_f _ (by simp; omega), h₂.len_f _ (by simp; omega)]; omega
  len_g y hy := by
    rw [List.length_append, h₁.len_g _ (by simp; omega), h₂.len_g _ (by simp; omega)]; omega
  gf x hx := by
    have l₁ := h₁.len_f (x.take a) (by simp; omega)
    rw [List.take_left' l₁, List.drop_left' l₁, h₁.gf _ (by simp; omega),
      h₂.gf _ (by simp; omega), List.take_append_drop]
  fg y hy := by
    have l₁ := h₁.len_g (y.take a) (by simp; omega)
    rw [List.take_left' l₁, List.drop_left' l₁, h₁.fg _ (by simp; omega),
      h₂.fg _ (by simp; omega), List.take_append_drop]
  amp y x hx := by
    rw [amp_par, h₁.amp _ _ (by simp; omega), h₂.amp _ _ (by simp; omega)]
    have l₁ := h₁.len_f (x.take a) (by simp; omega)
    by_cases e : y = f₁ (x.take a) ++ f₂ (x.drop a)
    · subst e; simp [List.take_left' l₁, List.drop_left' l₁]
    · simp only [e, ↓reduceIte]
      by_cases e₁ : y.take a = f₁ (x.take a)
      · have e₂ : y.drop a ≠ f₂ (x.drop a) := fun e₂ => e (by rw [← e₁, ← e₂, List.take_append_drop])
        simp [e₂]
      · simp [e₁]

theorem cast {k' : Nat} (hk : k = k') (h : IsPerm (K := K) c f g) : IsPerm (K := K) (c.cast hk) f g := by
  subst hk; exact h

end IsPerm

/-! ## The bridge to the structured back end -/

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, h⟩
  · exact .inl rfl
  · exact .inr rfl
  · omega

theorem bits_cast {xs ys : Ports} (h : xs = ys) (b : Basis xs) : bits (h ▸ b) = bits b := by
  subst h; rfl

omit [GateInterp K] in
theorem regroupMat_eq {xs ys : Ports} (h : xs = ys) (hp : xs.prod = ys.prod) (hx : AllTwo xs)
    (y : Basis ys) (x : Basis xs) :
    (Mat.regroupMat xs ys hp : Mat K xs ys) y x = if bits y = bits x then 1 else 0 := by
  subst h
  rw [Mat.regroupMat, Mat.ofFun_apply, Basis.regroup_self]
  simp only [bits_eq_iff hx]
  by_cases e : x = y
  · subst e; simp
  · simp [e, Ne.symm e]

theorem recast_denote {xs ys : Ports} (h : xs = ys) (hx : AllTwo xs) (y : Basis ys) (x : Basis xs) :
    ((Circuit.recast h).denote : Mat K xs ys) y x = if bits y = bits x then 1 else 0 :=
  regroupMat_eq h _ hx y x

/-- Composition with a relabelling on the input side. -/
theorem denote_recast_comp {xs ys zs : Ports} (h : xs = ys) (hx : AllTwo xs) (c : Circuit ys zs)
    (hy : AllTwo ys) (z : Basis zs) (x : Basis xs) {F : List Bool → K}
    (hc : ∀ y : Basis ys, (c.denote : Mat K ys zs) z y = F (bits y)) :
    ((Circuit.recast h ⨾ c).denote : Mat K xs zs) z x = F (bits x) := by
  subst h
  rw [Circuit.denote_comp, Mat.mul_apply]
  rw [show (fun y => (c.denote : Mat K xs zs) z y * (Circuit.recast (rfl : xs = xs)).denote y x) =
      (fun y => if y = x then F (bits y) else 0) by
    funext y; rw [hc, recast_denote rfl hx]; simp only [bits_eq_iff hx]; split <;> simp]
  rw [bsum_ite_eq]

/-- Composition with a relabelling on the output side. -/
theorem denote_comp_recast {xs ys zs : Ports} (c : Circuit xs ys) (h : ys = zs) (hy : AllTwo ys)
    (z : Basis zs) (x : Basis xs) {F : List Bool → K}
    (hc : ∀ y : Basis ys, (c.denote : Mat K xs ys) y x = F (bits y)) :
    ((c ⨾ Circuit.recast h).denote : Mat K xs zs) z x = F (bits z) := by
  subst h
  rw [Circuit.denote_comp, Mat.mul_apply]
  rw [show (fun y => (Circuit.recast (rfl : ys = ys)).denote z y * (c.denote : Mat K xs ys) y x) =
      (fun y => if y = z then F (bits y) else 0) by
    funext y; rw [hc, recast_denote rfl hy]; simp only [bits_eq_iff hy]
    by_cases e : y = z
    · subst e; simp
    · simp [e, Ne.symm e]]
  rw [bsum_ite_eq]

theorem allTwo_gate (g : Gate) : AllTwo g.ports := by rw [Gate.ports_eq]; exact allTwo_qs _

omit [GateInterp K] in
theorem bsum2_bits_ite {xs ys : Ports} (hx : AllTwo xs) (hy : AllTwo ys) (z : Basis xs)
    (w : Basis ys) (M : Basis xs → Basis ys → K) :
    bsum xs (fun b => bsum ys (fun a => if bits b = bits z ∧ bits a = bits w then M b a else 0)) =
      M z w := by
  simp only [bits_eq_iff hx, bits_eq_iff hy]
  rw [show (fun b => bsum ys (fun a => if b = z ∧ a = w then M b a else 0)) =
      (fun b => if b = z then bsum ys (fun a => if a = w then M b a else 0) else 0) by
    funext b; by_cases e : b = z <;> simp [e]]
  simp

/-- **Bridge.**  The structured circuit of an instruction list denotes its amplitudes. -/
theorem denote_toCircuit : {k : Nat} → (c : Circ k) → (y x : Basis (qs k)) →
    ((c.toCircuit).denote : Mat K (qs k) (qs k)) y x = c.amp (bits y) (bits x)
  | _, .id k, y, x => by
    show (Mat.id (qs k) : Mat K _ _) y x = _
    rw [Mat.id_apply]; simp only [amp, bits_eq_iff (allTwo_qs k)]
  | k, .gate g h, y, x => by
    simp only [toCircuit]
    refine denote_recast_comp (K := K) (F := fun l => (Circ.gate g h).amp (bits y) l)
      (qs_gate h) (allTwo_qs k) _ (allTwo_gate g) y x (fun w => ?_)
    refine denote_comp_recast (K := K) (F := fun l => (Circ.gate g h).amp l (bits w))
      _ (qs_gate h).symm (allTwo_gate g) y w (fun z => ?_)
    simp only [Circuit.denote_gate, amp]
    exact (bsum2_bits_ite (allTwo_gate g) (allTwo_gate g) z w _).symm
  | k, .swap a b h, y, x => by
    simp only [toCircuit]
    refine denote_recast_comp (K := K) (F := fun l => (Circ.swap a b h).amp (bits y) l)
      (qs_par h) (allTwo_qs k) _ ((allTwo_qs a).append (allTwo_qs b)) y x (fun w => ?_)
    refine denote_comp_recast (K := K) (F := fun l => (Circ.swap a b h).amp l (bits w))
      _ _ ((allTwo_qs b).append (allTwo_qs a)) y w (fun z => ?_)
    rw [Circuit.denote_bswap, Mat.bswapMat, Mat.ofFun_apply]
    simp only [amp]
    have hb : bits (Basis.bswap w) = (bits w).drop a ++ (bits w).take a := by
      simp only [Basis.bswap, bits_append, bits_split_fst, bits_split_snd, List.length_replicate]
    rw [← hb]
    simp only [bits_eq_iff ((allTwo_qs b).append (allTwo_qs a))]
    by_cases e : Basis.bswap w = z
    · subst e; simp
    · simp [e, Ne.symm e]
  | k, .seq c₁ c₂, y, x => by
    simp only [toCircuit, Circuit.denote_comp, Mat.mul_apply, amp]
    have e := Basis.bsum_bits (K := K) (allTwo_qs k)
      (fun z => c₂.amp (bits y) z * c₁.amp z (bits x))
    rw [List.length_replicate] at e
    rw [← e]
    exact bsum_congr (fun z => by rw [denote_toCircuit c₁, denote_toCircuit c₂])
  | k, .par (a := a) (b := b) c₁ c₂ h, y, x => by
    simp only [toCircuit]
    refine denote_recast_comp (K := K) (F := fun l => (Circ.par c₁ c₂ h).amp (bits y) l)
      (qs_par h) (allTwo_qs k) _ ((allTwo_qs a).append (allTwo_qs b)) y x (fun w => ?_)
    refine denote_comp_recast (K := K) (F := fun l => (Circ.par c₁ c₂ h).amp l (bits w))
      _ _ ((allTwo_qs a).append (allTwo_qs b)) y w (fun z => ?_)
    rw [Circuit.denote_par, Mat.kron_apply, denote_toCircuit c₁, denote_toCircuit c₂]
    simp only [amp]
    rw [bits_split_fst, bits_split_fst, bits_split_snd, bits_split_snd]
    simp
  | k, .ctrl (j := j) c₀ c₁ h, y, x => by
    simp only [toCircuit]
    refine denote_recast_comp (K := K) (F := fun l => (Circ.ctrl c₀ c₁ h).amp (bits y) l)
      (qs_ctrl h) (allTwo_qs k) _ ((allTwo_qs j).append (allTwo_qs 1)) y x (fun w => ?_)
    refine denote_comp_recast (K := K) (F := fun l => (Circ.ctrl c₀ c₁ h).amp l (bits w))
      _ _ ((allTwo_qs j).append (allTwo_qs 1)) y w (fun z => ?_)
    rw [← Basis.append_split z, ← Basis.append_split w]
    generalize (split z).1 = z₀
    generalize (split z).2 = zc
    generalize (split w).1 = w₀
    generalize (split w).2 = wc
    obtain ⟨c', ⟨⟩⟩ := zc
    obtain ⟨cw, ⟨⟩⟩ := wc
    rw [Circuit.denote_mux, Mat.mux_apply, bits_append, bits_append]
    show _ = (Circ.ctrl c₀ c₁ h).amp (bits z₀ ++ [c'.val == 1]) (bits w₀ ++ [cw.val == 1])
    rw [amp_ctrl_append c₀ c₁ h (by simp) (by simp), denote_toCircuit c₀, denote_toCircuit c₁]
    rcases fin2_cases c' with rfl | rfl <;> rcases fin2_cases cw with rfl | rfl <;> simp

end Circ

end

end Qif
