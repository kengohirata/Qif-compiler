import QifProof.Semantics.CPM

/-!
# Dilation adequacy: `⟦M⟧_CPM = Tr_ζ ∘ ⟦M♯⟧_Q ∘ (− ⊗ |1…1⟩_α)`

For every C-mode derivation `M`, the CPM semantics of `M` equals the tensor of its syntactic
dilation `dilate M` (`Qif/Dilate.lean`) read with every environment input `α` prepared in `|1⟩`
and every environment sink `ζ` traced (`Dilated.tensor`):

`cpm M ρ ρ' β β' = Σ_ζ ⟦M♯⟧_Q(ρ, |1…1⟩, ζ; β) · conj ⟦M♯⟧_Q(ρ', |1…1⟩, ζ; β')`.

The proof is by induction on the derivation.  The environment blocks of the premises are
disjoint and never take part in a contraction, so the trace over `ζ` factors through every
rule (`csum_cut`, `csum_prod`).  The leaves `meas`, `bconst`, `ket` are finite computations.
The classical `if` uses three facts:

* the control is discarded into a fresh sink, so the trace makes the `mux` diagonal in the
  control;
* each arm's padding (`drain`) is a normalised pure state of the other arm's environment;
* the remaining environment of each arm is that arm's own.
-/

namespace Qif

open Basis (split append)
open Dilate

section
variable {K : Type} [Scalar K] [CliffordT K]

/-! ## Environment splits -/

theorem ctxSplit_pl {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) (n₁ m₁ n₂ m₂ : Nat)
    (ρ : CAsn (Γ.map Ty.eraseBit)) (σ₁ : CAsn (env n₁ m₁)) (σ₂ : CAsn (env n₂ m₂)) :
    (ctxSplit s n₁ m₁ n₂ m₂).pl (Split.cjoin _ _ ρ ((envSplit n₁ m₁ n₂ m₂).join σ₁ σ₂)) =
      Split.cjoin _ _ ((s.map Ty.eraseBit).pl ρ) σ₁ := by
  simp only [ctxSplit, Split.cjoin, Split.pl_append, Split.pl_join]

theorem ctxSplit_pr {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) (n₁ m₁ n₂ m₂ : Nat)
    (ρ : CAsn (Γ.map Ty.eraseBit)) (σ₁ : CAsn (env n₁ m₁)) (σ₂ : CAsn (env n₂ m₂)) :
    (ctxSplit s n₁ m₁ n₂ m₂).pr (Split.cjoin _ _ ρ ((envSplit n₁ m₁ n₂ m₂).join σ₁ σ₂)) =
      Split.cjoin _ _ ((s.map Ty.eraseBit).pr ρ) σ₂ := by
  simp only [ctxSplit, Split.cjoin, Split.pr_append, Split.pr_join]

omit [CliffordT K] in
/-- The environment sum of a binary rule factors along `envSplit`. -/
theorem csum_env_split (n₁ m₁ n₂ m₂ : Nat) (F : CAsn (env (n₁ + n₂) (m₁ + m₂)) → K) :
    csum (env (n₁ + n₂) (m₁ + m₂)) (fun σ => cwt _ σ * F σ) =
      csum (env n₁ m₁) (fun σ₁ => csum (env n₂ m₂) (fun σ₂ =>
        cwt _ σ₁ * cwt _ σ₂ * F ((envSplit n₁ m₁ n₂ m₂).join σ₁ σ₂))) := by
  rw [csum_split (envSplit n₁ m₁ n₂ m₂)]
  simp only [cwt_join]

/-! ## Structural rules -/

theorem tensor_var (a : Ty) (h : a.eraseBit.quantum = true) (ρ ρ' : CAsn ([a].map Ty.eraseBit))
    (β β' : Asn a.eraseBit) :
    Dilated.tensor (K := K) (⟨0, 0, .var a.eraseBit h⟩ : Dilated [a] a) ρ ρ' β β' =
      if β = ρ.1 ∧ β' = ρ'.1 then 1 else 0 := by
  show cwt [] () * ((if β = ρ.1 then (1 : K) else 0) * star (if β' = ρ'.1 then (1 : K) else 0)) = _
  rw [star_ite01, ite01_mul]
  simp [cwt]

theorem tensor_unit (ρ ρ' : CAsn ([].map Ty.eraseBit)) (β β' : Asn Ty.one.eraseBit) :
    Dilated.tensor (K := K) (⟨0, 0, .unit⟩ : Dilated [] .one) ρ ρ' β β' = 1 := by
  show cwt [] () * ((1 : K) * star 1) = 1
  simp [cwt]

theorem tensor_exch {Γ Δ : Ctx} {a : Ty} (e : Exchange Γ Δ) (d : Dilated Γ a)
    (ρ ρ' : CAsn (Δ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) :
    Dilated.tensor (K := K)
        (⟨d.nIn, d.nOut, .exch ((e.map Ty.eraseBit).appendRight _) d.body⟩ : Dilated Δ a)
        ρ ρ' β β' =
      d.tensor ((e.map Ty.eraseBit).act ρ) ((e.map Ty.eraseBit).act ρ') β β' := by
  simp only [Dilated.tensor, sem, Split.cjoin, Exchange.appendRight_act]

theorem tensor_lam {Γ : Ctx} {a b : Ty} (d : Dilated (a :: Γ) b)
    (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn (Ty.arr a b).eraseBit) :
    Dilated.tensor (K := K) (⟨d.nIn, d.nOut, .lam d.body⟩ : Dilated Γ (.arr a b)) ρ ρ' β β' =
      d.tensor (((split β.2).1, (split β.1).1), ρ) (((split β'.2).1, (split β'.1).1), ρ')
        ((split β.1).2, (split β.2).2) ((split β'.1).2, (split β'.2).2) := rfl

/-! ## Binary rules and cuts -/

theorem tensor_app {Γ Γ₁ Γ₂ : Ctx} {A B : Ty} (s : Split Γ Γ₁ Γ₂) (d₁ : Dilated Γ₁ (.arr A B))
    (d₂ : Dilated Γ₂ A) (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn B.eraseBit) :
    Dilated.tensor (K := K) (⟨d₁.nIn + d₂.nIn, d₁.nOut + d₂.nOut,
        .app (ctxSplit s _ _ _ _) d₁.body d₂.body⟩ : Dilated Γ B) ρ ρ' β β' =
      asum A.eraseBit (fun α => asum A.eraseBit (fun α' =>
        d₁.tensor ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ')
            (append α.2 β.1, append α.1 β.2) (append α'.2 β'.1, append α'.1 β'.2) *
          d₂.tensor ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ') α α')) := by
  simp only [Dilated.tensor]
  rw [csum_env_split]
  simp only [sem, ctxSplit_pl, ctxSplit_pr]
  exact csum_cut _ _ _ _ _

theorem tensor_pair {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (s : Split Γ Γ₁ Γ₂) (d₁ : Dilated Γ₁ a)
    (d₂ : Dilated Γ₂ b) (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn (Ty.tensor a b).eraseBit) :
    Dilated.tensor (K := K) (⟨d₁.nIn + d₂.nIn, d₁.nOut + d₂.nOut,
        .pair (ctxSplit s _ _ _ _) d₁.body d₂.body⟩ : Dilated Γ (.tensor a b)) ρ ρ' β β' =
      d₁.tensor ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ')
          ((split β.1).1, (split β.2).1) ((split β'.1).1, (split β'.2).1) *
        d₂.tensor ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ')
          ((split β.1).2, (split β.2).2) ((split β'.1).2, (split β'.2).2) := by
  simp only [Dilated.tensor]
  rw [csum_env_split]
  simp only [sem, ctxSplit_pl, ctxSplit_pr]
  exact csum_prod _ _ _ _

theorem tensor_letUnit {Γ Γ₁ Γ₂ : Ctx} {c : Ty} (s : Split Γ Γ₁ Γ₂) (d₁ : Dilated Γ₁ .one)
    (d₂ : Dilated Γ₂ c) (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn c.eraseBit) :
    Dilated.tensor (K := K) (⟨d₁.nIn + d₂.nIn, d₁.nOut + d₂.nOut,
        .letUnit (ctxSplit s _ _ _ _) d₁.body d₂.body⟩ : Dilated Γ c) ρ ρ' β β' =
      d₁.tensor ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ') ((), ()) ((), ()) *
        d₂.tensor ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ') β β' := by
  simp only [Dilated.tensor]
  rw [csum_env_split]
  simp only [sem, ctxSplit_pl, ctxSplit_pr]
  exact csum_prod _ _ _ _

theorem tensor_letPair {Γ Γ₁ Γ₂ : Ctx} {A B c : Ty} (s : Split Γ Γ₁ Γ₂)
    (d₁ : Dilated Γ₁ (.tensor A B)) (d₂ : Dilated (A :: B :: Γ₂) c)
    (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn c.eraseBit) :
    Dilated.tensor (K := K) (⟨d₁.nIn + d₂.nIn, d₁.nOut + d₂.nOut,
        .letPair (ctxSplit s _ _ _ _) d₁.body d₂.body⟩ : Dilated Γ c) ρ ρ' β β' =
      asum (.tensor A.eraseBit B.eraseBit) (fun α => asum (.tensor A.eraseBit B.eraseBit) (fun α' =>
        d₁.tensor ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ') α α' *
          d₂.tensor (((split α.1).1, (split α.2).1), (((split α.1).2, (split α.2).2),
              (s.map Ty.eraseBit).pr ρ))
            (((split α'.1).1, (split α'.2).1), (((split α'.1).2, (split α'.2).2),
              (s.map Ty.eraseBit).pr ρ')) β β')) := by
  simp only [Dilated.tensor]
  rw [csum_env_split]
  simp only [sem, ctxSplit_pl, ctxSplit_pr]
  exact csum_cut _ _ _ _ _

/-! ## `embed` -/

theorem cjoin_nil {Γ : Ctx} (ρ : CAsn Γ) :
    Split.cjoin Γ [] ρ () = CAsn.cast (List.append_nil Γ).symm ρ := by
  rw [Split.cjoin, Split.join_nilRight]

theorem tensor_embed {Γ : Ctx} {a : Ty} (hΓ : Γ.all Ty.quantum = true) (ha : a.quantum = true)
    (t : Term .q Γ a) (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit) :
    (dilateM (.embed hΓ ha t) rfl).tensor (K := K) ρ ρ' β β' =
      sem (embedSharp hΓ ha t) ρ β * star (sem (embedSharp hΓ ha t) ρ' β') := by
  have key : ∀ (ρ : CAsn (Γ.map Ty.eraseBit)) (β : Asn a.eraseBit),
      (sem (dilateM (.embed hΓ ha t) rfl).body (Split.cjoin (Γ.map Ty.eraseBit) [] ρ ()) β : K) =
        sem (embedSharp hΓ ha t) ρ β := by
    intro ρ β
    simp only [dilateM, embedSharp, sem_castTy, sem_castCtx, cjoin_nil, CAsn.cast_cast]
  show cwt [] () * (sem (dilateM (.embed hΓ ha t) rfl).body (Split.cjoin (Γ.map Ty.eraseBit) [] ρ ()) β *
    star (sem (dilateM (.embed hΓ ha t) rfl).body (Split.cjoin (Γ.map Ty.eraseBit) [] ρ' ()) β')) = _
  rw [key, key]
  simp [cwt]

/-- A loop slot has no environment: its dilation tensor is the conjugation by the slot. -/
theorem tensor_cwhile {X : Ty} (i : Nat) (hfo : X.fo = true) (body : Term .c [X] (.tensor .bit X))
    (ρ ρ' : CAsn (([] : Ctx).map Ty.eraseBit)) (β β' : Asn (Ty.arr X X).eraseBit) :
    (dilateM (.cwhile i hfo body) rfl).tensor (K := K) ρ ρ' β β' =
      sem (Dilate.slotQ i X) ρ β * star (sem (Dilate.slotQ i X) ρ' β') := by
  show cwt [] () * (sem (Dilate.slotQ i X) ρ β * star (sem (Dilate.slotQ i X) ρ' β')) = _
  simp [cwt]

/-! ## Leaves: `ket`, `bconst`, `meas` -/

/-- Evaluate a closed `if` with the instance it already carries. -/
theorem ite_of_decide_true {p : Prop} {inst : Decidable p} {α : Type} {a b : α}
    (h : @decide p inst = true) : @ite α p inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse _ => cases h

theorem ite_of_decide_false {p : Prop} {inst : Decidable p} {α : Type} {a b : α}
    (h : @decide p inst = false) : @ite α p inst a b = b := by
  cases inst with
  | isTrue _ => cases h
  | isFalse _ => rfl

/-- The qubit basis state `|i⟩` as an assignment of `2`. -/
def qa (i : Fin 2) : Asn Q := ((i, ()), ())

/-- The sink assignment receiving `|k⟩`. -/
def sa (k : Fin 2) : Asn sink := ((), (k, ()))

@[simp] theorem qval_qa (i : Fin 2) : qval (qa i) = i := rfl

/-- The value received by a sink. -/
def sinkVal (z : Asn sink) : Fin 2 := (split (xs := Q.ports true) (ys := Ty.one.ports false) z.2).1.1

@[simp] theorem sinkVal_sa (k : Fin 2) : sinkVal (sa k) = k := rfl

omit [CliffordT K] in
theorem asum_Q (f : Asn Q → K) : asum Q f = f (qa 0) + f (qa 1) := by
  simp only [asum]
  show bsum [2] (fun p => bsum [] (fun n => f (p, n))) = _
  simp only [bsum_single, bsum_nil, fsum_two]
  rfl

theorem sem_ketBody (b : Bool) (x : Asn Q) (β : Asn Q) :
    (sem (ketBody b) (x, ()) β : K) = if qval β = (if b then qval x else 1 - qval x) then 1 else 0 := by
  obtain ⟨⟨i, ⟨⟩⟩, ⟨⟩⟩ := x
  obtain ⟨⟨j, ⟨⟩⟩, ⟨⟩⟩ := β
  cases b <;> rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp +decide [ketBody, sem, Gate.ty, asum_Q, Gate.tyMat, Gate.mat, Mat.m2]

omit [CliffordT K] in
theorem asum_QQ (f : Asn (.tensor Q Q) → K) :
    asum (.tensor Q Q) f = f ((0, (0, ())), ()) + f ((0, (1, ())), ()) +
      (f ((1, (0, ())), ()) + f ((1, (1, ())), ())) := by
  show bsum [2, 2] (fun p => bsum [] (fun n => f (p, n))) = _
  simp only [bsum_cons, bsum_nil, fsum_two]
  rfl

omit [CliffordT K] in
theorem asum_sink (f : Asn sink → K) : asum sink f = f (sa 0) + f (sa 1) := by
  show bsum [] (fun p => bsum [2] (fun n => f (p, n))) = _
  simp only [bsum_single, bsum_nil, fsum_two]
  rfl

theorem sem_measBody (x : Asn Q) (z : Asn sink) (β : Asn (.arr Q Q)) :
    (sem measBody (x, (z, ())) β : K) =
      if measOut β = measIn β ∧ sinkVal z = qval x + measIn β then 1 else 0 := by
  obtain ⟨⟨i, ⟨⟩⟩, ⟨⟩⟩ := x
  obtain ⟨⟨⟩, ⟨k, ⟨⟩⟩⟩ := z
  obtain ⟨⟨v, ⟨⟩⟩, ⟨u, ⟨⟩⟩⟩ := β
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
    rcases fin2_cases v with rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
    simp +decide [measBody, sinkApp, sem, Gate.ty, asum_Q, asum_QQ, Gate.tyMat, Gate.mat, cxPerm, Mat.ofFun, Mat.monomial] <;>
    first
    | exact ite_of_decide_true rfl
    | exact ite_of_decide_false rfl

theorem ketBody_tensor (b : Bool) (β β' : Asn Q) :
    csum (env 1 0) (fun σ => cwt _ σ * (sem (ketBody b) (Split.cjoin [] (env 1 0) () σ) β *
      star (sem (ketBody b) (Split.cjoin [] (env 1 0) () σ) β'))) =
      (if (qval β).val = b.toNat ∧ (qval β').val = b.toNat then 1 else 0 : K) := by
  show asum Q (fun x => (Ty.envW Q x * 1) *
    (sem (ketBody b) (x, ()) β * star (sem (ketBody b) (x, ()) β'))) = _
  rw [asum_Q, sem_ketBody b (qa 0) β, sem_ketBody b (qa 0) β', sem_ketBody b (qa 1) β,
    sem_ketBody b (qa 1) β']
  obtain ⟨⟨j, ⟨⟩⟩, ⟨⟩⟩ := β
  obtain ⟨⟨j', ⟨⟩⟩, ⟨⟩⟩ := β'
  cases b <;> rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases j' with rfl | rfl <;>
    simp +decide [Ty.envW]

theorem measBody_tensor (β β' : Asn (.arr Q Q)) :
    csum (env 1 1) (fun σ => cwt _ σ * (sem measBody (Split.cjoin [] (env 1 1) () σ) β *
      star (sem measBody (Split.cjoin [] (env 1 1) () σ) β'))) =
      (if measOut β = measIn β ∧ measOut β' = measIn β' ∧ measIn β = measIn β' then 1 else 0 : K) := by
  show asum Q (fun x => asum sink (fun z => (Ty.envW Q x * (Ty.envW sink z * 1)) *
    (sem measBody (x, (z, ())) β * star (sem measBody (x, (z, ())) β')))) = _
  rw [asum_Q, asum_sink, asum_sink, sem_measBody (qa 0) (sa 0) β, sem_measBody (qa 0) (sa 0) β',
    sem_measBody (qa 0) (sa 1) β, sem_measBody (qa 0) (sa 1) β', sem_measBody (qa 1) (sa 0) β,
    sem_measBody (qa 1) (sa 0) β', sem_measBody (qa 1) (sa 1) β, sem_measBody (qa 1) (sa 1) β']
  obtain ⟨⟨v, ⟨⟩⟩, ⟨u, ⟨⟩⟩⟩ := β
  obtain ⟨⟨v', ⟨⟩⟩, ⟨u', ⟨⟩⟩⟩ := β'
  rcases fin2_cases v with rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
    rcases fin2_cases v' with rfl | rfl <;> rcases fin2_cases u' with rfl | rfl <;>
    simp +decide [Ty.envW]


/-! ## The classical `if` -/

/-- A qubit sent into a sink, as an assignment of the sink. -/
def toSink (y : Asn Q) : Asn sink := (append y.2 (), append y.1 ())

@[simp] theorem toSink_qa (i : Fin 2) : toSink (qa i) = sa i := rfl

@[simp] theorem sa_inj (i j : Fin 2) : sa i = sa j ↔ i = j :=
  ⟨fun h => by simpa using congrArg sinkVal h, fun h => h ▸ rfl⟩

omit [CliffordT K] in
@[simp] theorem envW_qa (i : Fin 2) : Ty.envW (K := K) Q (qa i) = if i.val = 1 then 1 else 0 := rfl

theorem sem_sinkApp (y : Asn Q) (ζ : Asn sink) :
    (sem sinkApp (y, (ζ, ())) ((), ()) : K) = if toSink y = ζ then 1 else 0 := by
  obtain ⟨⟨i, ⟨⟩⟩, ⟨⟩⟩ := y
  obtain ⟨⟨⟩, ⟨k, ⟨⟩⟩⟩ := ζ
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
    simp +decide [sinkApp, sem, asum_Q] <;>
    first
    | exact ite_of_decide_true rfl
    | exact ite_of_decide_false rfl

omit [CliffordT K] in
theorem asum_one (f : Asn .one → K) : asum .one f = f ((), ()) := by
  show bsum [] (fun p => bsum [] (fun n => f (p, n))) = _
  simp only [bsum_nil]

omit [CliffordT K] in
theorem asum_qreg0 (f : Asn (.qreg 0) → K) : asum (.qreg 0) f = f ((), ()) := by
  show bsum [] (fun p => bsum [] (fun n => f (p, n))) = _
  simp only [bsum_nil]

theorem sem_zeroQ (α : Asn Q) : (sem zeroQ () α : K) = if α = qa 0 then 1 else 0 := by
  obtain ⟨⟨i, ⟨⟩⟩, ⟨⟩⟩ := α
  rcases fin2_cases i with rfl | rfl <;>
    simp +decide [zeroQ, sem, asum_one, asum_qreg0] <;>
    first
    | exact ite_of_decide_true rfl
    | exact ite_of_decide_false rfl

/-- The weighted squared norm of a closed pure term over its environment. -/
def envNorm {E : Ctx} (P : Term .q E .one) : K :=
  csum E (fun σ => cwt E σ * (sem P σ ((), ()) * star (sem P σ ((), ()))))

theorem sem_fillHead (ζ : Asn sink) (u : CAsn []) :
    (sem (Term.app (.left .nil) (.var sink rfl) zeroQ : Term .q [sink] .one) (ζ, u) ((), ()) : K) =
      if sa 0 = ζ then 1 else 0 := by
  obtain ⟨⟨⟩, ⟨k, ⟨⟩⟩⟩ := ζ
  rcases fin2_cases k with rfl | rfl <;>
    simp +decide [sem, zeroQ, asum_Q, asum_one, asum_qreg0] <;>
    first
    | exact ite_of_decide_true rfl
    | exact ite_of_decide_false rfl

theorem fill_norm : (k : Nat) → envNorm (K := K) (fill k) = 1
  | 0 => by
    show cwt [] () * ((1 : K) * star 1) = 1
    simp [cwt]
  | k + 1 => by
    have ih := fill_norm k
    unfold envNorm at ih ⊢
    show asum sink (fun ζ => csum (List.replicate k sink) (fun σ =>
      (Ty.envW sink ζ * cwt _ σ) * (sem (fill (k + 1)) (ζ, σ) ((), ()) *
        star (sem (fill (k + 1)) (ζ, σ) ((), ()))))) = 1
    have hs : ∀ ζ σ, (sem (fill (k + 1)) (ζ, σ) ((), ()) : K) =
        (if sa 0 = ζ then 1 else 0) * sem (fill k) σ ((), ()) := by
      intro ζ σ
      show sem (Term.app (.left .nil) (.var sink rfl) zeroQ : Term .q [sink] .one)
          (ζ, Split.pl (Split.allRight _) σ) ((), ()) *
        sem (fill k) (Split.pr (Split.allRight _) σ) ((), ()) = _
      rw [sem_fillHead, Split.pr_allRight]
    simp only [hs]
    have e : ∀ ζ σ, (Ty.envW sink ζ * cwt (List.replicate k sink) σ) *
        ((if sa 0 = ζ then (1 : K) else 0) * sem (fill k) σ ((), ()) *
          star ((if sa 0 = ζ then (1 : K) else 0) * sem (fill k) σ ((), ()))) =
        (if sa 0 = ζ then 1 else 0) * (cwt (List.replicate k sink) σ *
          (sem (fill k) σ ((), ()) * star (sem (fill k) σ ((), ())))) := by
      intro ζ σ
      rw [star_mul', star_ite01]
      have : Ty.envW (K := K) sink ζ = 1 := rfl
      rw [this]
      by_cases h : sa 0 = ζ <;> simp [h] <;> grind
    simp only [e]
    simp only [← csum_mul_left, ih]
    rw [asum_sink]
    simp +decide

theorem drain_norm : (n k : Nat) → (h : n ≤ k) → envNorm (K := K) (drain n k h) = 1
  | 0, k, _ => fill_norm k
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    have ih := drain_norm n k (by omega)
    unfold envNorm at ih ⊢
    rw [csum_split (Split.cat (List.replicate n Q) (List.replicate k sink))] at ih
    show asum Q (fun q => csum (List.replicate n Q ++ sink :: List.replicate k sink) (fun τ =>
      (Ty.envW Q q * cwt _ τ) * (sem (drain (n + 1) (k + 1) h) (q, τ) ((), ()) *
        star (sem (drain (n + 1) (k + 1) h) (q, τ) ((), ()))))) = 1
    rw [asum_congr fun q => csum_split (Split.cat (List.replicate n Q) (sink :: List.replicate k sink)) _]
    have hs : ∀ q σQ ζ σS, (sem (drain (n + 1) (k + 1) h)
        (q, Split.cjoin (List.replicate n Q) (sink :: List.replicate k sink) σQ (ζ, σS)) ((), ()) : K) =
        (if toSink q = ζ then 1 else 0) *
          sem (drain n k (by omega)) (Split.cjoin (List.replicate n Q) (List.replicate k sink) σQ σS)
            ((), ()) := by
      intro q σQ ζ σS
      show sem sinkApp (q, Split.pl (Split.append (Split.allRight (List.replicate n Q))
            (.left (Split.allRight (List.replicate k sink))))
            (Split.cjoin (List.replicate n Q) (sink :: List.replicate k sink) σQ (ζ, σS))) ((), ()) *
          sem (drain n k (by omega)) (Split.pr (Split.append (Split.allRight (List.replicate n Q))
            (.left (Split.allRight (List.replicate k sink))))
            (Split.cjoin (List.replicate n Q) (sink :: List.replicate k sink) σQ (ζ, σS))) ((), ()) = _
      rw [Split.pl_append, Split.pr_append, Split.pr_allRight, Split.pr_left, Split.pr_allRight,
        Split.pl_left, Split.cat_nil_join]
      rw [sem_sinkApp]
    simp only [csum, cwt, cwt_join, hs]
    have e : ∀ (q : Asn Q) σQ (ζ : Asn sink) σS,
        (Ty.envW Q q * (cwt (List.replicate n Q) σQ * (Ty.envW sink ζ * cwt (List.replicate k sink) σS))) *
          ((if toSink q = ζ then (1 : K) else 0) *
              sem (drain n k (by omega)) (Split.cjoin _ _ σQ σS) ((), ()) *
            star ((if toSink q = ζ then (1 : K) else 0) *
              sem (drain n k (by omega)) (Split.cjoin _ _ σQ σS) ((), ()))) =
        (Ty.envW Q q * (if toSink q = ζ then 1 else 0)) *
          (cwt (List.replicate n Q) σQ * cwt (List.replicate k sink) σS *
            (sem (drain n k (by omega)) (Split.cjoin _ _ σQ σS) ((), ()) *
              star (sem (drain n k (by omega)) (Split.cjoin _ _ σQ σS) ((), ())))) := by
      intro q σQ ζ σS
      rw [star_mul', star_ite01]
      have : Ty.envW (K := K) sink ζ = 1 := rfl
      rw [this]
      by_cases h : toSink q = ζ <;> simp [h] <;> grind
    simp only [e, ← csum_mul_left]
    simp only [cwt_join] at ih
    rw [asum_congr fun q => csum_asum_comm _ _ _]
    simp only [← csum_mul_left, ih, K_mul_one]
    rw [asum_Q, asum_sink, asum_sink]
    simp [toSink_qa, sa_inj, envW_qa]

theorem envNorm_castCtx {E E' : Ctx} (h : E = E') (P : Term .q E .one) :
    envNorm (K := K) (P.castCtx h) = envNorm P := by
  subst h; rfl

/-! ### Splits that keep a common prefix on the right -/

theorem frame_pl {Δ F F₁ F₂ X X₁ X₂ : Ctx} (T : Split F F₁ F₂) (h : Δ ++ F = Δ ++ X)
    (h₁ : F₁ = X₁) (h₂ : Δ ++ F₂ = Δ ++ X₂) (δ : CAsn Δ) (σ : CAsn X) :
    ((Split.append (Split.allRight Δ) T).cast h h₁ h₂).pl (Split.cjoin Δ X δ σ) =
      (T.cast (List.append_cancel_left h) h₁ (List.append_cancel_left h₂)).pl σ := by
  obtain rfl := List.append_cancel_left h
  obtain rfl := List.append_cancel_left h₂
  subst h₁
  simp only [Split.pl_cast, CAsn.cast_self, Split.cjoin, Split.pl_append, Split.cat_nil_join]

theorem frame_pr {Δ F F₁ F₂ X X₁ X₂ : Ctx} (T : Split F F₁ F₂) (h : Δ ++ F = Δ ++ X)
    (h₁ : F₁ = X₁) (h₂ : Δ ++ F₂ = Δ ++ X₂) (δ : CAsn Δ) (σ : CAsn X) :
    ((Split.append (Split.allRight Δ) T).cast h h₁ h₂).pr (Split.cjoin Δ X δ σ) =
      Split.cjoin Δ X₂ δ ((T.cast (List.append_cancel_left h) h₁ (List.append_cancel_left h₂)).pr σ) := by
  obtain rfl := List.append_cancel_left h
  obtain rfl := List.append_cancel_left h₂
  subst h₁
  simp only [Split.pr_cast, CAsn.cast_self, Split.cjoin, Split.pr_append, Split.pr_allRight]

theorem blocks_false_pl {Δ X X₁ X₂ : Ctx} {bs : List (Ctx × Bool)}
    (h : ((Δ, false) :: bs).flatMap Prod.fst = Δ ++ X)
    (h₁ : (((Δ, false) :: bs).filter (·.2)).flatMap Prod.fst = X₁)
    (h₂ : (((Δ, false) :: bs).filter (!·.2)).flatMap Prod.fst = Δ ++ X₂) (δ : CAsn Δ) (σ : CAsn X) :
    ((Split.blocks ((Δ, false) :: bs)).cast h h₁ h₂).pl (Split.cjoin Δ X δ σ) =
      ((Split.blocks bs).cast (List.append_cancel_left (h : Δ ++ _ = Δ ++ X)) h₁
        (List.append_cancel_left (h₂ : Δ ++ _ = Δ ++ X₂))).pl σ :=
  frame_pl (Split.blocks bs) h h₁ h₂ δ σ

theorem blocks_false_pr {Δ X X₁ X₂ : Ctx} {bs : List (Ctx × Bool)}
    (h : ((Δ, false) :: bs).flatMap Prod.fst = Δ ++ X)
    (h₁ : (((Δ, false) :: bs).filter (·.2)).flatMap Prod.fst = X₁)
    (h₂ : (((Δ, false) :: bs).filter (!·.2)).flatMap Prod.fst = Δ ++ X₂) (δ : CAsn Δ) (σ : CAsn X) :
    ((Split.blocks ((Δ, false) :: bs)).cast h h₁ h₂).pr (Split.cjoin Δ X δ σ) =
      Split.cjoin Δ X₂ δ (((Split.blocks bs).cast (List.append_cancel_left (h : Δ ++ _ = Δ ++ X)) h₁
        (List.append_cancel_left (h₂ : Δ ++ _ = Δ ++ X₂))).pr σ) :=
  frame_pr (Split.blocks bs) h h₁ h₂ δ σ

/-- An arm of a classical `if`: the padding is traced out, leaving the arm's own tensor. -/
theorem arm_tensor {Δ E E₁ E₂ : Ctx} {a : Ty} (S : Split (Δ ++ E) E₁ (Δ ++ E₂)) (T : Split E E₁ E₂)
    (hpl : ∀ (δ : CAsn Δ) (σ : CAsn E), S.pl (Split.cjoin Δ E δ σ) = T.pl σ)
    (hpr : ∀ (δ : CAsn Δ) (σ : CAsn E), S.pr (Split.cjoin Δ E δ σ) = Split.cjoin Δ E₂ δ (T.pr σ))
    (P : Term .q E₁ .one) (hP : envNorm (K := K) P = 1) (d : Term .q (Δ ++ E₂) a)
    (δ δ' : CAsn Δ) (β β' : Asn a) :
    csum E (fun σ => (cwt E σ : K) * (sem (Term.letUnit S P d) (Split.cjoin Δ E δ σ) β *
      star (sem (Term.letUnit S P d) (Split.cjoin Δ E δ' σ) β'))) =
      csum E₂ (fun σ => cwt E₂ σ * (sem d (Split.cjoin Δ E₂ δ σ) β *
        star (sem d (Split.cjoin Δ E₂ δ' σ) β'))) := by
  simp only [sem, hpl, hpr]
  rw [csum_split T]
  simp only [Split.pl_join, Split.pr_join, cwt_join]
  rw [csum_prod (fun σ₁ => sem P σ₁ ((), ())) (fun σ₁ => sem P σ₁ ((), ()))
    (fun σ₂ => sem d (Split.cjoin Δ E₂ δ σ₂) β) (fun σ₂ => sem d (Split.cjoin Δ E₂ δ' σ₂) β')]
  unfold envNorm at hP
  rw [hP, K_one_mul]

/-! ### Discarding the control -/

theorem ite_true_of {p : Prop} [Decidable p] {α : Type} (hp : p) (a b : α) :
    (if p then a else b) = a := by simp [hp]

theorem ite_false_of {p : Prop} [Decidable p] {α : Type} (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [hp]

/-- The qubit received by a sink. -/
def ofSink (ζ : Asn sink) : Asn Q :=
  ((split (xs := Q.ports true) (ys := Ty.one.ports false) ζ.2).1,
    (split (xs := Q.ports false) (ys := Ty.one.ports true) ζ.1).1)

theorem ofSink_toSink (y : Asn Q) : ofSink (toSink y) = y := by
  obtain ⟨⟨i, ⟨⟩⟩, ⟨⟩⟩ := y
  rfl

theorem toSink_ofSink (ζ : Asn sink) : toSink (ofSink ζ) = ζ := by
  obtain ⟨⟨⟩, ⟨k, ⟨⟩⟩⟩ := ζ
  rfl

theorem toSink_eq_iff (y : Asn Q) (ζ : Asn sink) : toSink y = ζ ↔ y = ofSink ζ :=
  ⟨fun h => h ▸ (ofSink_toSink y).symm, fun h => h ▸ toSink_ofSink ζ⟩

omit [CliffordT K] in
theorem asum_sink_toSink (F : Asn sink → K) : asum sink F = asum Q (fun y => F (toSink y)) := by
  rw [asum_sink, asum_Q]; rfl

omit [CliffordT K] in
@[simp] theorem envW_sink (ζ : Asn sink) : Ty.envW (K := K) sink ζ = 1 := rfl

theorem sem_discard (a : Ty) (h : a.quantum = true) (x : Asn a) (y : Asn Q) (σ₂ : CAsn [sink])
    (β : Asn a) :
    (sem (discardCtrl a h) (x, (y, σ₂)) β : K) =
      (if toSink y = σ₂.1 then 1 else 0) * (if β = x then 1 else 0) := by
  show sem sinkApp (y, (σ₂.1, ())) ((), ()) * sem (Term.var (m := .q) a h) (x, ()) β = _
  rw [sem_sinkApp]
  rfl

theorem tensor_asn_eq_iff {A B : Ty} (γ : Asn (.tensor A B)) (u : Asn A) (v : Asn B) :
    (((split γ.1).1, (split γ.2).1) = u ∧ ((split γ.1).2, (split γ.2).2) = v) ↔
      γ = (append u.1 v.1, append u.2 v.2) := by
  obtain ⟨g₁, g₂⟩ := γ
  constructor
  · rintro ⟨rfl, rfl⟩
    exact Prod.ext (Basis.append_split (xs := A.ports true) (ys := B.ports true) g₁).symm
      (Basis.append_split (xs := A.ports false) (ys := B.ports false) g₂).symm
  · rintro ⟨⟩
    simp [Basis.split_append]

/-- Discarding the control into a fresh sink and tracing it. -/
theorem discard_tensor {Γ X E : Ctx} {a : Ty} (h : a.quantum = true) (eTop : Split E X [sink])
    (m : Term .q (Γ ++ X) (.tensor a Q)) (ρ ρ' : CAsn Γ) (β β' : Asn a) :
    csum E (fun σ => (cwt E σ : K) *
      (sem (Term.letPair (Split.append (Split.allLeft Γ) eTop) m (discardCtrl a h))
          (Split.cjoin Γ E ρ σ) β *
        star (sem (Term.letPair (Split.append (Split.allLeft Γ) eTop) m (discardCtrl a h))
          (Split.cjoin Γ E ρ' σ) β'))) =
    csum X (fun σ₁ => cwt X σ₁ * asum Q (fun y =>
      sem m (Split.cjoin Γ X ρ σ₁) (append β.1 y.1, append β.2 y.2) *
        star (sem m (Split.cjoin Γ X ρ' σ₁) (append β'.1 y.1, append β'.2 y.2)))) := by
  have hL : ∀ (ρ : CAsn Γ) (σ₁ : CAsn X) (ζ : Asn sink) (β : Asn a),
      (sem (Term.letPair (Split.append (Split.allLeft Γ) eTop) m (discardCtrl a h))
          (Split.cjoin Γ E ρ (eTop.join σ₁ (ζ, ()))) β : K) =
        sem m (Split.cjoin Γ X ρ σ₁) (append β.1 (ofSink ζ).1, append β.2 (ofSink ζ).2) := by
    intro ρ σ₁ ζ β
    simp only [sem]
    rw [Split.cjoin, Split.pl_append, Split.pr_append, Split.pl_allLeft, Split.pl_join,
      Split.pr_join, Split.cat_nil_join]
    have e : ∀ γ : Asn (Ty.tensor a Q),
        (sem m (Split.join (Split.cat Γ X) ρ σ₁) γ : K) * sem (discardCtrl a h)
          (((split γ.1).1, (split γ.2).1), (((split γ.1).2, (split γ.2).2), (ζ, ()))) β =
        if γ = ((append β.1 (ofSink ζ).1, append β.2 (ofSink ζ).2) : Asn (Ty.tensor a Q)) then
          sem m (Split.join (Split.cat Γ X) ρ σ₁) γ else 0 := by
      intro γ
      rw [sem_discard, ite01_mul]
      have key : (toSink ((split γ.1).2, (split γ.2).2) = (ζ, ()).1 ∧
          β = ((split γ.1).1, (split γ.2).1)) ↔
          γ = ((append β.1 (ofSink ζ).1, append β.2 (ofSink ζ).2) : Asn (Ty.tensor a Q)) := by
        rw [toSink_eq_iff, and_comm, eq_comm (a := β), tensor_asn_eq_iff]
        exact Iff.rfl
      by_cases hc : γ = ((append β.1 (ofSink ζ).1, append β.2 (ofSink ζ).2) : Asn (Ty.tensor a Q))
      · rw [ite_true_of (key.mpr hc), ite_true_of hc, K_mul_one]
      · have hn : ¬ (toSink ((split γ.1).2, (split γ.2).2) = (ζ, ()).1 ∧
            β = ((split γ.1).1, (split γ.2).1)) := fun h' => hc (key.mp h')
        rw [ite_false_of hn, ite_false_of hc, K_mul_zero]
    rw [asum_congr e, asum_ite_eq]
  rw [csum_split eTop]
  refine csum_congr fun σ₁ => ?_
  simp only [csum, cwt_join, cwt, envW_sink, hL]
  rw [asum_sink_toSink, asum_mul_left]
  refine asum_congr fun y => ?_
  rw [ofSink_toSink]
  grind

/-! ### The traced `mux` -/

omit [CliffordT K] in
/-- Factorisation of a traced, control-diagonal `mux` over disjoint environments. -/
theorem csum_mux {Γc Γa : Ctx} (C C' : CAsn Γc → Asn Q → K) (A A' : CAsn Γa → Asn Q → K) :
    csum Γc (fun σc => csum Γa (fun σa => cwt Γc σc * cwt Γa σa *
      asum Q (fun y => C σc y * A σa y * star (C' σc y * A' σa y)))) =
    asum Q (fun y => csum Γc (fun σc => cwt Γc σc * (C σc y * star (C' σc y))) *
      csum Γa (fun σa => cwt Γa σa * (A σa y * star (A' σa y)))) := by
  have e : ∀ σc σa, cwt Γc σc * cwt Γa σa *
      asum Q (fun y => C σc y * A σa y * star (C' σc y * A' σa y)) =
      asum Q (fun y => (cwt Γc σc * (C σc y * star (C' σc y))) *
        (cwt Γa σa * (A σa y * star (A' σa y)))) := by
    intro σc σa
    rw [asum_mul_left]
    refine asum_congr fun y => ?_
    rw [star_mul']
    grind
  rw [csum_congr fun σc => csum_congr fun σa => e σc σa]
  rw [csum_congr fun σc => csum_asum_comm Q Γa _, csum_asum_comm]
  refine asum_congr fun y => ?_
  rw [csum_mul_csum]

theorem mux_tensor {Γ Γ₀ Δ Xc Xa X : Ctx} {a : Ty} (s : Split Γ Γ₀ Δ) (eMux : Split X Xc Xa)
    (hf : a.fo = true) (dc : Term .q (Γ₀.map Ty.eraseBit ++ Xc) Q)
    (arm₀ arm₁ : Term .q (Δ.map Ty.eraseBit ++ Xa) a) (ρ ρ' : CAsn (Γ.map Ty.eraseBit))
    (β β' : Asn a) :
    csum X (fun σ₁ => (cwt X σ₁ : K) * asum Q (fun y =>
      sem (Term.awaitQ hf (Term.mux (Split.append (s.map Ty.eraseBit) eMux) dc arm₀ arm₁))
          (Split.cjoin _ X ρ σ₁) (append β.1 y.1, append β.2 y.2) *
        star (sem (Term.awaitQ hf (Term.mux (Split.append (s.map Ty.eraseBit) eMux) dc arm₀ arm₁))
          (Split.cjoin _ X ρ' σ₁) (append β'.1 y.1, append β'.2 y.2)))) =
    asum Q (fun y =>
      csum Xc (fun σc => cwt Xc σc * (sem dc (Split.cjoin _ Xc ((s.map Ty.eraseBit).pl ρ) σc) y *
        star (sem dc (Split.cjoin _ Xc ((s.map Ty.eraseBit).pl ρ') σc) y))) *
      csum Xa (fun σa => cwt Xa σa *
        ((if y.1.1 = 0 then sem arm₀ (Split.cjoin _ Xa ((s.map Ty.eraseBit).pr ρ) σa) β
            else sem arm₁ (Split.cjoin _ Xa ((s.map Ty.eraseBit).pr ρ) σa) β) *
          star (if y.1.1 = 0 then sem arm₀ (Split.cjoin _ Xa ((s.map Ty.eraseBit).pr ρ') σa) β'
            else sem arm₁ (Split.cjoin _ Xa ((s.map Ty.eraseBit).pr ρ') σa) β')))) := by
  rw [csum_split eMux]
  simp only [cwt_join, sem, Split.cjoin, Split.pl_append, Split.pr_append, Split.pl_join,
    Split.pr_join, Basis.split_append]
  exact csum_mux _ _ _ _

theorem tensor_cif {Γ Γ₀ Δ : Ctx} {a : Ty} (hfo : a.fo = true) (s : Split Γ Γ₀ Δ)
    (dc : Dilated Γ₀ .bit) (d₀ d₁ : Dilated Δ a) (ρ ρ' : CAsn (Γ.map Ty.eraseBit))
    (β β' : Asn a.eraseBit) :
    Dilated.tensor (K := K) (⟨_, _, cifBody hfo s dc.body d₀.body d₁.body⟩ : Dilated Γ a) ρ ρ' β β' =
      asum Q (fun y => dc.tensor ((s.map Ty.eraseBit).pl ρ) ((s.map Ty.eraseBit).pl ρ') y y *
        (if y.1.1 = 0 then d₀.tensor ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ') β β'
          else d₁.tensor ((s.map Ty.eraseBit).pr ρ) ((s.map Ty.eraseBit).pr ρ') β β')) := by
  unfold Dilated.tensor cifBody
  refine (discard_tensor _ _ _ _ _ _ _).trans ?_
  refine (mux_tensor s _ _ _ _ _ _ _ _ _).trans ?_
  refine asum_congr fun y => ?_
  congr 1
  by_cases hy : y.1.1 = 0
  · simp only [ite_true_of hy]
    refine arm_tensor _ _ (fun δ σ => blocks_false_pl _ _ _ δ σ) (fun δ σ => blocks_false_pr _ _ _ δ σ)
      _ ?_ _ _ _ _ _
    rw [envNorm_castCtx, drain_norm]
  · simp only [ite_false_of hy]
    refine arm_tensor _ _ (fun δ σ => blocks_false_pl _ _ _ δ σ) (fun δ σ => blocks_false_pr _ _ _ δ σ)
      _ ?_ _ _ _ _ _
    rw [envNorm_castCtx, drain_norm]


/-! ## Dilation adequacy -/

/-- Dilation adequacy by induction on the derivation. -/
theorem cpm_dilateM : {m : Mode} → {Γ : Ctx} → {a : Ty} → (t : Term m Γ a) → (h : m = .c) →
    ∀ ρ ρ' β β', (cpm t ρ ρ' β β' : K) = (dilateM t h).tensor ρ ρ' β β'
  | _, _, _, .var a _, rfl, ρ, ρ', β, β' => (tensor_var a _ ρ ρ' β β').symm
  | _, _, _, .unit, rfl, ρ, ρ', β, β' => (tensor_unit ρ ρ' β β').symm
  | _, _, _, .exch e t, rfl, ρ, ρ', β, β' => by
    refine Eq.trans ?_ (tensor_exch e (dilateM t rfl) ρ ρ' β β').symm
    exact cpm_dilateM t rfl _ _ _ _
  | _, _, _, .lam t, rfl, ρ, ρ', β, β' => cpm_dilateM t rfl _ _ _ _
  | _, _, _, .app s f x, rfl, ρ, ρ', β, β' => by
    refine Eq.trans ?_ (tensor_app s (dilateM f rfl) (dilateM x rfl) ρ ρ' β β').symm
    simp only [cpm, cpm_dilateM f rfl, cpm_dilateM x rfl]
  | _, _, _, .pair s f x, rfl, ρ, ρ', β, β' => by
    refine Eq.trans ?_ (tensor_pair s (dilateM f rfl) (dilateM x rfl) ρ ρ' β β').symm
    simp only [cpm, cpm_dilateM f rfl, cpm_dilateM x rfl]
  | _, _, _, .letUnit s f x, rfl, ρ, ρ', β, β' => by
    refine Eq.trans ?_ (tensor_letUnit s (dilateM f rfl) (dilateM x rfl) ρ ρ' β β').symm
    simp only [cpm, cpm_dilateM f rfl, cpm_dilateM x rfl]
  | _, _, _, .letPair s f x, rfl, ρ, ρ', β, β' => by
    refine Eq.trans ?_ (tensor_letPair s (dilateM f rfl) (dilateM x rfl) ρ ρ' β β').symm
    simp only [cpm, cpm_dilateM x rfl]
    exact asum_congr fun α => asum_congr fun α' =>
      congrArg (· * _) (cpm_dilateM f rfl _ _ α α')
  | _, _, _, .embed hΓ ha t, rfl, ρ, ρ', β, β' => (tensor_embed hΓ ha t ρ ρ' β β').symm
  | _, _, _, .meas, rfl, _, _, β, β' => (measBody_tensor β β').symm
  | _, _, _, .bconst b, rfl, _, _, β, β' => (ketBody_tensor b β β').symm
  | _, _, _, .ket b, rfl, _, _, β, β' => (ketBody_tensor b β β').symm
  | _, _, _, .glob _ body, rfl, ρ, ρ', β, β' => cpm_dilateM body rfl ρ ρ' β β'
  | _, _, _, .cwhile i hfo body, rfl, ρ, ρ', β, β' => (tensor_cwhile i hfo body ρ ρ' β β').symm
  | _, _, _, .cif hfo s c t e, rfl, ρ, ρ', β, β' => by
    refine Eq.trans ?_ (tensor_cif hfo s (dilateM c rfl) (dilateM t rfl) (dilateM e rfl) ρ ρ' β β').symm
    simp only [cpm, cpm_dilateM c rfl, cpm_dilateM t rfl, cpm_dilateM e rfl]
    exact bsum_congr fun p => Eq.symm (bsum_nil _)

/-- **Dilation adequacy**: `⟦M⟧_CPM` is the dilated pure tensor with the environment
inputs prepared in `|1⟩` and the environment sinks traced. -/
theorem cpm_eq_dilate {Γ : Ctx} {a : Ty} (t : Term .c Γ a) (ρ ρ' : CAsn (Γ.map Ty.eraseBit))
    (β β' : Asn a.eraseBit) : (cpm t ρ ρ' β β' : K) = (dilate t).tensor ρ ρ' β β' :=
  cpm_dilateM t rfl ρ ρ' β β'

end

end Qif
