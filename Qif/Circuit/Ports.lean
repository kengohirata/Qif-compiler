import Qif.Syntax

/-!
# Circuit boundaries of typed terms

`Γ ⊢ A` compiles to a circuit `Γ⁺ A⁻ → Γ⁻ A⁺` (`docs/operational-semantics.tex` §4), leaves in
left-to-right order.  `ctxPorts` is a direct recursion (rather than `flatMap`) so that
`ctxPorts s (a :: Γ) = a.ports s ++ ctxPorts s Γ` holds by `rfl`.  All ports are qubits.
-/

namespace Qif

/-- Ports of a type; `true` = positive. Arrow domains reverse polarity. -/
def Ty.ports (positive : Bool) : Ty → Ports
  | .one => []
  | .bit => if positive then [2] else []
  | .qreg k => if positive then qs k else []
  | .tensor a b | .seq a b => ports positive a ++ ports positive b
  | .arr a b => ports (!positive) a ++ ports positive b

/-- Ports of a context, variables in order. -/
def ctxPorts (positive : Bool) : Ctx → Ports
  | [] => []
  | a :: Γ => a.ports positive ++ ctxPorts positive Γ

/-- `Γ⁺ A⁻`. -/
def inputs (Γ : Ctx) (a : Ty) : Ports := ctxPorts true Γ ++ Ty.ports false a

/-- `Γ⁻ A⁺`. -/
def outputs (Γ : Ctx) (a : Ty) : Ports := ctxPorts false Γ ++ Ty.ports true a

theorem ctxPorts_append (s : Bool) : (Γ Δ : Ctx) → ctxPorts s (Γ ++ Δ) = ctxPorts s Γ ++ ctxPorts s Δ
  | [], _ => rfl
  | a :: Γ, Δ => by simp [ctxPorts, ctxPorts_append s Γ Δ]

/-- The positive ports of a gate's type are its wires; it has no negative ports. -/
theorem Gate.ports_ty (g : Gate) : g.ty.ports true = g.ports ∧ g.ty.ports false = [] := by
  cases g <;> exact ⟨rfl, rfl⟩

/-! ## Qubit counts

Every port is a qubit: a type's port list of either polarity is `qs k` for its qubit count
`k = Ty.cnt s a` (`Ty.ports_eq`).  `Ty.pos` / `Ty.neg` are the lengths `a⁺` / `a⁻` of
`docs/manual.md` §4 (`Ty.pos` / `Ty.neg`), and the signed width is `w(a) = a⁺ - a⁻`.
-/

/-- Number of qubit ports of polarity `positive`. -/
def Ty.cnt (positive : Bool) : Ty → Nat
  | .one => 0
  | .bit => if positive then 1 else 0
  | .qreg k => if positive then k else 0
  | .tensor a b | .seq a b => cnt positive a + cnt positive b
  | .arr a b => cnt (!positive) a + cnt positive b

/-- `a⁺`. -/
abbrev Ty.pos (a : Ty) : Nat := a.cnt true
/-- `a⁻`. -/
abbrev Ty.neg (a : Ty) : Nat := a.cnt false

/-- The signed width `w(a) = a⁺ - a⁻` (`w(Q) = 1`, `w(I) = 0`, additive on `⊗` and `◁`,
`w(a ⊸ b) = w(b) - w(a)`). -/
def Ty.w (a : Ty) : Int := (a.pos : Int) - a.neg

theorem Ty.w_arr (a b : Ty) : (Ty.arr a b).w = b.w - a.w := by
  simp only [Ty.w, Ty.pos, Ty.neg, Ty.cnt, Bool.not_true, Bool.not_false]; push_cast; omega
theorem Ty.w_tensor (a b : Ty) : (Ty.tensor a b).w = a.w + b.w := by
  simp only [Ty.w, Ty.pos, Ty.neg, Ty.cnt]; push_cast; omega
theorem Ty.w_seq (a b : Ty) : (Ty.seq a b).w = a.w + b.w := by
  simp only [Ty.w, Ty.pos, Ty.neg, Ty.cnt]; push_cast; omega

/-- Qubit count of a context. -/
def ctxCnt (positive : Bool) : Ctx → Nat
  | [] => 0
  | a :: Γ => a.cnt positive + ctxCnt positive Γ

/-- Signed width of a context. -/
def ctxW (Γ : Ctx) : Int := (ctxCnt true Γ : Int) - ctxCnt false Γ

theorem qs_add (a b : Nat) : qs (a + b) = qs a ++ qs b :=
  (List.replicate_append_replicate (n := a) (m := b) (a := 2)).symm

theorem Gate.cnt_ty (g : Gate) : g.ty.pos = g.arity ∧ g.ty.neg = 0 := by
  cases g <;> exact ⟨rfl, rfl⟩

theorem Ty.ports_eq (s : Bool) : (a : Ty) → a.ports s = qs (a.cnt s)
  | .one => by cases s <;> rfl
  | .bit => by cases s <;> rfl
  | .qreg k => by cases s <;> rfl
  | .tensor a b | .seq a b => by
    simp only [Ty.ports, Ty.cnt, ports_eq s a, ports_eq s b, qs_add]
  | .arr a b => by simp only [Ty.ports, Ty.cnt, ports_eq (!s) a, ports_eq s b, qs_add]

theorem ctxPorts_eq (s : Bool) : (Γ : Ctx) → ctxPorts s Γ = qs (ctxCnt s Γ)
  | [] => rfl
  | a :: Γ => by simp only [ctxPorts, ctxCnt, Ty.ports_eq, ctxPorts_eq s Γ, qs_add]

theorem ctxCnt_append (s : Bool) : (Γ Δ : Ctx) → ctxCnt s (Γ ++ Δ) = ctxCnt s Γ + ctxCnt s Δ
  | [], _ => by simp [ctxCnt]
  | a :: Γ, Δ => by simp only [List.cons_append, ctxCnt, ctxCnt_append s Γ Δ]; omega

/-- A first-order type has no negative ports. -/
theorem Ty.neg_of_fo : (a : Ty) → a.fo = true → a.neg = 0
  | .one, _ | .bit, _ | .qreg _, _ => rfl
  | .tensor a b, h | .seq a b, h => by
    simp only [Ty.fo, Bool.and_eq_true] at h
    have h1 := neg_of_fo a h.1
    have h2 := neg_of_fo b h.2
    simp only [Ty.neg, Ty.cnt] at *
    omega
  | .arr _ _, h => by simp [Ty.fo] at h

/-- Every port is a qubit. -/
theorem Ty.ports_two (a : Ty) (s : Bool) : ∀ d ∈ a.ports s, d = 2 := by
  rw [Ty.ports_eq]; intro d h; exact List.eq_of_mem_replicate h

/-- Every port of a type has positive dimension. -/
theorem Ty.ports_pos (a : Ty) (s : Bool) : ∀ d ∈ a.ports s, 0 < d := by
  intro d h; rw [Ty.ports_two a s d h]; decide

theorem ctxPorts_pos (s : Bool) : (Γ : Ctx) → ∀ d ∈ ctxPorts s Γ, 0 < d
  | [], d, h => by simp [ctxPorts] at h
  | a :: Γ, d, h => by
    simp only [ctxPorts, List.mem_append] at h
    rcases h with h | h
    · exact Ty.ports_pos a s d h
    · exact ctxPorts_pos s Γ d h

theorem prod_pos_of_mem : (xs : Ports) → (∀ d ∈ xs, 0 < d) → 0 < xs.prod
  | [], _ => by decide
  | d :: ds, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h d (by simp)) (prod_pos_of_mem ds (fun e he => h e (by simp [he])))

theorem outputs_prod_pos (Γ : Ctx) (a : Ty) : 0 < (outputs Γ a).prod := by
  apply prod_pos_of_mem
  intro d h
  simp only [outputs, List.mem_append] at h
  rcases h with h | h
  · exact ctxPorts_pos false Γ d h
  · exact Ty.ports_pos a true d h

/-- A regrouping preserves the qubit count of each polarity. -/
theorem Ty.cnt_norm : (a : Ty) → (s : Bool) → a.norm.cnt s = a.cnt s
  | .one, s => by cases s <;> rfl
  | .bit, _ => rfl
  | .qreg _, _ => rfl
  | .tensor a b, s => by
    have ha := cnt_norm a s
    have hb := cnt_norm b s
    simp only [Ty.norm]
    split
    · next n m e1 e2 =>
      rw [e1] at ha; rw [e2] at hb
      cases s <;> simp_all [Ty.cnt]
    · simp [Ty.cnt, ha, hb]
  | .seq a b, s => by simp [Ty.norm, Ty.cnt, cnt_norm a s, cnt_norm b s]
  | .arr a b, s => by simp [Ty.norm, Ty.cnt, cnt_norm a, cnt_norm b s]

theorem Ty.cnt_of_norm {a b : Ty} (h : a.norm = b.norm) (s : Bool) : a.cnt s = b.cnt s := by
  rw [← cnt_norm a s, ← cnt_norm b s, h]

end Qif
