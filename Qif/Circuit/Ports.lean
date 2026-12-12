import Qif.Syntax

/-!
# Circuit boundaries of typed terms

`Γ ⊢ A` compiles to a circuit `Γ⁺ A⁻ → Γ⁻ A⁺` (`qif-machine.tex`, interface table), leaves in
left-to-right order.  `ctxPorts` is a direct recursion (rather than `flatMap`) so that
`ctxPorts s (a :: Γ) = a.ports s ++ ctxPorts s Γ` holds by `rfl`.
-/

namespace Qif

/-- Ports of a type; `true` = positive. Arrow domains reverse polarity. -/
def Ty.ports (positive : Bool) : Ty → Ports
  | .one => []
  | .bit => if positive then [2] else []
  | .qudit d _ => if positive then [d] else []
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

/-- Every port of a type has positive dimension. -/
theorem Ty.ports_pos : (a : Ty) → (s : Bool) → ∀ d ∈ a.ports s, 0 < d
  | .one, _, d, h => by simp [Ty.ports] at h
  | .bit, s, d, h => by cases s <;> simp [Ty.ports] at h <;> omega
  | .qudit e he, s, d, h => by cases s <;> simp [Ty.ports] at h; omega
  | .tensor a b, s, d, h | .seq a b, s, d, h => by
    simp only [Ty.ports, List.mem_append] at h
    rcases h with h | h
    · exact ports_pos a s d h
    · exact ports_pos b s d h
  | .arr a b, s, d, h => by
    simp only [Ty.ports, List.mem_append] at h
    rcases h with h | h
    · exact ports_pos a _ d h
    · exact ports_pos b s d h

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

/-- `norm` preserves the product of the ports of each polarity (casts are regroupings). -/
theorem Ty.ports_prod_norm : (a : Ty) → (s : Bool) → (a.norm.ports s).prod = (a.ports s).prod
  | .one, s => by cases s <;> rfl
  | .bit, _ => rfl
  | .qudit _ _, _ => rfl
  | .tensor a b, s => by
    have ha := ports_prod_norm a s
    have hb := ports_prod_norm b s
    simp only [Ty.norm]
    split
    · next n hn m hm e1 e2 =>
      rw [e1] at ha; rw [e2] at hb
      cases s
      · simp only [Ty.ports, Bool.false_eq_true, ite_false, List.prod_nil, List.prod_append]
          at ha hb ⊢
        rw [← ha, ← hb]; rfl
      · simp only [Ty.ports, ite_true, List.prod_cons, List.prod_nil, Nat.mul_one,
          List.prod_append] at ha hb ⊢
        rw [← ha, ← hb]
    · simp [Ty.ports, List.prod_append, ha, hb]
  | .seq a b, s => by
    simp [Ty.norm, Ty.ports, List.prod_append, ports_prod_norm a s, ports_prod_norm b s]
  | .arr a b, s => by
    simp [Ty.norm, Ty.ports, List.prod_append, ports_prod_norm a, ports_prod_norm b s]

theorem Ty.ports_prod_of_norm {a b : Ty} (h : a.norm = b.norm) (s : Bool) :
    (a.ports s).prod = (b.ports s).prod := by
  rw [← ports_prod_norm a s, ← ports_prod_norm b s, h]

end Qif
