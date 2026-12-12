import Qif.Circuit.Close
import Qif.Circuit.Ports

/-!
# Routing, `inj`, `closeAll` and padding

All routing is generated from block swaps (`bswap`), parallel identities and `recast`.
`recast h` is a `regroup` along a port-list equality: it denotes the identity and is free in
simulation (the flat index does not change).  Using it instead of `Eq.rec` keeps every compiled
circuit reducible by the kernel.  See `docs/architecture-plan.md` §6.2–6.4.
-/

namespace Qif

namespace Circuit

/-- Identity along a port-list equality (a `regroup`, i.e. a relabelling). -/
def recast {xs ys : Ports} (h : xs = ys) : Circuit xs ys :=
  regroup xs ys (congrArg List.prod h)

/-! ## Block permutations -/

/-- Concatenation of blocks. -/
def bflat : List Ports → Ports
  | [] => []
  | b :: bs => b ++ bflat bs

/-- Block `i` (or `[]`). -/
def blockAt : List Ports → Nat → Ports
  | [], _ => []
  | b :: _, 0 => b
  | _ :: bs, i + 1 => blockAt bs i

/-- Remove block `i`. -/
def dropAt : List Ports → Nat → List Ports
  | [], _ => []
  | _ :: bs, 0 => bs
  | b :: bs, i + 1 => b :: dropAt bs i

/-- Repeatedly select a block by its index among the *remaining* blocks. -/
def selectAll : List Ports → List Nat → List Ports
  | bs, [] => bs
  | bs, i :: is => blockAt bs i :: selectAll (dropAt bs i) is

/-- Move block `i` to the front. -/
def pick : (bs : List Ports) → (i : Nat) → Circuit (bflat bs) (blockAt bs i ++ bflat (dropAt bs i))
  | [], _ => id []
  | _ :: _, 0 => id _
  | b :: bs, i + 1 =>
    par (id b) (pick bs i) ⨾
    recast (List.append_assoc b (blockAt bs i) (bflat (dropAt bs i))).symm ⨾
    par (bswap b (blockAt bs i)) (id (bflat (dropAt bs i))) ⨾
    recast (List.append_assoc (blockAt bs i) b (bflat (dropAt bs i)))

/-- Permute blocks: `is` are indices into the remaining blocks (see `selectAll`). -/
def permute : (bs : List Ports) → (is : List Nat) → Circuit (bflat bs) (bflat (selectAll bs is))
  | _, [] => id _
  | bs, i :: is => pick bs i ⨾ par (id (blockAt bs i)) (permute (dropAt bs i) is)

/-- A block permutation between two port lists given up to association. -/
def shuffle (bs : List Ports) (is : List Nat) {xs ys : Ports} (h₁ : xs = bflat bs)
    (h₂ : bflat (selectAll bs is) = ys) : Circuit xs ys :=
  recast h₁ ⨾ permute bs is ⨾ recast h₂

/-- Normalise block-permutation side conditions. -/
macro "blocks" : tactic =>
  `(tactic| simp only [inputs, outputs, ctxPorts, Ty.ports, bflat, selectAll, blockAt, dropAt,
    List.append_assoc, List.append_nil, List.nil_append, List.cons_append, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_true, ite_false])

/-! ## Routing from contexts -/

end Circuit

namespace Split

/-- No element with ports of polarity `sgn` goes left. -/
def leftFree (sgn : Bool) : Split Γ Γ₁ Γ₂ → Bool
  | .nil => true
  | .left (a := a) s => (a.ports sgn).isEmpty && leftFree sgn s
  | .right s => leftFree sgn s

/-- Ignoring the elements without ports of polarity `sgn`, every left element precedes every
right element: routing along the split is then a mere relabelling. -/
def inOrder (sgn : Bool) : Split Γ Γ₁ Γ₂ → Bool
  | .nil => true
  | .left s => inOrder sgn s
  | .right (a := a) s => if (a.ports sgn).isEmpty then inOrder sgn s else leftFree sgn s

theorem ports_of_leftFree (sgn : Bool) : (s : Split Γ Γ₁ Γ₂) → s.leftFree sgn = true →
    ctxPorts sgn Γ₁ = [] ∧ ctxPorts sgn Γ = ctxPorts sgn Γ₂
  | .nil, _ => ⟨rfl, rfl⟩
  | .left (a := a) s, h => by
    simp only [leftFree, Bool.and_eq_true, List.isEmpty_iff] at h
    have := ports_of_leftFree sgn s h.2
    simp [ctxPorts, h.1, this.1, this.2]
  | .right s, h => by
    have := ports_of_leftFree sgn s h
    simp [ctxPorts, this.1, this.2]

theorem ports_of_inOrder (sgn : Bool) : (s : Split Γ Γ₁ Γ₂) → s.inOrder sgn = true →
    ctxPorts sgn Γ = ctxPorts sgn Γ₁ ++ ctxPorts sgn Γ₂
  | .nil, _ => rfl
  | .left s, h => by
    simp only [ctxPorts, ports_of_inOrder sgn s h, List.append_assoc]
  | .right (a := a) s, h => by
    simp only [inOrder] at h
    split at h
    · rename_i he
      simp only [List.isEmpty_iff] at he
      simp [ctxPorts, he, ports_of_inOrder sgn s h]
    · have := ports_of_leftFree sgn s h
      simp [ctxPorts, this.1, this.2]

end Split

namespace Circuit

/-- `Γ^± → Γ₁^± ++ Γ₂^±` along a split.  When the split is `inOrder` (e.g. it only interleaves
port-less environment wires), the routing is a single relabelling. -/
def routeSplit (sgn : Bool) : Split Γ Γ₁ Γ₂ → Circuit (ctxPorts sgn Γ) (ctxPorts sgn Γ₁ ++ ctxPorts sgn Γ₂)
  | s =>
    if h : s.inOrder sgn = true then recast (Split.ports_of_inOrder sgn s h) else
    match s with
    | .nil => id []
    | .left (a := a) (Γ₁ := Γ₁) (Γ₂ := Γ₂) s =>
      par (id (a.ports sgn)) (routeSplit sgn s) ⨾
      recast (List.append_assoc (a.ports sgn) (ctxPorts sgn Γ₁) (ctxPorts sgn Γ₂)).symm
    | .right (a := a) (Γ₁ := Γ₁) (Γ₂ := Γ₂) s =>
      par (id (a.ports sgn)) (routeSplit sgn s) ⨾
      recast (List.append_assoc (a.ports sgn) (ctxPorts sgn Γ₁) (ctxPorts sgn Γ₂)).symm ⨾
      par (bswap (a.ports sgn) (ctxPorts sgn Γ₁)) (id (ctxPorts sgn Γ₂)) ⨾
      recast (List.append_assoc (ctxPorts sgn Γ₁) (a.ports sgn) (ctxPorts sgn Γ₂))

/-- The inverse direction `Γ₁^± ++ Γ₂^± → Γ^±`. -/
def routeSplitInv (sgn : Bool) (s : Split Γ Γ₁ Γ₂) :
    Circuit (ctxPorts sgn Γ₁ ++ ctxPorts sgn Γ₂) (ctxPorts sgn Γ) :=
  adjoint (routeSplit sgn s)

/-- `Γ^± → Δ^±` along an exchange. -/
def routeExch (sgn : Bool) : Exchange Γ Δ → Circuit (ctxPorts sgn Γ) (ctxPorts sgn Δ)
  | .refl => id _
  | .swap (a := a) (b := b) (Γ := Γ) =>
    recast (List.append_assoc (a.ports sgn) (b.ports sgn) (ctxPorts sgn Γ)).symm ⨾
    par (bswap (a.ports sgn) (b.ports sgn)) (id (ctxPorts sgn Γ)) ⨾
    recast (List.append_assoc (b.ports sgn) (a.ports sgn) (ctxPorts sgn Γ))
  | .keep (a := a) e => par (id (a.ports sgn)) (routeExch sgn e)
  | .comp e₁ e₂ => routeExch sgn e₁ ⨾ routeExch sgn e₂

/-! ## `inj`, closure of all pending leaves, padding -/

/-- `inj n N` on `(x, work)`: `(i, r) ↦ (k mod N, ⌊k/N⌋)` with `k = r·n + i` (tex p. 2).
Two transposes of a two-register layout, as in Python. -/
def injCircuit (n N : Nat) : Circuit [n, N] [N, n] :=
  bswap [n] [N] ⨾ regroup [N, n] [n, N] (by simp [Nat.mul_comm]) ⨾ bswap [n] [N]

/-- Close the pending leaves `ws` one at a time, in leaf order (tex p. 3, Python `link`). -/
def closeAll : (ws : Ports) → Circuit (ws ++ xs) (ws ++ ys) → Circuit (xs ++ borrow ws) (ys ++ borrow ws)
  | [], U => recast (List.append_nil xs) ⨾ U ⨾ recast (List.append_nil ys).symm
  | w :: ws, U =>
    recast (List.append_assoc xs [w, w] (borrow ws)).symm ⨾
    closeAll ws (recast (List.append_assoc ws xs [w, w]).symm ⨾ closeFirst U ⨾
      recast (List.append_assoc ws ys [w, w])) ⨾
    recast (List.append_assoc ys [w, w] (borrow ws))

/-- Pad a value's work register by an idle factor `k` (tex §4, lexicographic `R ≅ R_b ⊗ ℂ^k`). -/
def pad {xs ys : Ports} {rb sb : Nat} (B : Circuit (xs ++ [rb]) (ys ++ [sb])) (k : Nat) :
    Circuit (xs ++ [rb * k]) (ys ++ [sb * k]) :=
  regroup (xs ++ [rb * k]) ((xs ++ [rb]) ++ [k]) (by simp [List.prod_append]) ⨾
  par B (id [k]) ⨾
  regroup ((ys ++ [sb]) ++ [k]) (ys ++ [sb * k]) (by simp [List.prod_append])

/-- Number of IR nodes that act non-trivially (gates and block swaps). -/
def records : Circuit xs ys → Nat
  | gate _ | bswap _ _ => 1
  | id _ | regroup _ _ _ => 0
  | comp c₁ c₂ | par c₁ c₂ | mux c₁ c₂ => c₁.records + c₂.records
  | adjoint c => c.records

end Circuit

end Qif
