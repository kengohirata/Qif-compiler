import Qif.Circuit.Basic
import Qif.Circuit.Ports

/-!
# Block routing

All routing is generated forward from block swaps (`bswap`), parallel identities and `recast`.
`recast h` is a `regroup` along a port-list equality: it denotes the identity and is free in
simulation (the flat index does not change).  No routing circuit is ever obtained by inverting
another one.  See `docs/architecture-plan.md` §3.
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

end Circuit

namespace Circuit

/-- Number of IR nodes that act non-trivially (gates and block swaps). -/
def records : Circuit xs ys → Nat
  | gate _ | bswap _ _ => 1
  | id _ | regroup _ _ _ => 0
  | comp c₁ c₂ | par c₁ c₂ | mux c₁ c₂ => c₁.records + c₂.records

end Circuit

end Qif
