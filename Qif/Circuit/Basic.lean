import Qif.Circuit.Gate

/-!
# The structured circuit IR

`Circuit xs ys` is a unitary from the wires `xs` to the wires `ys`, built from primitive gates,
block swaps, regroupings (identity on the big-endian flat index), sequential and parallel
composition, coherent control (`mux`, control **last**) and adjoints.  Its matrix semantics is
`QifProof/Circuit/Semantics.lean`.  See `docs/architecture-plan.md` §6.2–6.3.
-/

namespace Qif

inductive Circuit : Ports → Ports → Type where
  /-- Identity on `xs`. -/
  | id (xs : Ports) : Circuit xs xs
  /-- A primitive gate on its own wires. -/
  | gate (g : Gate) : Circuit g.ports g.ports
  /-- Block swap: `|a⟩|b⟩ ↦ |b⟩|a⟩`. -/
  | bswap (xs ys : Ports) : Circuit (xs ++ ys) (ys ++ xs)
  /-- Reinterpret the same flat (big-endian) index with other wire dimensions. -/
  | regroup (xs ys : Ports) (h : xs.prod = ys.prod) : Circuit xs ys
  /-- Sequential composition: first `c₁`, then `c₂`. -/
  | comp : Circuit xs ys → Circuit ys zs → Circuit xs zs
  /-- Parallel composition (Kronecker product). -/
  | par : Circuit xs ys → Circuit us vs → Circuit (xs ++ us) (ys ++ vs)
  /-- Coherent control `arm₀ ⊗ |0⟩⟨0| + arm₁ ⊗ |1⟩⟨1|`, the control qubit **last**. -/
  | mux : Circuit xs ys → Circuit xs ys → Circuit (xs ++ [2]) (ys ++ [2])
  /-- The adjoint (inverse) circuit. -/
  | adjoint : Circuit xs ys → Circuit ys xs

namespace Circuit

/-- Sequential composition, in execution order. -/
infixr:60 " ⨾ " => Circuit.comp

/-- Transport a circuit along equalities of its port lists. -/
def castPorts {xs xs' ys ys' : Ports} (h₁ : xs = xs') (h₂ : ys = ys') (c : Circuit xs ys) :
    Circuit xs' ys' :=
  match h₁, h₂ with
  | rfl, rfl => c

/-- Identity on a new leading wire: `id_[w] ⊗ c`. -/
def onTail (w : Nat) (c : Circuit xs ys) : Circuit (w :: xs) (w :: ys) := par (id [w]) c

/-- The two-wire swap. -/
def swap (x y : Nat) : Circuit [x, y] [y, x] := bswap [x] [y]

/-- Controlled circuit with the control **first** on both sides.
`ctrl false c` applies `c` when the control is `|0⟩`, `ctrl true c` when it is `|1⟩`. -/
def ctrl (onOne : Bool) (c : Circuit xs xs) : Circuit (2 :: xs) (2 :: xs) :=
  bswap [2] xs ⨾
  (if onOne then mux (id xs) c else mux c (id xs)) ⨾
  bswap xs [2]

/-- Choose between two circuits on the same wires by a control qubit that enters first and
leaves last: `|c⟩|ψ⟩ ↦ (arm_c |ψ⟩)|c⟩`.  This is the original skeleton construction
(negatively controlled `arm₀`, positively controlled `arm₁`, then a swap). -/
def muxOf (arm0 arm1 : Circuit xs xs) : Circuit (2 :: xs) (xs ++ [2]) :=
  ctrl false arm0 ⨾ ctrl true arm1 ⨾ bswap [2] xs

/-- `muxOf` for two primitive gates on the same wires. For single-qubit gates the port
equality is discharged by `decide`, e.g. `muxGate .x .h : Circuit [2,2] [2,2]`. -/
def muxGate (arm0 arm1 : Gate) (h : arm1.ports = arm0.ports := by decide) :
    Circuit (2 :: arm0.ports) (arm0.ports ++ [2]) :=
  muxOf (gate arm0) (castPorts h h (gate arm1))

/-- Number of IR nodes. -/
def size : Circuit xs ys → Nat
  | id _ | gate _ | bswap _ _ | regroup _ _ _ => 1
  | comp c₁ c₂ | par c₁ c₂ | mux c₁ c₂ => c₁.size + c₂.size + 1
  | adjoint c => c.size + 1

/-- Number of primitive gate occurrences (routing excluded). -/
def gateCount : Circuit xs ys → Nat
  | gate _ => 1
  | id _ | bswap _ _ | regroup _ _ _ => 0
  | comp c₁ c₂ | par c₁ c₂ | mux c₁ c₂ => c₁.gateCount + c₂.gateCount
  | adjoint c => c.gateCount

/-- Every circuit preserves the total dimension. -/
theorem prod_eq : (c : Circuit xs ys) → xs.prod = ys.prod
  | id _ => rfl
  | gate _ => rfl
  | bswap xs ys => by simp [Nat.mul_comm]
  | regroup _ _ h => h
  | comp c₁ c₂ => (prod_eq c₁).trans (prod_eq c₂)
  | par c₁ c₂ => by simp [prod_eq c₁, prod_eq c₂]
  | mux c₁ _ => by simp [prod_eq c₁]
  | adjoint c => (prod_eq c).symm

end Circuit

export Circuit (muxOf muxGate)

end Qif
