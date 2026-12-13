import Qif.Examples.Regression
import QifProof.Circuit.Lower

/-!
# Worked example: a higher-order cut that uses the closure macro

`docs/qif-machine.tex`, §8 ("A higher-order cut that uses the macro"): for a gate `G : 2 ⊸ 2`,

`x : 2 ⊢ (λf. f x) G : 2`.

The outer application cuts `2 ⊸ 2`; positive composition gives `U|x, w⟩ = |G w, x⟩` with one
pending pair `w`, closed by the macro with two borrowed qubits `s, t`.  We take `G = T` (not
self-adjoint, so `G` and `G†` are distinguishable) and prove:

* **(a)** the term has exactly one pending pair (`betaT_closures`), and the compiled circuit has a
  4-dimensional work register (`s, t`) on both sides (`betaT_work`);
* **(b)** for **every** scalar type, the compiled circuit is `T ⊗ I_work` on the full space,
  borrowed wires included (`betaT_full`): it lowers to the same flat circuit as the closure macro
  on `SWAP ; (I ⊗ T)` (`betaT_lower`, `macroT_lower`), whose matrix is Lemma 1
  (`Circuit.closeFirst_swapThen`);
* **the four-step trace** (`stage1_denote` … `stage4_denote`, every scalar type): with the
  wires of `closeFirst` listed in the IR order,

  `|x,s,t⟩ ↦ |x, Gs, t⟩ ↦ |x, s, t⟩ ↦ |s, x, t⟩ ↦ |Gx, s, t⟩`.

  In terms of the registers `(data, s, t)` of the paper this is
  `|x,s,t⟩ ↦ |Gs,x,t⟩ ↦ |t,x,s⟩ ↦ |t,s,x⟩ ↦ |Gx,s,t⟩`: after stage 1 the IR order is
  `(s, data, t)`, after stages 2 and 3 it is `(s, t, data)`, and stage 4 restores
  `(data, s, t)`.  The block swaps that move registers are free relabellings, so the flat circuit
  is just `T q1; T† q1; T q0` (`betaFlat`): `G` on `s`, `G†` on `s`, `G` on `x`.
-/

namespace Qif.Examples.MachineExample

open Term Mat Regression

/-- `x : 2 ⊢ (λf. f x) G : 2`. -/
def beta (G : Term .q [] QQ) : Term .q [Q] Q := .app' (.lam (.app' (varQ QQ) (varQ Q))) G

/-- The instance `G = T`. -/
abbrev betaT : Term .q [Q] Q := beta (.gate .t)

/-! ## (a) One pending pair -/

/-- The outer cut has exactly one pending pair: one closure macro. -/
theorem betaT_closures : betaT.closures = 1 := by decide +kernel

/-- The work register is `s ⊗ t` (two borrowed qubits) on both sides. -/
theorem betaT_work : (compile betaT).r = 4 ∧ (compile betaT).s = 4 := by decide +kernel

/-! ## (b) `G ⊗ I_work` on the full space -/

/-- The compiled circuit (program wire `x`, then the packed work register `s ⊗ t`). -/
def betaCirc : Circuit ([2] ++ [4]) ([2] ++ [4]) := (compile betaT).circ

/-- The closure macro on `U = SWAP ; (I ⊗ T)`, with the work register unpacked to `[2, 2]`. -/
def macroT : Circuit ([2] ++ [4]) ([2] ++ [4]) :=
  Circuit.par (Circuit.id [2]) (Circuit.regroup [4] [2, 2] rfl) ⨾
  Circuit.closeFirst (Circuit.swapThen (w := 2) (Circuit.gate .t)) ⨾
  Circuit.par (Circuit.id [2]) (Circuit.regroup [2, 2] [4] rfl)

/-- `T` on `s`, `T†` on `s`, `T` on `x` (qubits: `x = q0`, `s = q1`, `t = q2`). -/
def betaFlat : FlatCircuit :=
  { nQubits := 3, gates := [⟨.t, [], [1]⟩, ⟨.tdg, [], [1]⟩, ⟨.t, [], [0]⟩],
    inputs := [0, 1, 2], outputs := [0, 1, 2], inDims := [2, 4], outDims := [2, 4] }

/-- Executable check `lower c = .ok f`. -/
def lowersTo {xs ys : Ports} (c : Circuit xs ys) (f : FlatCircuit) : Bool :=
  match lower c with
  | .ok f' => decide (f' = f)
  | .error _ => false

theorem lower_eq_of_lowersTo {xs ys : Ports} {c : Circuit xs ys} {f : FlatCircuit}
    (h : lowersTo c f = true) : lower c = .ok f := by
  unfold lowersTo at h
  split at h
  · rename_i f' hf
    rw [hf, of_decide_eq_true h]
  · cases h

theorem betaT_lower : lower betaCirc = .ok betaFlat :=
  lower_eq_of_lowersTo (by decide +kernel)

theorem macroT_lower : lower macroT = .ok betaFlat :=
  lower_eq_of_lowersTo (by decide +kernel)

section Generic
variable {K : Type} [Scalar K] [CliffordT K]

/-- Lemma 1 for the macro, with the packed work register. -/
theorem macroT_denote :
    (macroT.denote : Mat K ([2] ++ [4]) ([2] ++ [4])) = Gate.t.mat ⊗ₖ Mat.id [4] := by
  show ((Mat.id [2] : Mat K [2] [2]) ⊗ₖ Mat.regroupMat [2, 2] [4] rfl) ⬝
      (Circuit.closeFirst (Circuit.swapThen (w := 2) (Circuit.gate .t))).denote ⬝
        ((Mat.id [2] : Mat K [2] [2]) ⊗ₖ Mat.regroupMat [4] [2, 2] rfl) = _
  rw [Circuit.closeFirst_swapThen, kron_mul_kron, kron_mul_kron, Mat.id_mul, Mat.mul_id,
    Mat.mul_id]
  unfold Mat.regroupMat
  rw [Mat.ofFun_comp]
  have : (fun x : Basis [4] => Basis.regroup (xs := [2, 2]) (ys := [4]) rfl
      (Basis.regroup (xs := [4]) (ys := [2, 2]) rfl x)) = fun x => x := by
    funext x
    exact Basis.regroup_symm (xs := [4]) (ys := [2, 2]) rfl x
  rw [this, Mat.ofFun_id]
  rfl

/-- **(b)** For every scalar type, the compiled `(λf. f x) T` is `T ⊗ I_work` on the full
space: whatever the borrowed register `s ⊗ t` holds (even entangled with a reference), it is
returned unchanged. -/
theorem betaT_full :
    (betaCirc.denote : Mat K ([2] ++ [4]) ([2] ++ [4])) = Gate.t.mat ⊗ₖ Mat.id [4] := by
  rw [lower_denote_congr betaT_lower macroT_lower, macroT_denote]

end Generic

/-- Independent kernel cross-check of `betaT_full` over `ℚ(ζ₈)` (an `8 × 8` matrix). -/
example : (betaCirc.denote : Mat QOmega ([2] ++ [4]) ([2] ++ [4])) = Gate.t.mat ⊗ₖ Mat.id [4] :=
  @of_decide_eq_true _ (Mat.decEqMat _ _) (by decide +kernel)

/-! ## The four-step trace of the macro -/

/-- `U = SWAP ; (I ⊗ T)`: `U|w, x⟩ = |x, T w⟩` (closed wire first). -/
abbrev U : Circuit [2, 2] [2, 2] := Circuit.swapThen (w := 2) (Circuit.gate .t)

/-- Stage 1, `U` on `(s, data)`: route `s` next to the data, apply `U`. -/
def stage1 : Circuit [2, 2, 2] [2, 2, 2] :=
  Circuit.bswap [2] [2, 2] ⨾ Circuit.onTail 2 (Circuit.bswap [2] [2]) ⨾ Circuit.par U (Circuit.id [2])

/-- Stage 2, `U†` on `(t, data)`. -/
def stage2 : Circuit [2, 2, 2] [2, 2, 2] :=
  Circuit.onTail 2 (Circuit.bswap [2] [2]) ⨾ Circuit.onTail 2 (Circuit.adjoint U)

/-- Stage 3, `SWAP_{s,t}`. -/
def stage3 : Circuit [2, 2, 2] [2, 2, 2] := Circuit.par (Circuit.bswap [2] [2]) (Circuit.id [2])

/-- Stage 4, `U` on `(t, data)`, and restore the order `(data, s, t)`. -/
def stage4 : Circuit [2, 2, 2] [2, 2, 2] :=
  Circuit.onTail 2 U ⨾ Circuit.bswap [2, 2] [2]

section Generic
variable {K : Type} [Scalar K] [CliffordT K]

/-- The macro is the four stages in order. -/
theorem closeFirst_stages :
    ((Circuit.closeFirst U).denote : Mat K [2, 2, 2] [2, 2, 2]) =
      stage4.denote ⬝ stage3.denote ⬝ stage2.denote ⬝ stage1.denote := by
  simp only [Circuit.closeFirst, stage1, stage2, stage3, stage4, Circuit.denote, Mat.mul_assoc]

/-- Stage 1: `|x, s, t⟩ ↦ |x, Gs, t⟩`. -/
theorem stage1_denote :
    (stage1.denote : Mat K [2, 2, 2] [2, 2, 2]) =
      Mat.id [2] ⊗ₖ (Gate.t.mat ⊗ₖ Mat.id [2]) :=
  denote_eq_of_sameLowering (c₂ := Circuit.par (Circuit.id [2])
    (Circuit.par (Circuit.gate .t) (Circuit.id [2]))) (by decide +kernel)

/-- Stage 2: `|x, Gs, t⟩ ↦ |x, s, t⟩`, i.e. `G†` on the middle wire. -/
theorem stage2_denote :
    (stage2.denote : Mat K [2, 2, 2] [2, 2, 2]) =
      Mat.id [2] ⊗ₖ (Gate.tdg.mat ⊗ₖ Mat.id [2]) :=
  denote_eq_of_sameLowering (c₂ := Circuit.par (Circuit.id [2])
    (Circuit.par (Circuit.gate .tdg) (Circuit.id [2]))) (by decide +kernel)

/-- Stage 3: `|x, s, t⟩ ↦ |s, x, t⟩`. -/
theorem stage3_denote :
    (stage3.denote : Mat K [2, 2, 2] [2, 2, 2]) = Mat.bswapMat [2] [2] ⊗ₖ Mat.id [2] := rfl

/-- Stage 4: `|s, x, t⟩ ↦ |Gx, s, t⟩`. -/
theorem stage4_denote :
    (stage4.denote : Mat K [2, 2, 2] [2, 2, 2]) =
      (Gate.t.mat ⊗ₖ Mat.id [2, 2] : Mat K [2, 2, 2] [2, 2, 2]) ⬝
        (Mat.bswapMat [2] [2] ⊗ₖ Mat.id [2] : Mat K [2, 2, 2] [2, 2, 2]) :=
  denote_eq_of_sameLowering
    (c₂ := (Circuit.par (Circuit.bswap [2] [2]) (Circuit.id [2]) : Circuit [2, 2, 2] [2, 2, 2]) ⨾
      (Circuit.par (Circuit.gate .t) (Circuit.id [2, 2]) : Circuit [2, 2, 2] [2, 2, 2]))
    (by decide +kernel)

/-- Composing the four stages gives `G ⊗ I_s ⊗ I_t` (Lemma 1, `Circuit.closeFirst_swapThen`). -/
theorem stages_total :
    (stage4.denote ⬝ stage3.denote ⬝ stage2.denote ⬝ stage1.denote : Mat K [2, 2, 2] [2, 2, 2]) =
      Gate.t.mat ⊗ₖ Mat.id [2, 2] := by
  rw [← closeFirst_stages]
  exact Circuit.closeFirst_swapThen _

end Generic

end Qif.Examples.MachineExample
