import Qif.Examples.Switch
import QifProof.Circuit.Lower

/-!
# The flat lowering on the quantum switch (kernel checks)

Both pipelines succeed on SWITCH and `lower` succeeds on both compiled circuits, with the gate and
qubit counts below, checked by `decide +kernel` (kernel evaluation only).  Combined with
`Qif.lower_denote_eq`, the flat circuits denote the compiled matrices up to the qubit
relabelling, over every scalar type.  Without closure ancillas, the unsimplified pipeline needs
no more qubits than the simplified one.

| program | qubits | gates | SWAPs | max controls |
|---|---|---|---|---|
| `switchSimp` | 8 | 18 | 6 | 2 |
| `switchRaw` | 8 | 18 | 6 | 2 |

The SWAPs are the controlled layout fix-ups of the coherent choice (one per wire whose position
differs between the two arms).
-/

namespace Qif.Examples.LowerTest

open Mat

/-- Executable statistics check of the lowering of a successful pipeline. -/
def lowersWith {Γ : Ctx} {a : Ty} (e : Except String (CompiledProgram Γ a)) (n g sw m : Nat) : Bool :=
  match e with
  | .error _ => false
  | .ok art =>
    match lower art.compiled.circ with
    | .ok f => f.nQubits == n && f.gateCount == g && f.swapCount == sw && f.maxCtrls == m
    | .error _ => false

theorem exists_of_lowersWith {Γ : Ctx} {a : Ty} {e : Except String (CompiledProgram Γ a)}
    {n g sw m : Nat} (h : lowersWith e n g sw m = true) :
    ∃ art, e = .ok art ∧ ∃ f, lower art.compiled.circ = .ok f ∧ f.nQubits = n ∧
      f.gateCount = g ∧ f.swapCount = sw ∧ f.maxCtrls = m := by
  unfold lowersWith at h
  split at h
  · cases h
  · rename_i art
    split at h
    · rename_i f hf
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨art, rfl, f, hf, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    · cases h

theorem switchSimp_lowersWith : lowersWith switchSimp 8 18 6 2 = true := by decide +kernel

theorem switchRaw_lowersWith : lowersWith switchRaw 8 18 6 2 = true := by decide +kernel

/-- **The simplified switch lowers** to 18 gates on 8 qubits (6 controlled SWAPs from the layout
fix-up, at most 2 controls), and the flat circuit denotes the compiled matrix up to the qubit
relabelling, over every scalar type. -/
theorem switchSimp_lower :
    ∃ art, switchSimp = .ok art ∧ ∃ f, lower art.compiled.circ = .ok f ∧ f.nQubits = 8 ∧
      f.gateCount = 18 ∧ f.swapCount = 6 ∧ f.maxCtrls = 2 ∧
      ∀ (K : Type) [Scalar K] [CliffordT K],
        (f.denote : Mat K _ _) = Mat.ofFun (FlatCircuit.place f.nQubits f.outputs) ⬝
          (art.compiled.circ.denote ⬝ (Mat.ofFun (FlatCircuit.place f.nQubits f.inputs))†) := by
  obtain ⟨art, he, f, hf, h1, h2, h3, h4⟩ := exists_of_lowersWith switchSimp_lowersWith
  exact ⟨art, he, f, hf, h1, h2, h3, h4, fun _ _ _ => lower_denote_eq hf⟩

/-- **The unsimplified switch lowers** to the same sizes, with the same correctness statement. -/
theorem switchRaw_lower :
    ∃ art, switchRaw = .ok art ∧ ∃ f, lower art.compiled.circ = .ok f ∧ f.nQubits = 8 ∧
      f.gateCount = 18 ∧ f.swapCount = 6 ∧ f.maxCtrls = 2 ∧
      ∀ (K : Type) [Scalar K] [CliffordT K],
        (f.denote : Mat K _ _) = Mat.ofFun (FlatCircuit.place f.nQubits f.outputs) ⬝
          (art.compiled.circ.denote ⬝ (Mat.ofFun (FlatCircuit.place f.nQubits f.inputs))†) := by
  obtain ⟨art, he, f, hf, h1, h2, h3, h4⟩ := exists_of_lowersWith switchRaw_lowersWith
  exact ⟨art, he, f, hf, h1, h2, h3, h4, fun _ _ _ => lower_denote_eq hf⟩

end Qif.Examples.LowerTest
