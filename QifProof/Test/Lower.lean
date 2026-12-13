import Qif.Examples.Switch
import QifProof.Circuit.Lower

/-!
# The flat lowering on the quantum switch (kernel checks)

`lower` succeeds on both compiled switch circuits, with the gate and qubit counts below, checked
by `decide +kernel` (kernel evaluation only).  Combined with `Qif.lower_denote_eq`, the flat circuits
denote the compiled matrices up to the qubit relabelling, over every scalar type.

| artifact | qubits | gates | SWAPs | max controls |
|---|---|---|---|---|
| `switchSimp` | 8 | 18 | 6 | 2 |
| `switchRaw` | 14 | 108 | 66 | 1 |
-/

namespace Qif.Examples.LowerTest

open Mat

/-- Executable statistics check of a lowering. -/
def lowersWith {xs ys : Ports} (c : Circuit xs ys) (n g sw m : Nat) : Bool :=
  match lower c with
  | .ok f => f.nQubits == n && f.gateCount == g && f.swapCount == sw && f.maxCtrls == m
  | .error _ => false

theorem exists_of_lowersWith {xs ys : Ports} {c : Circuit xs ys} {n g sw m : Nat}
    (h : lowersWith c n g sw m = true) :
    ∃ f, lower c = .ok f ∧ f.nQubits = n ∧ f.gateCount = g ∧ f.swapCount = sw ∧
      f.maxCtrls = m := by
  unfold lowersWith at h
  split at h
  · rename_i f hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨f, hf, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

theorem switchSimp_lowersWith : lowersWith switchSimp.compiled.circ 8 18 6 2 = true := by
  decide +kernel

theorem switchRaw_lowersWith : lowersWith switchRaw.compiled.circ 14 108 66 1 = true := by
  decide +kernel

/-- **The simplified switch lowers** to 18 gates on 8 qubits (6 controlled SWAPs from the
layout fix-up, at most 2 controls), and the flat circuit denotes the compiled matrix up to the
qubit relabelling, over every scalar type. -/
theorem switchSimp_lower :
    ∃ f, lower switchSimp.compiled.circ = .ok f ∧ f.nQubits = 8 ∧ f.gateCount = 18 ∧
      f.swapCount = 6 ∧ f.maxCtrls = 2 ∧
      ∀ (K : Type) [Scalar K] [CliffordT K],
        (f.denote : Mat K _ _) = Mat.ofFun (FlatCircuit.place f.nQubits f.outputs) ⬝
          (switchSimp.compiled.circ.denote ⬝
            (Mat.ofFun (FlatCircuit.place f.nQubits f.inputs))†) := by
  obtain ⟨f, hf, h1, h2, h3, h4⟩ := exists_of_lowersWith switchSimp_lowersWith
  exact ⟨f, hf, h1, h2, h3, h4, fun _ _ _ => lower_denote_eq hf⟩

/-- **The unsimplified switch lowers** to 108 gates on 14 qubits (66 SWAPs, at most 1
control), with the same correctness statement. -/
theorem switchRaw_lower :
    ∃ f, lower switchRaw.compiled.circ = .ok f ∧ f.nQubits = 14 ∧ f.gateCount = 108 ∧
      f.swapCount = 66 ∧ f.maxCtrls = 1 ∧
      ∀ (K : Type) [Scalar K] [CliffordT K],
        (f.denote : Mat K _ _) = Mat.ofFun (FlatCircuit.place f.nQubits f.outputs) ⬝
          (switchRaw.compiled.circ.denote ⬝
            (Mat.ofFun (FlatCircuit.place f.nQubits f.inputs))†) := by
  obtain ⟨f, hf, h1, h2, h3, h4⟩ := exists_of_lowersWith switchRaw_lowersWith
  exact ⟨f, hf, h1, h2, h3, h4, fun _ _ _ => lower_denote_eq hf⟩

end Qif.Examples.LowerTest
