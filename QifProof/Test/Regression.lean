import Qif.Examples.Regression

/-!
# Kernel-checked compiler regressions

Each port of a Python regression (`Qif.Examples.Regression`) is compiled both directly and after
`simplify`; the exact simulation (proved equal to `Circuit.denote` in `QifProof.Sim`) is compared
entrywise with the expected matrix over `ℚ(ζ₈)` by `decide +kernel`.  The closure counts (before /
after `simplify`) are checked as well.
-/

namespace Qif.Examples.Regression

set_option maxRecDepth 100000

/-- higher-order beta: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem higherBeta_check : higherBeta.check false = true ∧ higherBeta.check true = true := by decide +kernel

theorem higherBeta_closures : higherBeta.closures = (1, 0) := by decide +kernel

/-- injection 2 to 3: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem injection_check : injection.check false = true ∧ injection.check true = true := by decide +kernel

theorem injection_closures : injection.closures = (0, 0) := by decide +kernel

/-- cast and unit: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem castUnit_check : castUnit.check false = true ∧ castUnit.check true = true := by decide +kernel

theorem castUnit_closures : castUnit.closures = (0, 0) := by decide +kernel

/-- cast below arrow: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem castArrow_check : castArrow.check false = true ∧ castArrow.check true = true := by decide +kernel

theorem castArrow_closures : castArrow.closures = (0, 0) := by decide +kernel

/-- function-valued SWITCH: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem fnSwitch_check : fnSwitch.check false = true ∧ fnSwitch.check true = true := by decide +kernel

theorem fnSwitch_closures : fnSwitch.closures = (1, 0) := by decide +kernel

/-- open SWITCH / 16 inputs: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem openSwitch_check : openSwitch.check false = true ∧ openSwitch.check true = true := by decide +kernel

theorem openSwitch_closures : openSwitch.closures = (0, 0) := by decide +kernel

set_option maxHeartbeats 0 in
/-- SWITCH / two pending ports: `compile` and `compile ∘ simplify` both give the target exactly.
The heaviest regression (≈ 30 s): a 1037-record circuit, all 64 columns `|i, w⟩` of
`target ⊗ I₁₆`. -/
theorem twoPending_check : twoPending.check false = true ∧ twoPending.check true = true := by
  decide +kernel

theorem twoPending_closures : twoPending.closures = (2, 0) := by decide +kernel

/-- relative phase: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem relPhase_check : relPhase.check false = true ∧ relPhase.check true = true := by decide +kernel

theorem relPhase_closures : relPhase.closures = (0, 0) := by decide +kernel

/-- unequal branch work: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem unequalWork_check : unequalWork.check false = true ∧ unequalWork.check true = true := by decide +kernel

theorem unequalWork_closures : unequalWork.closures = (0, 0) := by decide +kernel

/-- higher-order padded arms: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem paddedArms_check : paddedArms.check false = true ∧ paddedArms.check true = true := by decide +kernel

theorem paddedArms_closures : paddedArms.closures = (1, 0) := by decide +kernel

/-- expose with memory: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem exposeMemory_check : exposeMemory.check false = true ∧ exposeMemory.check true = true := by decide +kernel

theorem exposeMemory_closures : exposeMemory.closures = (1, 1) := by decide +kernel

/-- assoc / await: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem assocAwait_check : assocAwait.check false = true ∧ assocAwait.check true = true := by decide +kernel

theorem assocAwait_closures : assocAwait.closures = (0, 0) := by decide +kernel

/-- interchange: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem interchange_check : interchange.check false = true ∧ interchange.check true = true := by decide +kernel

theorem interchange_closures : interchange.closures = (0, 0) := by decide +kernel

/-- nested arrow: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem nestedArrow_check : nestedArrow.check false = true ∧ nestedArrow.check true = true := by decide +kernel

theorem nestedArrow_closures : nestedArrow.closures = (2, 0) := by decide +kernel

/-- rectangular function cut: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem rectCut_check : rectCut.check false = true ∧ rectCut.check true = true := by decide +kernel

theorem rectCut_closures : rectCut.closures = (1, 0) := by decide +kernel

/-- mux + apply: `compile` and `compile ∘ simplify` both give the target exactly. -/
theorem muxApply_check : muxApply.check false = true ∧ muxApply.check true = true := by decide +kernel

theorem muxApply_closures : muxApply.closures = (1, 0) := by decide +kernel

/-- Negative control: the exact check rejects the SWITCH with the two orders exchanged. -/
theorem fnSwitchWrong_rejected : fnSwitchWrong.check false = false ∧ fnSwitchWrong.check true = false := by
  decide +kernel

end Qif.Examples.Regression
