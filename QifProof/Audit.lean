import QifProof.Circuit.Mux
import QifProof.Circuit.Close
import QifProof.Linear.DSum
import QifProof.Sim
import QifProof.Test.Switch
import QifProof.Test.Regression
import QifProof.Machine
import QifProof.Dilate
import QifProof.Semantics.Simplify
import QifProof.Compile.Sound
import QifProof.Compile.Adequacy
import QifProof.Test.SwitchAdequacy
import QifProof.Circuit.Lower
import QifProof.Test.Lower
import QifProof.Test.MachineExample
import QifProof.Test.Frontend
import QifProof.Causal.Headline

/-!
# Axiom audit

Every headline theorem depends only on the three standard axioms of Lean
(`propext`, `Classical.choice`, `Quot.sound`): no `sorryAx`, no custom axiom and no
`Lean.ofReduceBool` (i.e. no `native_decide`).  `#guard_msgs` makes `lake build` fail if this
ever changes.
-/

/-! ## Exact scalars ℚ(ζ₈) -/

/-- info: 'Qif.QOmega.instCommRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.QOmega.instCommRing

/-- info: 'Qif.QOmega.normSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.QOmega.normSq_nonneg

/-- info: 'Qif.QOmega.normSq_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.QOmega.normSq_eq_zero_iff

/-! ## Dagger laws and unitarity preservation -/

/-- info: 'Qif.Mat.adj_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Mat.adj_mul

/-- info: 'Qif.Mat.adj_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Mat.adj_id

/-- info: 'Qif.Mat.adj_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Mat.adj_adj

/-- info: 'Qif.Mat.Unitary.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Mat.Unitary.mul

/-- info: 'Qif.Mat.Unitary.kron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Mat.Unitary.kron

/-- info: 'Qif.Mat.Unitary.mux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Mat.Unitary.mux

/-- info: 'Qif.Mat.Unitary.adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Mat.Unitary.adj

/-- info: 'Qif.Mat.Unitary.dsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Mat.Unitary.dsum

/-- info: 'Qif.Gate.unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Gate.unitary

/-- info: 'Qif.Gate.mat_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Gate.mat_adj

/-! ## Circuit semantics -/

/-- info: 'Qif.Circuit.denote_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.denote_unitary

/-- info: 'Qif.Circuit.denote_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.denote_adjoint

/-- info: 'Qif.Circuit.denote_ctrl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.denote_ctrl

/-! ## muxGate phase-exact correctness -/

/-- info: 'Qif.Circuit.muxGate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.muxGate_apply

/-- info: 'Qif.Circuit.muxGate_ket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.muxGate_ket

/-- info: 'Qif.Circuit.muxGate_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.muxGate_plus

/-- info: 'Qif.Circuit.muxGate_denote_qubit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.muxGate_denote_qubit

/-! ## Lemma 1 (closure macro) -/

/-- info: 'Qif.Circuit.closeFirst_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.closeFirst_denote

/-- info: 'Qif.Circuit.closeFirst_ptrace1_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.closeFirst_ptrace1_unitary

/-- info: 'Qif.Circuit.closeFirst_swapThen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.closeFirst_swapThen

/-! ## Exact simulator = matrix semantics (step-action equivalence) -/

/-- info: 'Qif.Sim.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Sim.run_spec

/-- info: 'Qif.Sim.apply_eq_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Sim.apply_eq_denote

/-- info: 'Qif.Sim.apply_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Sim.apply_get

/-- info: 'Qif.Sim.apply_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Sim.apply_basis

/-- info: 'Qif.Sim.apply_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Sim.apply_batch


/-! ## SWITCH (QC-QC / LICS), kernel-checked -/

/-- info: 'Qif.Examples.SwitchTest.globals_Dx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.globals_Dx

/-- info: 'Qif.Examples.SwitchTest.raw_closures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.raw_closures

/-- info: 'Qif.Examples.SwitchTest.simp_closures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.simp_closures

/-- info: 'Qif.Examples.SwitchTest.env_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.env_shape

/-- info: 'Qif.Examples.SwitchTest.simp_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.simp_work

/-- info: 'Qif.Examples.SwitchTest.simp_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.simp_clean

/-- info: 'Qif.Examples.SwitchTest.simp_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.simp_choi

/-- info: 'Qif.Examples.SwitchTest.simp_traceSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.simp_traceSum

/-- info: 'Qif.Examples.SwitchTest.simp_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.simp_plus

/-- info: 'Qif.Examples.SwitchTest.simp_swapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.simp_swapped

/-- info: 'Qif.Examples.SwitchTest.raw_eq_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.raw_eq_simp

/-- info: 'Qif.Examples.SwitchTest.raw_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.raw_clean

/-- info: 'Qif.Examples.SwitchTest.raw_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.raw_choi

/-- info: 'Qif.Examples.SwitchTest.raw_traceSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.raw_traceSum

/-- info: 'Qif.Examples.SwitchTest.raw_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.raw_plus

/-- info: 'Qif.Examples.SwitchTest.raw_swapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.raw_swapped


/-! ## Compiler regressions (ports of the Python suite), kernel-checked -/

/-- info: 'Qif.Examples.Regression.higherBeta_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.higherBeta_check

/-- info: 'Qif.Examples.Regression.injection_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.injection_check

/-- info: 'Qif.Examples.Regression.castUnit_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.castUnit_check

/-- info: 'Qif.Examples.Regression.castArrow_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.castArrow_check

/-- info: 'Qif.Examples.Regression.fnSwitch_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.fnSwitch_check

/-- info: 'Qif.Examples.Regression.openSwitch_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.openSwitch_check

/-- info: 'Qif.Examples.Regression.twoPending_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.twoPending_check

/-- info: 'Qif.Examples.Regression.relPhase_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.relPhase_check

/-- info: 'Qif.Examples.Regression.unequalWork_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.unequalWork_check

/-- info: 'Qif.Examples.Regression.paddedArms_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.paddedArms_check

/-- info: 'Qif.Examples.Regression.exposeMemory_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.exposeMemory_check

/-- info: 'Qif.Examples.Regression.assocAwait_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.assocAwait_check

/-- info: 'Qif.Examples.Regression.interchange_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.interchange_check

/-- info: 'Qif.Examples.Regression.nestedArrow_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.nestedArrow_check

/-- info: 'Qif.Examples.Regression.rectCut_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.rectCut_check

/-- info: 'Qif.Examples.Regression.muxApply_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.muxApply_check

/-- info: 'Qif.Examples.Regression.fnSwitchWrong_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.fnSwitchWrong_rejected

/-- info: 'Qif.Examples.Regression.nestedArrow_closures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.nestedArrow_closures

/-- info: 'Qif.Examples.Regression.await_function_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.await_function_rejected

/-! ## Abstract machine: progress, determinism, termination, agreement with `compile` -/

/-- info: 'Qif.Machine.progress' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Machine.progress

/-- info: 'Qif.Machine.step_deterministic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Machine.step_deterministic

/-- info: 'Qif.Machine.steps_link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Machine.steps_link

/-- info: 'Qif.Machine.steps_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Machine.steps_eval

/-- info: 'Qif.Machine.run_eq_compile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Machine.run_eq_compile

/-- info: 'Qif.Machine.run_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Machine.run_init

/-- info: 'Qif.Machine.terminates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Machine.terminates

/-! ## Dilation: typing and totality -/

/-- info: 'Qif.Term.judgment_quantum' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Term.judgment_quantum

/-- info: 'Qif.Term.quantumEverywhere' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Term.quantumEverywhere

/-- info: 'Qif.dilate_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.dilate_typed

/-- info: 'Qif.dilate_quantum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.dilate_quantum

/-- info: 'Qif.Program.dilated_quantum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Program.dilated_quantum

/-- info: 'Qif.simplify_ctx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.simplify_ctx

/-! ## Pure semantics: the simplifier preserves ⟦t⟧_Q -/

/-- info: 'Qif.Term.sem_substAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Term.sem_substAt

/-- info: 'Qif.Term.sem_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Term.sem_beta

/-- info: 'Qif.Term.sem_pairBeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Term.sem_pairBeta

/-- info: 'Qif.Term.sem_pushMux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Term.sem_pushMux

/-- info: 'Qif.denoteQ_simplify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.denoteQ_simplify

/-- info: 'Qif.sem_simplify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.sem_simplify

/-! ## Compile soundness: rule lemmas, iterated Lemma 1, T6 (legal links) and T7 (first-order cuts) -/

/-- info: 'Qif.gateV_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.gateV_spec

/-- info: 'Qif.injV_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.injV_spec

/-- info: 'Qif.castV_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.castV_spec

/-- info: 'Qif.muxV_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.muxV_spec

/-- info: 'Qif.closeAll_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.closeAll_apply

/-- info: 'Qif.cutOpen_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.cutOpen_apply

/-- info: 'Qif.ofCut_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.ofCut_spec

/-- info: 'Qif.appV_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.appV_spec

/-- info: 'Qif.letPairV_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.letPairV_spec

/-- info: 'Qif.letSeqV_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.letSeqV_spec

/-- info: 'Qif.compileM_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compileM_spec

/-- info: 'Qif.compile_spec_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_spec_of_legal

/-- info: 'Qif.compile_denote_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_denote_of_legal

/-- info: 'Qif.compile_apply_ket0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_apply_ket0

/-- info: 'Qif.compile_spec_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_spec_firstOrder

/-- info: 'Qif.compile_apply_ket0_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_apply_ket0_firstOrder

/-- info: 'Qif.compile_simplify_denote_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_simplify_denote_of_legal

/-! ## CPM semantics: dilation is correct (T13) and the pipeline is adequate (T14) -/

/-- info: 'Qif.measBody_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.measBody_tensor

/-- info: 'Qif.ketBody_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.ketBody_tensor

/-- info: 'Qif.drain_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.drain_norm

/-- info: 'Qif.tensor_cif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.tensor_cif

/-- info: 'Qif.cpm_dilateM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.cpm_dilateM

/-- info: 'Qif.cpm_eq_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.cpm_eq_dilate

/-- info: 'Qif.adequacy_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.adequacy_of_legal

/-- info: 'Qif.adequacy_simplify_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.adequacy_simplify_of_legal

/-- info: 'Qif.adequacy_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.adequacy_firstOrder

/-- info: 'Qif.adequacy_simplify_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.adequacy_simplify_firstOrder

/-- info: 'Qif.firstOrderCuts_of_B' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.firstOrderCuts_of_B

/-- info: 'Qif.Examples.SwitchAdequacy.switchSimp_firstOrder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchAdequacy.switchSimp_firstOrder

/-- info: 'Qif.Examples.SwitchAdequacy.switch_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchAdequacy.switch_adequacy

/-! ## Flat qubit lowering (T5) -/

/-- info: 'Qif.lower_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.lower_run

/-- info: 'Qif.lower_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.lower_layout

/-- info: 'Qif.lower_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.lower_denote

/-- info: 'Qif.lower_denote_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.lower_denote_eq

/-- info: 'Qif.denote_eq_of_sameLowering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.denote_eq_of_sameLowering

/-- info: 'Qif.muxXHFlat_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.muxXHFlat_denote

/-- info: 'Qif.closeHFlat_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.closeHFlat_denote

/-- info: 'Qif.Examples.LowerTest.switchSimp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.LowerTest.switchSimp_lower

/-- info: 'Qif.Examples.LowerTest.switchRaw_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.LowerTest.switchRaw_lower

/-! ## The worked example of `docs/qif-machine.tex` §8 -/

/-- info: 'Qif.Examples.MachineExample.betaT_closures' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Examples.MachineExample.betaT_closures

/-- info: 'Qif.Examples.MachineExample.betaT_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.MachineExample.betaT_work

/-- info: 'Qif.Examples.MachineExample.betaT_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.MachineExample.betaT_full

/-- info: 'Qif.Examples.MachineExample.closeFirst_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.MachineExample.closeFirst_stages

/-- info: 'Qif.Examples.MachineExample.stages_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.MachineExample.stages_total

/-! ## Surface language: parsed SWITCH and rejected programs -/

/-- info: 'Qif.Frontend.Test.switch_type' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_type

/-- info: 'Qif.Frontend.Test.switch_closures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_closures

/-- info: 'Qif.Frontend.Test.switch_simp_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_simp_choi

/-- info: 'Qif.Frontend.Test.switch_simp_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_simp_clean

/-- info: 'Qif.Frontend.Test.switch_simp_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_simp_plus

/-- info: 'Qif.Frontend.Test.switch_raw_eq_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_raw_eq_simp

/-- info: 'Qif.Frontend.Test.switch_raw_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_raw_choi

/-- info: 'Qif.Frontend.Test.switch_raw_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_raw_clean

/-- info: 'Qif.Frontend.Test.switch_raw_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_raw_plus

/-- info: 'Qif.Frontend.Test.switch_elabProgram_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_elabProgram_ok

/-- info: 'Qif.Frontend.Test.dialect_lics_new_mirror' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.dialect_lics_new_mirror

/-- info: 'Qif.Frontend.Test.dialect_lics_new_differ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.dialect_lics_new_differ

/-- info: 'Qif.Frontend.Test.choose_gate_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.choose_gate_choi

/-- info: 'Qif.Frontend.Test.qcqc_choose_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.qcqc_choose_choi

/-- info: 'Qif.Frontend.Test.reject_premature_await' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_premature_await

/-- info: 'Qif.Frontend.Test.reject_premature_expose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_premature_expose

/-- info: 'Qif.Frontend.Test.reject_branch_mismatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_branch_mismatch

/-- info: 'Qif.Frontend.Test.reject_unused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_unused

/-- info: 'Qif.Frontend.Test.reject_duplicate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_duplicate

/-- info: 'Qif.Frontend.Test.reject_bool_in_embed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_bool_in_embed

/-- info: 'Qif.Frontend.Test.reject_meas_in_embed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_meas_in_embed

/-- info: 'Qif.Frontend.Test.reject_higher_order_cif' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_higher_order_cif

/-- info: 'Qif.Frontend.Test.reject_seq_binder' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_seq_binder

/-- info: 'Qif.Frontend.Test.reject_qcqc_higher_order' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_qcqc_higher_order

/-- info: 'Qif.Frontend.Test.reject_unbound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_unbound

/-- info: 'Qif.Frontend.Test.reject_type_mismatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_type_mismatch

/-- info: 'Qif.Frontend.Test.reject_parse_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.reject_parse_error

/-- info: 'Qif.Frontend.Test.elabProgram_rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.elabProgram_rejects

/-! ## Lemma 2 and the causal objects of types (T9) -/

/-- info: 'Qif.Caus.leafSt_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Caus.leafSt_st

/-- info: 'Qif.Caus.leafTe_te' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Caus.leafTe_te

/-- info: 'Qif.Caus.chanSt_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Caus.chanSt_st

/-- info: 'Qif.Caus.chanTe_te' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Caus.chanTe_te

/-! ## Causality of every rule, loops through trace-preserving kernels (T10/T11) -/

/-- info: 'Qif.Caus.loopTP_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Caus.loopTP_cut

/-- info: 'Qif.Caus.causC_ofCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Caus.causC_ofCut

/-- info: 'Qif.closesLegal_of_loopTP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.closesLegal_of_loopTP

/-- info: 'Qif.Caus.fundamental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Caus.fundamental

/-! ## Headline theorems: unconditional compile soundness and adequacy -/

/-- info: 'Qif.linksLegal_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.linksLegal_all

/-- info: 'Qif.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_spec

/-- info: 'Qif.compile_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_denote

/-- info: 'Qif.compile_apply_ket0'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_apply_ket0'

/-- info: 'Qif.compile_simplify_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compile_simplify_denote

/-- info: 'Qif.adequacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.adequacy

/-- info: 'Qif.adequacy_simplify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.adequacy_simplify
