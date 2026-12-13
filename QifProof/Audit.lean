import QifProof.Linear.DSum
import QifProof.Circuit.Mux
import QifProof.Sim
import QifProof.Dilate
import QifProof.Semantics.Simplify
import QifProof.Semantics.Adequacy
import QifProof.Circuit.Lower
import QifProof.Machine.Root
import QifProof.Machine.DaggerFree
import QifProof.Test.Regression
import QifProof.Test.Switch
import QifProof.Test.SwitchAdequacy
import QifProof.Test.Lower
import QifProof.Test.SeqProgress
import QifProof.Test.Frontend

/-!
# Axiom audit

Every headline theorem and every kernel-checked test depends only on the three standard axioms
of Lean (`propext`, `Classical.choice`, `Quot.sound`) or a subset of them: no `sorryAx`, no
custom axiom and no `Lean.ofReduceBool` (i.e. no `native_decide`).  `#guard_msgs` makes
`lake build` fail if this ever changes.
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

/-! ## Dagger laws and unitarity (used only by the specification side) -/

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

/-! ## Circuit semantics -/

/-- info: 'Qif.Circuit.denote_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Circuit.denote_unitary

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

/-- info: 'Qif.Examples.SwitchTest.env_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.env_shape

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

/-- info: 'Qif.Examples.SwitchTest.raw_negCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.raw_negCuts

/-- info: 'Qif.Examples.SwitchTest.simp_negCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchTest.simp_negCuts

/-- info: 'Qif.Examples.SwitchAdequacy.switchSimp_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchAdequacy.switchSimp_adequacy

/-- info: 'Qif.Examples.SwitchAdequacy.switchRaw_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.SwitchAdequacy.switchRaw_adequacy

/-- info: 'Qif.Examples.LowerTest.switchSimp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.LowerTest.switchSimp_lower

/-- info: 'Qif.Examples.LowerTest.switchRaw_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.LowerTest.switchRaw_lower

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

/-- info: 'Qif.Examples.Regression.nestedArrow_negCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.nestedArrow_negCuts

/-- info: 'Qif.Examples.Regression.await_function_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Examples.Regression.await_function_rejected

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

/-! ## CPM semantics: dilation is correct -/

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

/-! ## Flat qubit lowering -/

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

/-- info: 'Qif.Examples.LowerTest.switchSimp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.LowerTest.switchSimp_lower

/-- info: 'Qif.Examples.LowerTest.switchRaw_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Examples.LowerTest.switchRaw_lower

/-! ## Surface language: parsed SWITCH and rejected programs -/

/-- info: 'Qif.Frontend.Test.switch_type' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_type

/-- info: 'Qif.Frontend.Test.switch_simp_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_simp_choi

/-- info: 'Qif.Frontend.Test.switch_simp_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_simp_plus

/-- info: 'Qif.Frontend.Test.switch_raw_eq_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_raw_eq_simp

/-- info: 'Qif.Frontend.Test.switch_raw_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_raw_choi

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

/-- info: 'Qif.Frontend.Test.switch_negCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Frontend.Test.switch_negCuts

/-! ## Machine: witness tensors (seq-progress pp. 13–14) -/

/-- info: 'Qif.Val.W_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Val.W_quote

/-- info: 'Qif.Env.W_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Env.W_quote

/-- info: 'Qif.seqIntro_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.seqIntro_W

/-- info: 'Qif.Env.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Env.split_spec

/-- info: 'Qif.Env.exch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Env.exch_spec

/-! ## Machine: every rule meets its specification -/

/-- info: 'Qif.Runs.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Runs.sound

/-- info: 'Qif.evalRule_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.evalRule_wp

/-- info: 'Qif.apRule_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.apRule_wp

/-- info: 'Qif.bindRule_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.bindRule_wp

/-- info: 'Qif.invokeRule_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.invokeRule_wp

/-- info: 'Qif.splitRule_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.splitRule_wp

/-- info: 'Qif.readRule_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.readRule_wp

/-- info: 'Qif.Cmd.rule_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Cmd.rule_wp

/-- info: 'Qif.Cmd.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Cmd.sound

/-! ## Machine: logical relation and termination (seq-progress pp. 10–11) -/

/-- info: 'Qif.bind_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.bind_good

/-- info: 'Qif.split_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.split_good

/-- info: 'Qif.quote_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.quote_good

/-- info: 'Qif.fundamental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.fundamental

/-- info: 'Qif.normalize_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.normalize_runs

/-! ## Machine: small steps, determinism, progress (seq-progress p. 12) -/

/-- info: 'Qif.State.step_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.State.step_deterministic

/-- info: 'Qif.State.step_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.State.step_eq_none_iff

/-- info: 'Qif.exec_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.exec_of_runs

/-- info: 'Qif.exec_eq_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.exec_eq_of_runs

/-- info: 'Qif.Runs.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Runs.unique

/-! ## Preparation, boundary and lowering bridges -/

/-- info: 'Qif.sem_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.sem_prep

/-- info: 'Qif.arrange_amp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.arrange_amp

/-- info: 'Qif.Compiled.circ_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Compiled.circ_denote

/-- info: 'Qif.Compiled.lower_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Compiled.lower_ok

/-! ## Headline theorems: semantics preservation and CPM adequacy (unconditional) -/

/-- info: 'Qif.normalize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.normalize_sound

/-- info: 'Qif.normalize_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.normalize_correct

/-- info: 'Qif.compileQ_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compileQ_total

/-- info: 'Qif.compileQ_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compileQ_unique

/-- info: 'Qif.compileQ_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compileQ_sem

/-- info: 'Qif.compileQ_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compileQ_denote

/-- info: 'Qif.pipelineQ_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.pipelineQ_sem

/-- info: 'Qif.pipeline_adequate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.pipeline_adequate

/-- info: 'Qif.compileQ_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compileQ_lower

/-- info: 'Qif.pipeline_lower_adequate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.pipeline_lower_adequate

/-! ## Headline theorems: dagger-freeness (gate provenance) -/

/-- info: 'Qif.Runs.sound_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Runs.sound_gen

/-- info: 'Qif.Cmd.rule_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Cmd.rule_gates

/-- info: 'Qif.DaggerFree.gates_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.DaggerFree.gates_prep

/-- info: 'Qif.normalize_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.normalize_gates

/-- info: 'Qif.compileQ_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.compileQ_gates

/-- info: 'Qif.pipeline_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.pipeline_gates

/-! ## Worked examples of seq-progress pp. 15–17, kernel-checked -/

/-- info: 'Qif.Test.SeqProgress.traceI_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Test.SeqProgress.traceI_compiles

/-- info: 'Qif.Test.SeqProgress.traceI_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Test.SeqProgress.traceI_sem

/-- info: 'Qif.Test.SeqProgress.traceII_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Test.SeqProgress.traceII_compiles

/-- info: 'Qif.Test.SeqProgress.traceII_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Test.SeqProgress.traceII_sem

/-- info: 'Qif.Test.SeqProgress.traceIIInst_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Test.SeqProgress.traceIIInst_compiles

/-- info: 'Qif.Test.SeqProgress.traceIIInst_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Test.SeqProgress.traceIIInst_sem

/-- info: 'Qif.Test.SeqProgress.traceIII_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Test.SeqProgress.traceIII_compiles

/-- info: 'Qif.Test.SeqProgress.traceIII_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Test.SeqProgress.traceIII_sem

/-- info: 'Qif.Test.SeqProgress.injEx_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.Test.SeqProgress.injEx_zero
