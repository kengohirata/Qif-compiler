import Qif.Examples.Switch

/-!
# Kernel-checked SWITCH (QC-QC / LICS)

The C-mode SWITCH program `Qif.Examples.switchC` (globals `Dz`, `Dx` with `meas`/`cif`, bound
once outside `qif` and used in opposite orders in the two arms) is pushed through both pipelines,

* `dilate → compile`            (`switchRaw`, three higher-order closures),
* `dilate → simplify → compile` (`switchSimp`, no closures),

and its Stinespring isometry is extracted exactly over `ℚ(ζ₈)` with the sparse simulator
(`Qif.Sim`, proved equal to `Circuit.denote` in `QifProof.Sim`).  Every fact below is checked by
`decide +kernel`; nothing uses `native_decide`.

The unsimplified isometry is checked to be **equal** (column by column, canonical order) to the
simplified one, so all channel-level facts transfer to `switchRaw` by rewriting.

Measured kernel times (Apple silicon, theorem by theorem): `raw_eq_simp` ≈ 20 s, `simp_choi`
≈ 6 s, every other check ≤ 2.5 s; the whole file ≈ 35 s.
-/

namespace Qif.Examples.SwitchTest

set_option maxRecDepth 100000

/-! ## Shape of the two pipelines -/

/-- The global `Dx` is a fresh instantiation that itself calls the global `Dz`. -/
theorem globals_Dx : globals.inst? "Dx" END = some (.glob "Dx" dx) := globals_dx

/-- Without simplification the dilated body has three higher-order closures. -/
theorem raw_closures : switchRaw.body.closures = 3 := by decide +kernel

/-- After `simplify` there are none. -/
theorem simp_closures : switchSimp.body.closures = 0 := by decide +kernel

/-- Both pipelines create six environment inputs `α` and six environment sinks `ζ`
(three per dephaser: `Dz` once, `Dx` = `H ∘ Dz ∘ H` once, each `meas` with its record). -/
theorem env_shape :
    switchRaw.nIn = 6 ∧ switchRaw.nOut = 6 ∧ switchSimp.nIn = 6 ∧ switchSimp.nOut = 6 := by
  decide +kernel

/-- The simplified circuit needs no work register at all. -/
theorem simp_work : switchSimp.compiled.r = 1 ∧ switchSimp.compiled.s = 1 := by decide +kernel

/-! ## `dilate → simplify → compile` -/

/-- Every ancilla is returned clean. -/
theorem simp_clean : switchSimp.clean (K := QOmega) = true := by decide +kernel

/-- The extracted Choi matrix is exactly the SWITCH Choi matrix,
`K_ij = |0⟩⟨0| ⊗ F_i G_j + |1⟩⟨1| ⊗ G_j F_i`. -/
theorem simp_choi : switchSimp.choi (K := QOmega) = switchChoi := by decide +kernel

/-- Trace preservation on the basis: `Σ_i Tr Φ(|i⟩⟨i|) = 4`. -/
theorem simp_traceSum : Channel.traceSum (switchSimp.isometry (K := QOmega)) = 4 := by
  decide +kernel

/-- On `|+⟩ ⊗ |0⟩`, measuring the control in the `X` basis gives `+` with probability `3/4`. -/
theorem simp_plus : plusProb switchSimp.isometry = ofRat (3 / 4) := by decide +kernel

/-- Swapping the two dephasers' environment sinks in one branch destroys the interference:
`P(+) = 1/2`. -/
theorem simp_swapped : plusProb (swapSinks switchSimp.isometry) = ofRat (1 / 2) := by
  decide +kernel

/-! ## `dilate → compile` (unsimplified, with closures) -/

set_option maxHeartbeats 0 in
/-- The unsimplified pipeline produces **the same** isometry (canonical column order, including
environment and work indices) as the simplified one. -/
theorem raw_eq_simp : switchRaw.isometry (K := QOmega) = switchSimp.isometry := by
  decide +kernel

theorem raw_clean : switchRaw.clean (K := QOmega) = true := by
  unfold Artifact.clean
  rw [raw_eq_simp]
  exact simp_clean

theorem raw_choi : switchRaw.choi (K := QOmega) = switchChoi := by
  have hd : switchRaw.layout.dOut = switchSimp.layout.dOut := rfl
  unfold Artifact.choi
  rw [raw_eq_simp, hd]
  exact simp_choi

theorem raw_traceSum : Channel.traceSum (switchRaw.isometry (K := QOmega)) = 4 := by
  rw [raw_eq_simp]
  exact simp_traceSum

theorem raw_plus : plusProb switchRaw.isometry = ofRat (3 / 4) := by
  rw [raw_eq_simp]
  exact simp_plus

theorem raw_swapped : plusProb (swapSinks switchRaw.isometry) = ofRat (1 / 2) := by
  rw [raw_eq_simp]
  exact simp_swapped

end Qif.Examples.SwitchTest
