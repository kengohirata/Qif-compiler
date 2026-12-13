import Qif.Examples.Switch

/-!
# Kernel-checked SWITCH (QC-QC / LICS)

The C-mode SWITCH program `Qif.Examples.switchC` (globals `Dz`, `Dx` with `meas`/`cif`, bound
once outside `qif` and used in opposite orders in the two arms) is pushed through both pipelines,

* `dilate → compile`            (`switchRaw`: higher-order cuts with negative ports, resolved by
  the machine),
* `dilate → simplify → compile` (`switchSimp`: no higher-order cut left),

and its Stinespring isometry is extracted exactly over `ℚ(ζ₈)` with the sparse simulator
(`Qif.Sim`, proved equal to `Circuit.denote` in `QifProof.Sim`).  Every fact below is checked by
`decide +kernel`; no compiled evaluation is trusted.  The pipelines return `Except`; the statements
are about `Except.toOption`, so each one also certifies that compilation succeeded.

The unsimplified isometry is checked to be **equal** (column by column, canonical order) to the
simplified one, so all channel-level facts transfer to `switchRaw` by rewriting.
-/

namespace Qif.Examples.SwitchTest

set_option maxRecDepth 100000

/-- Transfer along an equality of images. -/
theorem map_transfer {α β γ : Type} {x y : Option α} (f : α → β) (g : β → γ) {h : α → γ}
    (hh : ∀ a, h a = g (f a)) (e : x.map f = y.map f) : x.map h = y.map h := by
  rw [show h = g ∘ f from funext hh, ← Option.map_map, ← Option.map_map, e]

/-! ## Shape of the two pipelines -/

/-- The global `Dx` is a fresh instantiation that itself calls the global `Dz`. -/
theorem globals_Dx : globals.inst? "Dx" END = some (.glob "Dx" dx) := globals_dx

/-- Without simplification the dilated body has three negative ports flowing through cuts. -/
theorem raw_negCuts : switchRaw.toOption.map (·.body.negCuts) = some 3 := by decide +kernel

/-- After `simplify` there are none. -/
theorem simp_negCuts : switchSimp.toOption.map (·.body.negCuts) = some 0 := by decide +kernel

/-- Both pipelines create six environment inputs `α` and six environment sinks `ζ`
(three per dephaser: `Dz` once, `Dx` = `H ∘ Dz ∘ H` once, each `meas` with its record), and
need no preparation qubit. -/
theorem env_shape :
    switchRaw.toOption.map (fun a => (a.nIn, a.nOut, a.compiled.z)) = some (6, 6, 0) ∧
    switchSimp.toOption.map (fun a => (a.nIn, a.nOut, a.compiled.z)) = some (6, 6, 0) := by
  decide +kernel

/-! ## `dilate → simplify → compile` -/

/-- The extracted Choi matrix is exactly the SWITCH Choi matrix,
`K_ij = |0⟩⟨0| ⊗ F_i G_j + |1⟩⟨1| ⊗ G_j F_i`. -/
theorem simp_choi : switchSimp.toOption.map (·.choi (K := QOmega)) = some switchChoi := by
  decide +kernel

/-- Trace preservation on the basis: `Σ_i Tr Φ(|i⟩⟨i|) = 4`. -/
theorem simp_traceSum :
    switchSimp.toOption.map (fun a => Channel.traceSum (a.isometry (K := QOmega))) = some 4 := by
  decide +kernel

/-- On `|+⟩ ⊗ |0⟩`, measuring the control in the `X` basis gives `+` with probability `3/4`. -/
theorem simp_plus :
    switchSimp.toOption.map (fun a => plusProb a.isometry) = some (ofRat (3 / 4)) := by
  decide +kernel

/-- Swapping the two dephasers' environment sinks in one branch destroys the interference:
`P(+) = 1/2`. -/
theorem simp_swapped :
    switchSimp.toOption.map (fun a => plusProb (swapSinks a.isometry)) = some (ofRat (1 / 2)) := by
  decide +kernel

/-! ## `dilate → compile` (unsimplified) -/

set_option maxHeartbeats 0 in
/-- The unsimplified pipeline produces **the same** isometry (canonical column order, including
environment indices) and output dimension as the simplified one. -/
theorem raw_eq_simp :
    switchRaw.toOption.map (fun a => (a.isometry (K := QOmega), a.layout.dOut)) =
      switchSimp.toOption.map (fun a => (a.isometry, a.layout.dOut)) := by
  decide +kernel

theorem raw_choi : switchRaw.toOption.map (·.choi (K := QOmega)) = some switchChoi := by
  rw [map_transfer (h := (·.choi (K := QOmega))) _ (fun p => Channel.choi p.2 p.1) (fun _ => rfl)
    raw_eq_simp]
  exact simp_choi

theorem raw_traceSum :
    switchRaw.toOption.map (fun a => Channel.traceSum (a.isometry (K := QOmega))) = some 4 := by
  rw [map_transfer (h := fun a => Channel.traceSum (a.isometry (K := QOmega))) _
    (fun p => Channel.traceSum p.1) (fun _ => rfl) raw_eq_simp]
  exact simp_traceSum

theorem raw_plus :
    switchRaw.toOption.map (fun a => plusProb a.isometry) = some (ofRat (3 / 4)) := by
  rw [map_transfer (h := fun a => plusProb a.isometry) _ (fun p => plusProb p.1) (fun _ => rfl)
    raw_eq_simp]
  exact simp_plus

theorem raw_swapped :
    switchRaw.toOption.map (fun a => plusProb (swapSinks a.isometry)) = some (ofRat (1 / 2)) := by
  rw [map_transfer (h := fun a => plusProb (swapSinks a.isometry)) _
    (fun p => plusProb (swapSinks p.1)) (fun _ => rfl) raw_eq_simp]
  exact simp_swapped

end Qif.Examples.SwitchTest
