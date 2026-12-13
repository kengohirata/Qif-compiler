import QifProof.Machine.Root
import QifProof.Test.Lower

/-!
# SWITCH: unconditional CPM adequacy

The SWITCH program is the QC-QC / LICS quantum switch of two higher-order channels
(`Qif/Examples/Switch.lean`).  The general theorem `pipeline_lower_adequate` applies to **both**
pipelines without any hypothesis on the shape of the cuts (higher-order cuts are normalised by
the machine): the kernel only checks that compilation succeeds.

`⟦switchC⟧_CPM = Σ_σ w(σ) · ⟨o|F|i, σ, 0⟩ · ⟨o'|F|i', σ, 0⟩*`, with `F` the flat circuit of
`dilate → (simplify) → compile → lower` (8 qubits, 18 gates), `σ` ranging over the environment
assignments (inputs `α` weighted by `|1⟩`, sinks `ζ` traced) and the preparation qubits at `|0⟩`.

The theorem holds over every scalar type with the standard Clifford+T interpretation.
-/

namespace Qif.Examples.SwitchAdequacy

open Qif Basis

/-- The CPM semantics of `switchC` read off a flat circuit `f` (for the compiled program `art`). -/
def flatReading {K : Type} [Scalar K] [CliffordT K] (art : CompiledProgram [Q, Q] (.tensor Q Q))
    (f : FlatCircuit) (ρ ρ' : CAsn ([Q, Q].map Ty.eraseBit))
    (β β' : Asn (Ty.tensor Q Q).eraseBit) : K :=
  let Γ' := [Q, Q].map Ty.eraseBit ++ env art.nIn art.nOut
  let a' := (Ty.tensor Q Q).eraseBit
  csum (env art.nIn art.nOut) (fun σ => cwt _ σ *
    ((f.denote : Mat K _ _)
        (FlatCircuit.place f.nQubits f.outputs
          (append (CAsn.outB _ (Split.cjoin _ _ ρ σ)) β.1 : Basis (outputs Γ' a')))
        (FlatCircuit.place f.nQubits f.inputs
          (append (append (CAsn.inB _ (Split.cjoin _ _ ρ σ)) β.2 : Basis (inputs Γ' a'))
            (zeroIn art.compiled.z) : Basis (inputs Γ' a' ++ qs art.compiled.z))) *
      star ((f.denote : Mat K _ _)
        (FlatCircuit.place f.nQubits f.outputs
          (append (CAsn.outB _ (Split.cjoin _ _ ρ' σ)) β'.1 : Basis (outputs Γ' a')))
        (FlatCircuit.place f.nQubits f.inputs
          (append (append (CAsn.inB _ (Split.cjoin _ _ ρ' σ)) β'.2 : Basis (inputs Γ' a'))
            (zeroIn art.compiled.z) : Basis (inputs Γ' a' ++ qs art.compiled.z))))))

/-- **SWITCH adequacy** (`dilate → simplify → compile → lower`, unconditional). -/
theorem switchSimp_adequacy :
    ∃ art, switchSimp = .ok art ∧ ∃ f, lower art.compiled.circ = .ok f ∧ f.nQubits = 8 ∧
      f.gateCount = 18 ∧ ∀ (K : Type) [Scalar K] [CliffordT K] ρ ρ' β β',
        (cpm switchC ρ ρ' β β' : K) = flatReading art f ρ ρ' β β' := by
  obtain ⟨art, he, f, hf, h1, h2, -, -⟩ :=
    LowerTest.exists_of_lowersWith LowerTest.switchSimp_lowersWith
  refine ⟨art, he, f, hf, h1, h2, fun K _ _ ρ ρ' β β' => ?_⟩
  obtain ⟨f', hf', hsem⟩ := pipeline_lower_adequate (K := K) (opts := { simplify := true }) he
  rw [hf] at hf'
  cases hf'
  exact hsem ρ ρ' β β'

/-- **SWITCH adequacy** (`dilate → compile → lower`, unconditional, no simplification). -/
theorem switchRaw_adequacy :
    ∃ art, switchRaw = .ok art ∧ ∃ f, lower art.compiled.circ = .ok f ∧ f.nQubits = 8 ∧
      f.gateCount = 18 ∧ ∀ (K : Type) [Scalar K] [CliffordT K] ρ ρ' β β',
        (cpm switchC ρ ρ' β β' : K) = flatReading art f ρ ρ' β β' := by
  obtain ⟨art, he, f, hf, h1, h2, -, -⟩ :=
    LowerTest.exists_of_lowersWith LowerTest.switchRaw_lowersWith
  refine ⟨art, he, f, hf, h1, h2, fun K _ _ ρ ρ' β β' => ?_⟩
  obtain ⟨f', hf', hsem⟩ := pipeline_lower_adequate (K := K) (opts := { simplify := false }) he
  rw [hf] at hf'
  cases hf'
  exact hsem ρ ρ' β β'

end Qif.Examples.SwitchAdequacy
