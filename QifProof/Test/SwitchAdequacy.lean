import QifProof.Compile.Adequacy
import Qif.Examples.Switch

/-!
# SWITCH: unconditional end-to-end adequacy

The SWITCH program is the QC-QC / LICS quantum switch of two higher-order channels
(`Qif/Examples/Switch.lean`).  After `dilate → simplify`, every cut formula of its body is
first-order.  The kernel checks this with `decide +kernel`, through the decision procedure
`firstOrderCutsB`.  T14 then applies without hypotheses:

`⟦switchC⟧_CPM = Tr_ζ[V (ρ ⊗ |1…1⟩⟨1…1|_α) V†]`, with `V = compile (simplify (dilate switchC))`.

The theorem holds over every scalar field `K`.
-/

namespace Qif.Examples.SwitchAdequacy

open Qif

/-- After simplification, every cut of the dilated SWITCH is first-order (kernel-checked). -/
theorem switchSimp_firstOrder : firstOrderCuts (simplify 4096 (dilate switchC).body) rfl :=
  firstOrderCuts_of_B _ rfl (by decide +kernel)

/-- **SWITCH adequacy** (unconditional): the CPM semantics of SWITCH is the traced, clean-work
reading of the circuit `switchSimp.compiled` produced by the pipeline. -/
theorem switch_adequacy {K : Type} [Scalar K] [CliffordT K]
    (w : Fin (compile (simplify 4096 (dilate switchC).body)).s)
    (z : Fin (compile (simplify 4096 (dilate switchC).body)).r) (hw : w.val = 0) (hz : z.val = 0)
    (ρ ρ' : CAsn ([Q, Q].map Ty.eraseBit)) (β β' : Asn (Ty.tensor Q Q).eraseBit) :
    (cpm switchC ρ ρ' β β' : K) =
      tracedCircuit (compile (simplify 4096 (dilate switchC).body)) w z ρ ρ' β β' :=
  adequacy_simplify_firstOrder 4096 switchC switchSimp_firstOrder w z hw hz ρ ρ' β β'

/-- The circuit in `switch_adequacy` is the one the pipeline produces. -/
theorem switchSimp_compiled :
    switchSimp.compiled = compile (simplify 4096 (dilate switchC).body) := rfl

end Qif.Examples.SwitchAdequacy
