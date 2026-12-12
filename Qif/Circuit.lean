import Qif.Syntax
import Qif.Circuit.Gate
import Qif.Circuit.Basic
import Qif.Circuit.Close
import Qif.Circuit.Ports
import Qif.Circuit.Route

/-!
# Circuit IR umbrella

* `Qif/Circuit/Gate.lean`: symbolic gates.
* `Qif/Circuit/Basic.lean`: the structured IR (`id`, `gate`, `bswap`, `regroup`, `comp`, `par`,
  `mux` with the control last, `adjoint`).
* `Qif/Circuit/Close.lean`: the closure macro `closeFirst` (tex eq. 4).
* `Qif/Circuit/Ports.lean`: `Γ ⊢ A` boundaries `Γ⁺ A⁻ → Γ⁻ A⁺`.
* `Qif/Circuit/Route.lean`: block permutations, routing from `Split`/`Exchange`, `injCircuit`,
  `closeAll`, padding.
-/
