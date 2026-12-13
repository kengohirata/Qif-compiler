import Qif.Syntax
import Qif.Circuit.Gate
import Qif.Circuit.Basic
import Qif.Circuit.Ports
import Qif.Circuit.Route

/-!
# Structured circuit IR umbrella

* `Qif/Circuit/Gate.lean`: symbolic forward gates (no inverses).
* `Qif/Circuit/Basic.lean`: the structured forward IR (`id`, `gate`, `bswap`, `regroup`, `comp`,
  `par`, `mux` with the control last).  There is no `adjoint` constructor.
* `Qif/Circuit/Ports.lean`: port lists of types and contexts.
* `Qif/Circuit/Route.lean`: forward block permutations and `recast`.
-/
