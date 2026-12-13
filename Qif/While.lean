import Qif.While.Template
import Qif.While.Clock
import Qif.While.Sim
import Qif.While.Emit

/-!
# Measured loops under higher-order quantum control (`docs/operational-semantics.tex` §5)

The `while` back end: loop templates compiled by the finite compiler (`Qif.While.Template`),
unfolding and the SWAP clock (`Qif.While.Clock`), exact simulation (`Qif.While.Sim`) and
printers (`Qif.While.Emit`).  Proofs: `QifProof/While`.
-/
