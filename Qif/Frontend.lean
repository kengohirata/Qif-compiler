import Qif.Frontend.AST
import Qif.Frontend.Lexer
import Qif.Frontend.Parser
import Qif.Frontend.Elab
import Qif.Frontend.Print

/-!
# The Qif surface-language frontend (`docs/architecture-plan.md` §10)

`Qif.Frontend.elabProgram (dialect? : Option Dialect) (src : String) : Except String Program`
lexes, parses and elaborates a source file into a `Qif.Program` (closed globals, `ctx := []`,
`main` the elaborated `def main`).  All stages are total Lean functions, so the kernel can run
them on string literals; see `QifProof/Test/Frontend.lean`.
-/
