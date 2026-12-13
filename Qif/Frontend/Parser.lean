import Qif.Frontend.Lexer

/-!
# Parser (`docs/architecture-plan.md` §10.1, §10.2 step 2)

Recursive descent over the token list.  Every parsing function takes a `fuel` argument and is
structurally recursive on it; the entry point supplies fuel proportional to the number of
tokens (each nesting level of the grammar below consumes a token within a bounded number of
calls), so fuel never runs out on real input.

```
program ::= ('#dialect' ('lics' | 'new' | 'qcqc'))? def*
def     ::= 'def' IDENT (':' type)? '=' term
type    ::= tprod (('⊸' | '-o') type)?
tprod   ::= tatom (('⊗' | '*' | '◁' | '<|') tprod)?          -- right-associative
tatom   ::= 'Q' | 'Bool' | 'I' | 'qreg' NAT | '(' type ')'          -- qreg k: k qubits
term    ::= term1 ('|>' postop)*                              -- '|>' has the lowest precedence
term1   ::= ('λ' | '\' | 'fun') patatom+ ('.' | '=>') term1
          | 'let' letpat '=' term 'in' term1
          | 'if' term 'then' term 'else' term1                -- classical (C-mode)
          | 'qif' term 'then' term 'else' term1               -- quantum (Q-mode)
          | 'while' patatom ('.' | '=>') term1                -- measured loop (C-mode)
          | postop term1                                      -- prefix form, e.g. 'await t'
          | atom+                                             -- application
postop  ::= 'await' | 'expose' | 'assocL' | 'assocR' | 'interch'
atom    ::= IDENT | 'meas' | 'true' | 'false' | KET | 'inj' NAT NAT | 'embed' '{' term '}'
          | '(' ')' | '(' term ')' | '(' term ':' type ')'
          | '(' term ('⊗' term)+ ')' | '(' term ('◁' term)+ ')'   -- right-nested tuples
letpat  ::= IDENT '◁' IDENT | '(' IDENT '◁' IDENT ')' | IDENT (':' type)? | patatom
patatom ::= IDENT | '(' ')' | '(' pat (':' type)? ')'
pat     ::= patatom ('⊗' pat)?                                 -- right-associative
```

So `let h ◁ q = M in (h x ◁ q) |> await` is `(let h ◁ q = M in (h x ◁ q)) |> await`, and
`qif c then t else e |> await` awaits the whole `qif`.
-/

namespace Qif.Frontend

/-- The next token (`eof` at the end). -/
def peekTok : List PTok → Tok
  | [] => .eof
  | t :: _ => t.tok

/-- The position of the next token. -/
def peekPos : List PTok → Pos
  | [] => ⟨0, 0⟩
  | t :: _ => t.pos

/-- Drop the next token. -/
def advance : List PTok → List PTok
  | [] => []
  | _ :: ts => ts

/-- A parse error at the next token. -/
def perr {α : Type} (ts : List PTok) (expected : String) : Except FrontendError α :=
  .error ⟨.parseError, peekPos ts, s!"expected {expected}, found {(peekTok ts).render}"⟩

/-- Fuel exhaustion (does not happen with the fuel supplied by `parseProgram`). -/
def fuelErr {α : Type} (ts : List PTok) : Except FrontendError α :=
  .error ⟨.parseError, peekPos ts, "parser fuel exhausted (input nested too deeply)"⟩

/-- Consume a given symbol. -/
def expectSym (s : Sym) (ts : List PTok) : Except FrontendError (List PTok) :=
  if peekTok ts == .sym s then .ok (advance ts) else perr ts s!"'{s.spelling}'"

/-- Consume a given keyword. -/
def expectKw (k : Kw) (ts : List PTok) : Except FrontendError (List PTok) :=
  if peekTok ts == .kw k then .ok (advance ts) else perr ts s!"'{k.spelling}'"

/-- Consume an identifier. -/
def expectIdent (ts : List PTok) : Except FrontendError (Ident × List PTok) :=
  match peekTok ts with
  | .ident x => .ok (x, advance ts)
  | _ => perr ts "an identifier"

/-- Consume a natural number. -/
def expectNat (ts : List PTok) : Except FrontendError (Nat × List PTok) :=
  match peekTok ts with
  | .nat n => .ok (n, advance ts)
  | _ => perr ts "a natural number"

/-! ## Types -/

mutual

/-- `type ::= tprod ('⊸' type)?` -/
def parseType : Nat → List PTok → Except FrontendError (STy × List PTok)
  | 0, ts => fuelErr ts
  | f + 1, ts => do
    let (a, ts) ← parseTProd f ts
    if peekTok ts == .sym .lolli then
      let (b, ts) ← parseType f (advance ts)
      pure (.arr a b, ts)
    else pure (a, ts)

/-- `tprod ::= tatom (('⊗' | '◁') tprod)?` -/
def parseTProd : Nat → List PTok → Except FrontendError (STy × List PTok)
  | 0, ts => fuelErr ts
  | f + 1, ts => do
    let (a, ts) ← parseTAtom f ts
    match peekTok ts with
    | .sym .tensor =>
      let (b, ts) ← parseTProd f (advance ts)
      pure (.tensor a b, ts)
    | .sym .seqT =>
      let (b, ts) ← parseTProd f (advance ts)
      pure (.seq a b, ts)
    | _ => pure (a, ts)

/-- `tatom ::= 'Q' | 'Bool' | 'I' | 'qreg' NAT | '(' type ')'` -/
def parseTAtom : Nat → List PTok → Except FrontendError (STy × List PTok)
  | 0, ts => fuelErr ts
  | f + 1, ts =>
    match peekTok ts with
    | .ident [81] => .ok (.q, advance ts)                          -- Q
    | .ident [66, 111, 111, 108] => .ok (.bool, advance ts)        -- Bool
    | .ident [73] => .ok (.unit, advance ts)                       -- I
    | .ident [113, 114, 101, 103] => do                            -- qreg
      let (n, ts) ← expectNat (advance ts)
      pure (.qreg n, ts)
    | .sym .lparen => do
      let (a, ts) ← parseType f (advance ts)
      let ts ← expectSym .rparen ts
      pure (a, ts)
    | _ => perr ts "a type (Q, Bool, I, qreg k or a parenthesised type)"

end

/-! ## Patterns -/

/-- Is this pattern a plain variable? -/
def Pat.isVar : Pat → Bool
  | .var .. => true
  | _ => false

mutual

/-- `patatom ::= IDENT | '(' ')' | '(' pat (':' type)? ')'` -/
def parsePatAtom : Nat → List PTok → Except FrontendError (Pat × List PTok)
  | 0, ts => fuelErr ts
  | f + 1, ts =>
    let p := peekPos ts
    match peekTok ts with
    | .ident x => .ok (.var x none p, advance ts)
    | .sym .lparen =>
      let ts := advance ts
      if peekTok ts == .sym .rparen then .ok (.unit p, advance ts)
      else do
        let (q, ts) ← parsePat f ts
        if peekTok ts == .sym .colon then
          match q with
          | .var x _ _ =>
            let (a, ts) ← parseType (f + 8) (advance ts)
            let ts ← expectSym .rparen ts
            pure (.var x (some a) p, ts)
          | _ => .error ⟨.parseError, peekPos ts,
              "a type annotation in a pattern must annotate a single variable: (x : A)"⟩
        else
          let ts ← expectSym .rparen ts
          pure (q, ts)
    | _ => perr ts "a binder (x, (x : A), () or (p ⊗ q))"

/-- `pat ::= patatom ('⊗' pat)?` -/
def parsePat : Nat → List PTok → Except FrontendError (Pat × List PTok)
  | 0, ts => fuelErr ts
  | f + 1, ts => do
    let p := peekPos ts
    let (a, ts) ← parsePatAtom f ts
    if peekTok ts == .sym .tensor then
      let (b, ts) ← parsePat f (advance ts)
      pure (.pair a b p, ts)
    else pure (a, ts)

end

/-- A structure operator keyword. -/
def postOp? : Tok → Option PostOp
  | .kw .await => some .await
  | .kw .expose => some .expose
  | .kw .assocL => some .assocL
  | .kw .assocR => some .assocR
  | .kw .interch => some .interch
  | _ => none

/-- Can this token start an argument of an application? -/
def startsAtom : Tok → Bool
  | .ident _ | .ket _ | .sym .lparen | .kw .meas | .kw .true_ | .kw .false_ | .kw .inj
  | .kw .embed => true
  | _ => false

/-- Fold a list of λ-binders over a body. -/
def mkLams (body : STerm) (p : Pos) : List Pat → STerm
  | [] => body
  | q :: qs => .lam q (mkLams body p qs) p

/-! ## Terms -/

mutual

/-- `term ::= term1 ('|>' postop)*` -/
def parseTerm : Nat → List PTok → Except FrontendError (STerm × List PTok)
  | 0, ts => fuelErr ts
  | f + 1, ts => do
    let (t, ts) ← parseTerm1 f ts
    postLoop f t ts

/-- The `|> op` suffixes. -/
def postLoop : Nat → STerm → List PTok → Except FrontendError (STerm × List PTok)
  | 0, _, ts => fuelErr ts
  | f + 1, t, ts =>
    if peekTok ts == .sym .pipe then
      let p := peekPos ts
      let ts := advance ts
      match postOp? (peekTok ts) with
      | some op => postLoop f (.post op t p) (advance ts)
      | none => perr ts "await, expose, assocL, assocR or interch after '|>'"
    else .ok (t, ts)

/-- `term1`: binders, conditionals, prefix structure operators and applications. -/
def parseTerm1 : Nat → List PTok → Except FrontendError (STerm × List PTok)
  | 0, ts => fuelErr ts
  | f + 1, ts =>
    let p := peekPos ts
    match peekTok ts with
    | .sym .lam | .kw .fun_ => do
      let (ps, ts) ← parseBinders f (advance ts)
      if ps.isEmpty then perr ts "a binder after λ"
      else
        let ts ← (if peekTok ts == .sym .dot || peekTok ts == .sym .darrow then .ok (advance ts)
          else perr ts "'.' after the binders of λ")
        let (body, ts) ← parseTerm1 f ts
        pure (mkLams body p ps, ts)
    | .kw .let_ => parseLet f (advance ts) p
    | .kw .if_ => do
      let (c, ts) ← parseTerm f (advance ts)
      let ts ← expectKw .then_ ts
      let (t, ts) ← parseTerm f ts
      let ts ← expectKw .else_ ts
      let (e, ts) ← parseTerm1 f ts
      pure (.cif c t e p, ts)
    | .kw .qif => do
      let (c, ts) ← parseTerm f (advance ts)
      let ts ← expectKw .then_ ts
      let (t, ts) ← parseTerm f ts
      let ts ← expectKw .else_ ts
      let (e, ts) ← parseTerm1 f ts
      pure (.qif c t e p, ts)
    | .kw .while_ => do
      let (q, ts) ← parsePatAtom (f + 8) (advance ts)
      let ts ← (if peekTok ts == .sym .dot || peekTok ts == .sym .darrow then .ok (advance ts)
        else perr ts "'=>' after the state binder of while")
      let (body, ts) ← parseTerm1 f ts
      pure (.whileL q body p, ts)
    | tok =>
      match postOp? tok with
      | some op => do
        let (t, ts) ← parseTerm1 f (advance ts)
        pure (.post op t p, ts)
      | none => do
        let (a, ts) ← parseAtom f ts
        appLoop f a ts

/-- The binders of a λ (at least one expected by the caller). -/
def parseBinders : Nat → List PTok → Except FrontendError (List Pat × List PTok)
  | 0, ts => fuelErr ts
  | f + 1, ts =>
    match peekTok ts with
    | .ident _ | .sym .lparen => do
      let (q, ts) ← parsePatAtom (f + 8) ts
      let (qs, ts) ← parseBinders f ts
      pure (q :: qs, ts)
    | _ => .ok ([], ts)

/-- `let letpat '=' term 'in' term1` (after `let`). -/
def parseLet : Nat → List PTok → Pos → Except FrontendError (STerm × List PTok)
  | 0, ts, _ => fuelErr ts
  | f + 1, ts, p =>
    let seqPat : Option (Ident × Pos × Ident × Pos × List PTok × Bool) :=
      match ts with
      | ⟨.ident h, hp⟩ :: ⟨.sym .seqT, _⟩ :: ⟨.ident q, qp⟩ :: rest => some (h, hp, q, qp, rest, false)
      | ⟨.sym .lparen, _⟩ :: ⟨.ident h, hp⟩ :: ⟨.sym .seqT, _⟩ :: ⟨.ident q, qp⟩ :: rest =>
        some (h, hp, q, qp, rest, true)
      | _ => none
    match seqPat with
    | some (h, hp, q, qp, ts, paren) => do
      let ts ← (if paren then expectSym .rparen ts else .ok ts)
      let ts ← expectSym .eq ts
      let (t, ts) ← parseTerm f ts
      let ts ← expectKw .in_ ts
      let (u, ts) ← parseTerm1 f ts
      pure (.letSeq h hp q qp t u p, ts)
    | none => do
      let (pat, ts) ← (match ts with
        | ⟨.ident x, xp⟩ :: rest =>
          if peekTok rest == .sym .colon then do
            let (a, rest) ← parseType (f + 8) (advance rest)
            pure (Pat.var x (some a) xp, rest)
          else .ok (Pat.var x none xp, rest)
        | _ => parsePatAtom (f + 8) ts)
      let ts ← expectSym .eq ts
      let (t, ts) ← parseTerm f ts
      let ts ← expectKw .in_ ts
      let (u, ts) ← parseTerm1 f ts
      pure (.letIn pat t u p, ts)

/-- Application by juxtaposition (left-associative). -/
def appLoop : Nat → STerm → List PTok → Except FrontendError (STerm × List PTok)
  | 0, _, ts => fuelErr ts
  | f + 1, t, ts =>
    if startsAtom (peekTok ts) then do
      let p := peekPos ts
      let (a, ts) ← parseAtom f ts
      appLoop f (.app t a p) ts
    else .ok (t, ts)

/-- Atoms. -/
def parseAtom : Nat → List PTok → Except FrontendError (STerm × List PTok)
  | 0, ts => fuelErr ts
  | f + 1, ts =>
    let p := peekPos ts
    match peekTok ts with
    | .ident x => .ok (.var x p, advance ts)
    | .kw .meas => .ok (.meas p, advance ts)
    | .kw .true_ => .ok (.bconst true p, advance ts)
    | .kw .false_ => .ok (.bconst false p, advance ts)
    | .ket b => .ok (.ket b p, advance ts)
    | .kw .inj => do
      let (n, ts) ← expectNat (advance ts)
      let (m, ts) ← expectNat ts
      pure (.inj n m p, ts)
    | .kw .embed => do
      let ts ← expectSym .lbrace (advance ts)
      let (t, ts) ← parseTerm f ts
      let ts ← expectSym .rbrace ts
      pure (.embed t p, ts)
    | .sym .lparen =>
      let ts := advance ts
      if peekTok ts == .sym .rparen then .ok (.unit p, advance ts)
      else do
        let (t, ts) ← parseTerm f ts
        match peekTok ts with
        | .sym .rparen => pure (t, advance ts)
        | .sym .colon =>
          let (a, ts) ← parseType (f + 8) (advance ts)
          let ts ← expectSym .rparen ts
          pure (.annot t a p, ts)
        | .sym .tensor =>
          let (u, ts) ← parseTuple f true (advance ts)
          let ts ← expectSym .rparen ts
          pure (.pair t u p, ts)
        | .sym .seqT =>
          let (u, ts) ← parseTuple f false (advance ts)
          let ts ← expectSym .rparen ts
          pure (.seq t u p, ts)
        | _ => perr ts "')', ':', '⊗' or '◁'"
    | _ => perr ts "a term"

/-- The tail of a right-nested tuple `t₂ ⊗ … ⊗ tₙ` (`tensor = true`) or `t₂ ◁ … ◁ tₙ`. -/
def parseTuple : Nat → Bool → List PTok → Except FrontendError (STerm × List PTok)
  | 0, _, ts => fuelErr ts
  | f + 1, tensor, ts => do
    let p := peekPos ts
    let (t, ts) ← parseTerm f ts
    let sep : Sym := if tensor then .tensor else .seqT
    if peekTok ts == .sym sep then
      let (u, ts) ← parseTuple f tensor (advance ts)
      pure ((if tensor then STerm.pair t u p else STerm.seq t u p), ts)
    else pure (t, ts)

end

/-! ## Programs -/

/-- The identifiers `dialect`, `lics`, `new`, `qcqc`. -/
def dialectIdent : Ident := [100, 105, 97, 108, 101, 99, 116]

/-- A dialect name given as code points. -/
def dialectOfIdent? : Ident → Option Dialect
  | [108, 105, 99, 115] => some .lics     -- lics
  | [110, 101, 119] => some .new          -- new
  | [113, 99, 113, 99] => some .qcqc      -- qcqc
  | _ => none

/-- `def name (: type)? = term` (after `def`). -/
def parseDef (fuel : Nat) (ts : List PTok) (p : Pos) : Except FrontendError (SDef × List PTok) := do
  let (x, ts) ← expectIdent ts
  let (ty, ts) ← (if peekTok ts == .sym .colon then do
      let (a, ts) ← parseType fuel (advance ts)
      pure (some a, ts)
    else .ok (none, ts))
  let ts ← expectSym .eq ts
  let (body, ts) ← parseTerm fuel ts
  pure (⟨x, p, ty, body⟩, ts)

/-- The sequence of definitions, up to `eof`. -/
def parseDefs : Nat → List PTok → Nat → Except FrontendError (List SDef)
  | 0, ts, _ => fuelErr ts
  | n + 1, ts, fuel =>
    match peekTok ts with
    | .eof => .ok []
    | .kw .def_ => do
      let (d, ts) ← parseDef fuel (advance ts) (peekPos ts)
      let ds ← parseDefs n ts fuel
      pure (d :: ds)
    | _ => perr ts "'def' or end of input"

/-- Parse a token list (as produced by `lex`). -/
def parseTokens (ts : List PTok) : Except FrontendError SProgram := do
  let fuel := 16 * ts.length + 64
  let (dialect, ts) ← (match ts with
    | ⟨.directive x, p⟩ :: ⟨.ident d, dp⟩ :: rest =>
      if x == dialectIdent then
        match dialectOfIdent? d with
        | some dl => .ok (some dl, rest)
        | none => .error ⟨.parseError, dp, s!"unknown dialect '{identStr d}' (expected lics, new or qcqc)"⟩
      else .error ⟨.parseError, p, s!"unknown directive '#{identStr x}'"⟩
    | ⟨.directive x, p⟩ :: _ => .error ⟨.parseError, p, s!"malformed directive '#{identStr x}'"⟩
    | _ => .ok (none, ts))
  let defs ← parseDefs (ts.length + 1) ts fuel
  pure ⟨dialect, defs⟩

/-- Lex and parse a source string. -/
def parseSource (src : String) : Except FrontendError SProgram := do
  parseTokens (← lex src)

end Qif.Frontend
