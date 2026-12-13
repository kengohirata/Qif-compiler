import Qif.Frontend.AST

/-!
# Lexer (`docs/architecture-plan.md` §10.2, step 1)

The source string is read as its UTF-8 bytes (`String.toByteArray`), decoded to code points by a
structurally recursive decoder, and tokenised with fuel equal to the input length (every step
consumes at least one code point).  Tokens carry 1-based line/column positions.

Unicode tokens and their ASCII alternatives:

| token | Unicode | ASCII |
|---|---|---|
| lambda | `λ` | `\`, `fun` |
| tensor | `⊗` | `*` |
| sequence | `◁` | `<|` |
| linear arrow | `⊸` | `-o` |
| basis states | `|0⟩`, `|1⟩` | `|0>`, `|1>` |

plus `|>`, `=>`, `( ) { } . = :`, `#dialect`, natural numbers, identifiers (ASCII letters,
digits, `_`, `'`, Greek letters other than `λ`, subscript digits) and `--` line comments.
-/

namespace Qif.Frontend

/-! ## UTF-8 decoding -/

/-- Decode UTF-8 bytes to code points (Lean strings are valid UTF-8; a truncated sequence ends
the input). -/
def utf8Decode : List UInt8 → List Nat
  | [] => []
  | b :: bs =>
    let n := b.toNat
    if n < 128 then n :: utf8Decode bs
    else if n < 224 then
      match bs with
      | c :: bs' => ((n % 32) * 64 + c.toNat % 64) :: utf8Decode bs'
      | [] => []
    else if n < 240 then
      match bs with
      | c :: d :: bs' => (((n % 16) * 64 + c.toNat % 64) * 64 + d.toNat % 64) :: utf8Decode bs'
      | _ => []
    else
      match bs with
      | c :: d :: e :: bs' =>
        ((((n % 8) * 64 + c.toNat % 64) * 64 + d.toNat % 64) * 64 + e.toNat % 64) ::
          utf8Decode bs'
      | _ => []
termination_by structural l => l

/-- The code points of a string, via its UTF-8 bytes (kernel-friendly). -/
def codePoints (s : String) : List Nat := utf8Decode s.toByteArray.data.toList

/-! ## Character classes (on code points) -/

/-- `0`–`9`. -/
def isDigitCP (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- Identifier start: ASCII letters, `_`, Greek small letters other than `λ`. -/
def isIdStart (c : Nat) : Bool :=
  (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90) || c == 95 || (945 ≤ c && c ≤ 969 && c != 955)

/-- Identifier continuation: also digits, `'` and subscript digits `₀`–`₉`. -/
def isIdChar (c : Nat) : Bool :=
  isIdStart c || isDigitCP c || c == 39 || (8320 ≤ c && c ≤ 8329)

/-- Value of a list of decimal digits. -/
def digitsVal (ds : List Nat) : Nat := ds.foldl (fun acc d => acc * 10 + (d - 48)) 0

/-- A one-line rendering of a code point for error messages. -/
def renderCP (c : Nat) : String := s!"'{identStr [c]}' (U+{String.ofList (Nat.toDigits 16 c)})"

/-! ## Tokeniser -/

/-- Single-code-point symbols. -/
def symbol1? : Nat → Option Sym
  | 40 => some .lparen     -- (
  | 41 => some .rparen     -- )
  | 123 => some .lbrace    -- {
  | 125 => some .rbrace    -- }
  | 46 => some .dot        -- .
  | 58 => some .colon      -- :
  | 955 => some .lam       -- λ
  | 92 => some .lam        -- \
  | 8855 => some .tensor   -- ⊗
  | 42 => some .tensor     -- *
  | 9665 => some .seqT     -- ◁
  | 8888 => some .lolli    -- ⊸
  | 61 => some .eq         -- =
  | _ => none

/-- Two-code-point symbols: `=>`, `<|`, `-o`, `|>`. -/
def symbol2? : Nat → Nat → Option Sym
  | 61, 62 => some .darrow   -- =>
  | 60, 124 => some .seqT    -- <|
  | 45, 111 => some .lolli   -- -o
  | 124, 62 => some .pipe    -- |>
  | _, _ => none

/-- Is `c` the closing bracket of a ket, `⟩` or `>`? -/
def isKetClose (c : Nat) : Bool := c == 10217 || c == 62

/-- The tokeniser loop: fuel bounds the number of steps, each step consumes ≥ 1 code point. -/
def lexAux : Nat → List Nat → Nat → Nat → List PTok → Except FrontendError (List PTok)
  | 0, _, line, col, _ => .error ⟨.parseError, ⟨line, col⟩, "lexer fuel exhausted"⟩
  | _ + 1, [], line, col, acc => .ok ((⟨.eof, ⟨line, col⟩⟩ :: acc).reverse)
  | fuel + 1, c :: cs, line, col, acc =>
    let p : Pos := ⟨line, col⟩
    if c == 10 then lexAux fuel cs (line + 1) 1 acc
    else if c == 32 || c == 9 || c == 13 then lexAux fuel cs line (col + 1) acc
    else if c == 45 && cs.head? == some 45 then
      -- `--` comment: skip to the end of the line
      lexAux fuel (cs.dropWhile (· != 10)) line col acc
    else if isIdStart c then
      let (rest, cs') := cs.span isIdChar
      let x := c :: rest
      let tok := match keyword? x with
        | some k => Tok.kw k
        | none => Tok.ident x
      lexAux fuel cs' line (col + x.length) (⟨tok, p⟩ :: acc)
    else if isDigitCP c then
      let (rest, cs') := cs.span isDigitCP
      let ds := c :: rest
      lexAux fuel cs' line (col + ds.length) (⟨.nat (digitsVal ds), p⟩ :: acc)
    else if c == 35 then
      -- `#name`
      let (x, cs') := cs.span isIdChar
      if x.isEmpty then .error ⟨.parseError, p, "expected a directive name after '#'"⟩
      else lexAux fuel cs' line (col + 1 + x.length) (⟨.directive x, p⟩ :: acc)
    else
      match cs with
      | d :: e :: cs' =>
        if c == 124 && (d == 48 || d == 49) && isKetClose e then
          lexAux fuel cs' line (col + 3) (⟨.ket (d == 49), p⟩ :: acc)
        else match symbol2? c d with
          | some s => lexAux fuel (e :: cs') line (col + 2) (⟨.sym s, p⟩ :: acc)
          | none => match symbol1? c with
            | some s => lexAux fuel (d :: e :: cs') line (col + 1) (⟨.sym s, p⟩ :: acc)
            | none => .error ⟨.parseError, p, s!"unexpected character {renderCP c}"⟩
      | [d] =>
        match symbol2? c d with
        | some s => lexAux fuel [] line (col + 2) (⟨.sym s, p⟩ :: acc)
        | none => match symbol1? c with
          | some s => lexAux fuel [d] line (col + 1) (⟨.sym s, p⟩ :: acc)
          | none => .error ⟨.parseError, p, s!"unexpected character {renderCP c}"⟩
      | [] =>
        match symbol1? c with
        | some s => lexAux fuel [] line (col + 1) (⟨.sym s, p⟩ :: acc)
        | none => .error ⟨.parseError, p, s!"unexpected character {renderCP c}"⟩

/-- Tokenise a list of code points (the result ends with `eof`). -/
def lexCPs (cs : List Nat) : Except FrontendError (List PTok) :=
  lexAux (cs.length + 1) cs 1 1 []

/-- Tokenise a source string. -/
def lex (src : String) : Except FrontendError (List PTok) := lexCPs (codePoints src)

end Qif.Frontend
