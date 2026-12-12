import Qif.Circuit.Basic

/-!
# The negative-port closure macro (`qif-machine.tex`, eq. 4)

`closeFirst U` closes the **leading** wire `w` of `U : (w, data) → (w, data')` with two borrowed
registers `s t` of shape `w` that are appended at the end.  In execution order it emits

`U_{data,s} ; U†_{data,t} ; SWAP_{s,t} ; U_{data,t}`

interleaved with pure block-swap routing.  Lemma 1 (`QifProof/Circuit/Close.lean`) shows it
denotes `(Σᵢ U_{ii}) ⊗ I_s ⊗ I_t` whenever `U` is unitary and its closed input cannot signal to
its closed output.  Layout (left = first wire):

| step | circuit | layout after |
|---|---|---|
| 0 | input | `data s t` |
| 1 | `bswap data [w,w]` | `s t data` |
| 2 | `id ⊗ bswap [w] data` | `s data t` |
| 3 | `U ⊗ id` | `s data' t` |
| 4 | `id ⊗ bswap data' [w]` | `s t data'` |
| 5 | `id ⊗ U†` | `s t data` |
| 6 | `SWAP ⊗ id` | `s t data` (contents of `s`,`t` exchanged) |
| 7 | `id ⊗ U` | `s t data'` |
| 8 | `bswap [w,w] data'` | `data' s t` |
-/

namespace Qif

namespace Circuit

/-- Close the leading wire `w` of `U` (tex eq. 4); the borrowed `s t` are appended. -/
def closeFirst {w : Nat} {xs ys : Ports} (U : Circuit (w :: xs) (w :: ys)) :
    Circuit (xs ++ [w, w]) (ys ++ [w, w]) :=
  bswap xs [w, w] ⨾
  onTail w (bswap [w] xs) ⨾
  (par U (id [w]) : Circuit ((w :: xs) ++ [w]) ((w :: ys) ++ [w])) ⨾
  onTail w (bswap ys [w]) ⨾
  onTail w (adjoint U) ⨾
  (par (bswap [w] [w]) (id xs) : Circuit (([w] ++ [w]) ++ xs) (([w] ++ [w]) ++ xs)) ⨾
  onTail w U ⨾
  bswap [w, w] ys

/-- Borrowed registers for closing the leaves `ws` in order: two copies of each
(`borrow (w :: ws) = [w, w] ++ borrow ws` by `rfl`). -/
def borrow : Ports → Ports
  | [] => []
  | w :: ws => [w, w] ++ borrow ws

end Circuit

end Qif
