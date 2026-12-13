# Qif マニュアル

**Qif** は、高階な量子制御計算体系 $\lambda_{\mathrm{qif}}$（[arXiv:2607.15926](https://arxiv.org/abs/2607.15926)）に量子測定・古典制御・非有界な `while` ループ（QC-QC の arXiv 論文および研究ノート）を組み合わせた量子プログラミング言語のコンパイラ・厳密シミュレータ・Lean 4 形式検証スイートである。

測定を含むチャネルや反復回数が確率的に決まる `while` ループを束縛し、それらを量子的な重ね合わせの下で異なる順序に合成する（量子 SWITCH など）プログラムを記述できる。コンパイラは、随伴回路（$U^\dagger$）やクロージャ用の作業レジスタを一切使わず、元のゲートを順方向（forward）に並べた平坦な qubit 回路および OpenQASM を生成する。主要な定理はすべて `sorry`・独自公理・`native_decide` なしで Lean 4 カーネルにより検証されている。

---

## 目次

1. [概要と基本アイデア](#1-概要と基本アイデア)
2. [クイックスタート](#2-クイックスタート)
3. [表面言語の仕様](#3-表面言語の仕様)
4. [随伴を使わない有限部分のコンパイル](#4-随伴を使わない有限部分のコンパイル)
5. [非有界な `while` と量子 SWAP クロック](#5-非有界な-while-と量子-swap-クロック)
6. [スモールステップ操作的意味論（推論規則）](#6-スモールステップ操作的意味論推論規則)
7. [CLI リファレンス（`qifc`）・OpenQASM・回路図・厳密シミュレーション](#7-cli-リファレンスqifcopenqasm回路図厳密シミュレーション)
8. [形式検証ガイド（`QifProof`）](#8-形式検証ガイドqifproof)

---

## 1. 概要と基本アイデア

### 量子分岐（`qif`）と古典分岐（`if`）

古典的な分岐 `if b then M else N` では、事前に測定した古典値 `b : Bool` に応じて片方の枝だけを実行する。これに対して量子分岐 `qif c then M else N` では、制御用の qubit `c : Q` を測定せずに保持したまま、二つの枝を量子的な重ね合わせで実行する。さらに $\lambda_{\mathrm{qif}}$ の枠組みに従い、`qif` は一階の状態だけでなく**関数やチャネル**も値として返せる。

`qif` の型付け規則は次の通りである。

$$\frac{\Delta_0 \vdash_Q c : Q \qquad \Delta_1 \vdash_Q t : A \qquad \Delta_1 \vdash_Q e : A}{\Delta_0, \Delta_1 \vdash_Q \mathsf{qif}(c, t, e) : A \triangleleft Q}$$

重要な点は二つある。
1. 両枝 $t$ と $e$ は**まったく同じ線形文脈 $\Delta_1$** を消費する（制御側 $\Delta_0$ とは互いに素）。$c$ の各基底状態 $|0\rangle, |1\rangle$ において実行される枝は一方だけだからである。
2. 結果の型はテンソル積 $A \otimes Q$ ではなく列合成型 $A \triangleleft Q$ になる。本体側の計算が $c$ に依存している間は制御線を切り離せないが、左側が一階の型になれば `await` によって $A \otimes Q$ へ移せる。

### なぜ線形束縛の共有が干渉を保つのか

代表的な例が `examples/switch.qif` の量子 SWITCH である。`Dz`（$Z$ 基底の完全脱位相化）と `Dx`（$X$ 基底の完全脱位相化）を定義し、その適用順序を制御 qubit `c` で切り替える。

```text
def Dz = λu. if meas u then |1⟩ else X |1⟩
def Dx = λu. let d = Dz in H (d (H u))

def main = λ(c ⊗ x).
  let f = Dz in
  let g = Dx in
  embed {
    let h ◁ q =
      qif c then (λy. g (f y)) else (λy. f (g y))
    in (h x ◁ q)
    |> await
  }
```

`let f = Dz in let g = Dx in ...` を `embed { ... }` の**外側**（C モード）に書いているのが肝心である。
- C モードで `Dz`, `Dx` をインスタンス化すると、それぞれに 1 組の環境入力 $\alpha$ と環境出力（シンク）$\zeta$ が割り当てられる。
- `embed { ... }` の中（Q モード）に入ると、`f` と `g` は型 `Q ⊸ Q` の通常の線形変数として扱われる。`qif` の両枝が同じ線形変数 `f`, `g` を呼び出すため、両方の実行順序が**同じ**測定記録レジスタ（$\zeta$）へ書き込む。
- その結果、入力 $|+\rangle \otimes |0\rangle$ に対して二つの順序 $g \circ f$ と $f \circ g$ が干渉し、出力された制御 qubit `q` を $X$ 基底で測ったとき $|+\rangle$ を得る確率は **$3/4$** になる（環境レジスタを実行順に入れ替えてしまったり、古典混合に落としたりすると $1/2$ になる）。

この仕組みは非有界な `while` ループにもそのまま拡張できる（`examples/while_switch.qif`）。毎回公平なコインを投げて `true` なら `X` を掛けて続行し `false` で終了するループ `F : Q ⊸ Q` を $Z$ と SWITCH すると、$r$ 回継続して終了する履歴では両順序の相対符号が $(-1)^r$ となり、入力 $|+\rangle \otimes |0\rangle$ に対して制御 qubit で $|+\rangle$ を得る確率は

$$P(+) = \frac{1}{2} + \frac{1}{8} + \frac{1}{32} + \cdots = \frac{2}{3}$$

へ収束する。ラウンド 0 の後に「どちらの枝の待機位置に入ったか」を測ると干渉が壊れ、確率は $1/2$ へ落ちる。

### コンパイルの流れ

`while` を含まない有限プログラムに対して、`qifc` は次のパイプラインを実行する（`Qif/Compiler.lean`, `Qif/Circuit/Lower.lean`）。

```text
  ソース (.qif)
    │  Qif.Frontend（字句解析 → 構文解析 → エラボレーション）
    ▼
  Term .c Γ A          （型付き Q/C 導出木）
    │  Qif.dilate      （測定・Bool・古典 if・グローバル定義を α, ζ へ展開）
    ▼
  Term .q Γ' A♯        （Γ♯ ++ α ++ ζ 上の純粋な λ_qif 項）
    │  Qif.simplify    （任意: mux への押し込み + β 簡約; --no-simplify で省略可）
    ▼
  Compiled Γ' A♯       （Qif.compileQ: 準備変数導入 → スタック機械 → 読み出し → 境界整形）
    │  Qif.lower       （構造化 Circuit → 多重制御付きの平坦なゲート列）
    ▼
  FlatCircuit          ──▶ OpenQASM 3.0 / 2.0, flat, viz, svg, ℚ(ζ₈) 厳密シミュレーション
```

`while` を含むプログラムでは、`Qif/While/Template.lean` がルートと各ループ本体（1 ステップ分）を有限パイプラインで**テンプレート**へコンパイルし、再帰や入れ子の呼び出しを抽象スロット `Gate.call` として残す。続いて `Qif/While/Clock.lean` が各ラウンドの展開リスト $L_r$ と**SWAP クロック**を生成し、OpenQASM 3.0 の出力や厳密シミュレーション（`Qif/While/Sim.lean`）を行う。

---

## 2. クイックスタート

### ビルドとスモークテスト

Qif は **Lean 4.36.0**（[`lean-toolchain`](../lean-toolchain) で固定）のみに依存し、外部 Lean パッケージは不要である。[elan](https://github.com/leanprover/elan) を導入した上で次を実行する。

```sh
lake build
```

これによりコンパイラ本体 `Qif`・形式証明ライブラリ `QifProof`（`QifProof/Audit.lean` の公理監査を含む）・実行ファイル `smoke` および `qifc` がビルドされる。

動作確認として `smoke` を走らせる。

```sh
lake exe smoke
```

以下がすべて成功することを確認できる。
- 有限 SWITCH（`examples/switch.qif`）の簡約あり・なし双方での検証（`Choi = SWITCH: true`, `P(+) = 3/4`, シンク入替時 `P(+) = 1/2`）
- 16 × 2 通りの回帰テストと、負の対照実験（環境を誤って入れ替えた SWITCH の棄却）
- ラウンド 8 までの `while` SWITCH ベンチマーク（`halted = 255/256`, `pending = 1/256`, `P(+ ≤ 8) = 85/128`, `P(+ | returned) = 2/3`, 待機位置測定時 `P(+ ≤ 8) = 255/512`）

*(注: `python/check_while_clock.py` は Python 3.10 以降の標準ライブラリのみで動作する。`python/qcqc_bridge.py` は任意の浮動小数点検算用で NumPy を必要とする。)*

### 最初のコンパイル・可視化・シミュレーション

`examples/switch.qif` を OpenQASM 3.0 へコンパイルする。

```sh
lake exe qifc examples/switch.qif
```

統計情報と Unicode 回路図を表示する。

```sh
lake exe qifc examples/switch.qif --emit stats
lake exe qifc examples/switch.qif --emit viz --width 90
```

`--emit stats` の出力例：

```text
type        : (Q ⊗ Q) ⊸ Q ⊗ Q
parameters  : c, x
pipeline    : dilate → simplify → compile
neg. cuts   : 0 (negative ports of cut formulas)
machine     : 10756 step(s)
IR nodes    : 10395
IR records  : 777
preparation : 0 qubit(s) in |0⟩ (consumed; no work register)
environment : 6 α input(s), 6 ζ sink(s)
flat        : 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
controls    : [(0, 0), (1, 10), (2, 8)] (number of controls, gate count)
```

SVG 回路図の保存と、入力 $|+\rangle \otimes |0\rangle$ に対する $\mathbb{Q}(\zeta_8)$ 厳密シミュレーション：

```sh
lake exe qifc examples/switch.qif --emit svg --out switch.svg
lake exe qifc examples/switch.qif --emit sim --input "+0"
```

有限プログラムで `--input` を省略して `--emit sim` を実行すると、チャネルの Choi 行列全体が出力される。

`while` を含むプログラムでは `--rounds R`（既定値 `4`）を指定する。

```sh
lake exe qifc examples/while_switch.qif --rounds 8 --emit stats
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0" --measure-sites
```

---

## 3. 表面言語の仕様

### 字句と記号（Unicode / ASCII）

行コメントは `--` で始まる。Unicode 記号にはすべて ASCII の代替表記が用意されている（`Qif/Frontend/Lexer.lean`）。

| 構文要素 | Unicode | ASCII 代替 |
| --- | --- | --- |
| ラムダ抽象 | `λx. t`, `λx => t` | `\x. t`, `fun x => t`, `fun x. t` |
| テンソル積 | `A ⊗ B`, `(a ⊗ b)` | `A * B`, `(a * b)` |
| 列合成（seq） | `A ◁ B`, `(a ◁ b)` | `A <| B`, `(a <| b)` |
| 線形関数型 | `A ⊸ B` | `A -o B` |
| 基底状態 | `\|0⟩`, `\|1⟩` | `\|0>`, `\|1>` |
| 後置演算子 | `t \|> op` | `t \|> op` |

識別子は英字・`_`・`λ` 以外のギリシャ小文字で始まり、数字・`'`・添字数字 `₀`–`₉` を続けられる。

### 型と結合順位・型クラス

コアの型（`Ty`、`Qif/Syntax.lean`）は次の通り。

- `Q`：1 qubit（`qreg 1` の略記）
- `qreg k`：$k$ 本の qubit レジスタ（ビッグエンディアン、`qreg 0` は `I` と同型）
- `I`：単位型（**型**の位置では単位型だが、**項**の位置に書いた `I` は恒等関数 `Q ⊸ Q` を表す）
- `Bool`：古典ブール型（C モード専用）
- `A ⊗ B`：テンソル積（右結合）
- `A ◁ B`：列合成積（右結合）
- `A ⊸ B`：線形関数（右結合、`⊗` と `◁` より弱い結合）

モード境界や構造規則の適用条件として、二つの述語が用いられる。
- **量子専用型（`Ty.quantum`）**：`Bool` を含まない型。`embed { ... }` へ持ち込める自由変数・返り値はこの型に限られる。
- **一階型（`Ty.fo`）**：`⊸` を含まない型。`await` の左側、`expose` の末尾、古典 `if` の結果、`while` の状態型に要求される。

### 文法概要

`Qif/Frontend/Parser.lean` に基づく文法：

```text
program ::= ('#dialect' ('lics' | 'new' | 'qcqc'))? def*
def     ::= 'def' IDENT (':' type)? '=' term
term    ::= term1 ('|>' postop)*
term1   ::= ('λ' | '\' | 'fun') patatom+ ('.' | '=>') term1
          | 'let' letpat '=' term 'in' term1
          | 'if' term 'then' term 'else' term1
          | 'qif' term 'then' term 'else' term1
          | 'while' patatom ('.' | '=>') term1
          | postop term1
          | atom+
postop  ::= 'await' | 'expose' | 'assocL' | 'assocR' | 'interch'
atom    ::= IDENT | 'meas' | 'true' | 'false' | KET | 'inj' NAT NAT | 'embed' '{' term '}'
          | '(' ')' | '(' term ')' | '(' term ':' type ')'
          | '(' term ('⊗' term)+ ')' | '(' term ('◁' term)+ ')'
letpat  ::= IDENT '◁' IDENT | '(' IDENT '◁' IDENT ')' | IDENT (':' type)? | patatom
patatom ::= IDENT | '(' ')' | '(' pat (':' type)? ')'
pat     ::= patatom ('⊗' pat)?
```

`|>` の優先順位が最も低いため、`let h ◁ q = M in (h x ◁ q) |> await` は `(let h ◁ q = M in (h x ◁ q)) |> await` として構文解析される。

### Q モードと C モード

トップレベルの `def` は **C モード**（$\Gamma; \Delta \vdash_C M : A$）で検査され、`embed { ... }` の内部は **Q モード**（$\Delta \vdash_Q M : P$）で検査される。

| 構文 | Q モード | C モード | 備考 |
| --- | --- | --- | --- |
| `λ`、関数適用、`()`、`⊗`、`let` | 可 | 可 | 線形変数はちょうど 1 回使用 |
| ゲート（`X`, `Y`, `Z`, `H`, `S`, `Sdg`, `T`, `Tdg`, `CX`, `CZ`, `SWAP`, `CCX`）、`I`、`inj k K` | 可 | 可 | C モードでは自動的に Q 項として埋め込まれる |
| `\|0⟩`, `\|1⟩` | 可（`inj 0 1`） | 可（`ket`） | Q モードでは準備 qubit `z`、C モードでは環境入力 `α` を消費 |
| `qif`, `◁`, `let h ◁ q`, `await`, `expose`, `assocL`, `assocR`, `interch` | 可 | 不可 | `embed { ... }` の中に書く |
| `Bool`, `true`, `false`, `meas`, `if`, `while`, グローバル定義の参照 | 不可 | 可 | `Bool` を含まない型に束縛した変数経由なら Q モードへ渡せる |

**なぜ二つのモードを分けるか。** Q モードは純粋なコヒーレント量子計算を表す。`embed { ... }` 内で直接 `meas` や `while` を呼べると、測定環境やループ状態の割り当てが暗黙に複製・曖昧化されやすい。そこで、測定やループを含むチャネルは C モードで `let f = ...` のように線形変数へ束縛し、型が `Bool` を含まない（たとえば `Q ⊸ Q`）ことを確認した上で Q モードへ渡す設計になっている。

### 線形性と分岐間のリソース一致

すべての束縛変数は線形であり、**ちょうど 1 回**使わなければならない。
- `⊗`、`◁`、適用 `f x`、`let` では、部分式どうしの自由変数が互いに素に分割される。
- `qif c then t else e` と `if b then t else e` では、条件式と枝の間は互いに素である一方、**二つの枝 `t` と `e` はまったく同じ線形変数の集合を消費しなければならない**（構文上の出現順には依存せず、束縛 ID によって一致を判定する）。
- `let h ◁ q = M in (N₁ ◁ N₂)` では、`h` は左側 `N₁` で、`q` は右側 `N₂` でそれぞれ消費されなければならない。

### 組み込みプリミティブと結合子

- **ゲート**：
  - 1 qubit（`Q ⊸ Q`）：`X`, `Y`, `Z`, `H`, `S`, `Sdg`, `T`, `Tdg`、および恒等写像 `I`
  - 2 qubit（`Q ⊗ Q ⊸ Q ⊗ Q`）：`CX`, `CZ`, `SWAP`
  - 3 qubit（`Q ⊗ Q ⊗ Q ⊸ Q ⊗ Q ⊗ Q`）：`CCX`
- **レジスタ埋め込み**：`inj k K : qreg k ⊸ qreg K`（$k \le K$）。上位に $K - k$ 本の $|0\rangle$ を補い、$|i\rangle \mapsto |0\dots 0\,i\rangle$ へ写す。
- **BV / $\lambda_{\mathrm{qif}}$ 構造演算子**（前置または `|>` による後置）：
  - `await : A ◁ B ⊸ A ⊗ B`（条件：`A.fo = true`）
  - `expose : (A ⊸ (B ◁ C)) ⊸ ((A ⊸ B) ◁ C)`（条件：`C.fo = true`）
  - `assocL : (A ◁ B) ◁ C ⊸ A ◁ (B ◁ C)`
  - `assocR : A ◁ (B ◁ C) ⊸ (A ◁ B) ◁ C`（出現位置に制限なし）
  - `interch : (A ◁ C) ⊗ (B ◁ D) ⊸ (A ⊗ B) ◁ (C ⊗ D)`
- **測定付き `while`（C モード）**：
  `while (x : X) => S`（型が推論できる場合は `while x => S` と省略可）。状態型 `X` は一階型でなければならず、本体 `S : Bool ⊗ X` が参照できるのは `x` と閉じたグローバル定義だけ（外側の線形変数は捕捉できない）。`false ⊗ y` で状態 `y` を返して終了し、`true ⊗ y` で次のステップへ進む。

### 表面方言（`new` / `lics` / `qcqc`）

ファイル先頭の `#dialect ...` 指令または `--dialect` オプションで、`qif c then t else e` の解釈を切り替えられる。

| 方言 | エラボレーション先 | 結果型 |
| --- | --- | --- |
| `new`（既定） | `mux c e t`（`then` が `\|1⟩`、`else` が `\|0⟩`） | `A ◁ Q` |
| `lics` | `mux c t e`（`then` が `\|0⟩`、`else` が `\|1⟩`） | `A ◁ Q` |
| `qcqc` | `swap (await (mux c e t))`（一階型 `A` のみ、`then` が `\|1⟩`） | `Q ⊗ A` |

具体例は [`examples/switch.qif`](../examples/switch.qif), [`examples/switch_lics.qif`](../examples/switch_lics.qif), [`examples/qcqc_choose.qif`](../examples/qcqc_choose.qif) を参照。

### よくある型エラーと対処法（`examples/bad/`）

`examples/bad/` には典型的なエラー例が収められている。

| エラー種別 | 原因 | 例 |
| --- | --- | --- |
| `LinearUnused` | 線形変数が一度も使われていない | `examples/bad/unused.qif` |
| `LinearDuplicate` | 線形変数が 2 回以上使われている | `examples/bad/duplicate.qif` |
| `BranchResourceMismatch` | `qif` / `if` の両枝で消費する線形変数が一致しない | `examples/bad/branch_mismatch.qif` |
| `BoolInQMode` | `Bool` 型の値や `true`/`false` が `embed { ... }` に現れた | `examples/bad/bool_in_embed.qif` |
| `MeasInQMode` | `meas` を `embed { ... }` 内で使った | `examples/bad/meas_in_embed.qif` |
| `HigherOrderCif` | 古典 `if` の返り値が関数型になっている | `examples/bad/higher_order_cif.qif` |
| `PrematureAwait` | 左側が関数型である `A ◁ B` に `await` を適用した | `examples/bad/premature_await.qif` |
| `SeqBinderMisuse` | `let h ◁ q = M in (N₁ ◁ N₂)` で `h` や `q` が逆の成分で使われた | `examples/bad/seq_binder.qif` |
| `DialectError` | `#dialect qcqc` で高階な `qif` を書いた | `examples/bad/qcqc_higher_order.qif` |
| `WhileInQMode` | `while` を `embed { ... }` 内に書いた（外側で `let` 束縛する） | `examples/bad/while_in_embed.qif` |
| `HigherOrderWhile` | `while` の状態型に `⊸` が含まれる | `examples/bad/while_higher_order.qif` |
| `WhileCapture` | `while` 本体が外側の線形変数を捕捉している | `examples/bad/while_capture.qif` |

このほか、グローバル定義を `embed` 内で直接参照した場合の `GlobalInQMode`、Q モード専用構文を C モードに書いた場合の `QOnlyInCMode` などが定義されている（`Qif/Frontend/AST.lean`）。

---

## 4. 随伴を使わない有限部分のコンパイル

高階な量子分岐を含む項（例：`qif c then (λy. g (f y)) else (λy. f (g y))`）を、ゲートを一切反転（$U^\dagger$）せず、またクロージャ用の補助量子ビットも確保せずに、一階の順方向ゲート列へコンパイルする手法（[`docs/seq-progress.pdf`](seq-progress.pdf), [`docs/operational-semantics.ja.md`](operational-semantics.ja.md)）を解説する。

### 符号付きポートと入力幅だけでは止まる理由

各型 $A$ には正のポート数 $a^+ = \text{Ty.pos } A$ と負のポート数 $a^- = \text{Ty.neg } A$ があり、**符号付き幅**を $w(A) = a^+ - a^-$ と定義する。

$$
\begin{aligned}
(\mathsf{qreg}\ k)^+ &= k, & (\mathsf{qreg}\ k)^- &= 0, \\
I^+ = \mathsf{Bool}^+ &= 0, & I^- = \mathsf{Bool}^- &= 0, \\
(A \otimes B)^\pm &= A^\pm + B^\pm, & (A \triangleleft B)^\pm &= A^\pm + B^\pm, \\
(A \multimap B)^+ &= A^- + B^+, & (A \multimap B)^- &= A^+ + B^-.
\end{aligned}
$$

たとえば $H = Q \multimap Q$ は $w(H) = 0$ であり、カリー化された 2 引数関数 $D = Q \multimap (Q \multimap Q)$ は $w(D) = -1$ になる。値に「入力線の本数＝$w(A)$」だけを割り当てる規約では、$H$ を通して制御線を次の段へ渡すことすら表せず、$w(D) = -1$ に至っては負の本数の入力線を要求することになり表現できない。

### 副出力：$\mathcal{V}_A(n, e)$ と $\mathcal{T}_A(n, e)$

この問題を解決するため、`Qif/Machine/Data.lean` の機械は値 $\mathcal{V}_A(n, e)$ と計算プラン $\mathcal{T}_A(n, e)$ に、$n$ 本の入力線に加えて外側の文脈へ返す $e$ 本の**副出力**（side outputs）を持たせ、次の等式を不変条件として保つ。

$$n - e = w(A) \qquad \text{（すなわち } n + a^- = a^+ + e\text{）}.$$

これにより、
- 制御線を 1 本素通りさせる $H = Q \multimap Q$ は $(n, e) = (1, 1)$ で表現でき、
- $D = Q \multimap (Q \multimap Q)$ は $(n, e) = (0, 1)$（適用時に余剰の負ポート 1 本を副出力へ返す）で表せる。
- 環境シンク $\zeta : Q \multimap I$ は $a^+ = 0, a^- = 1$ なので、$(n, e) = (0, 1)$ となり、末尾でトレースアウトされる 1 本の物理出力線に対応する。

計算プラン `Plan A n e` は 5 つの構成子からなる。
- `ret v`：値 `v : Val A n e` を返す葉；
- `pre P T`：手前で順方向の命令列 `P : Circ n` を実行する；
- `post T P`：副出力側へ順方向の配線入替・回路 `P : Circ e` を後置する；
- `keep k T`：末尾 $k$ 本の入力をそのまま末尾 $k$ 本の副出力へバイパスする；
- `case T₀ T₁`：末尾 1 本の制御線に応じて分岐し、その制御線を末尾の副出力として次へ渡す。

出力先となる `Circ k`（`Qif/Machine/Circ.lean`）は `id`, `gate g`, `swap a b`, `seq`, `par`, `ctrl` のみからなり、随伴構成子は存在しない。

### 準備パス（`Term.prep`）

実行機械にかける前に、`Term.prep`（`Qif/Machine/Prep.lean`）がすべての `inj k K`（Q モードの $|0\rangle, |1\rangle$ を含む）を取り除く。各 `inj k K` が必要とする $K - k$ 本のゼロ初期化 qubit を文脈変数 `t.zctx` としてスレッドし（`mux` の両枝では同じ変数ブロックを共有する）、項を平衡（$w(\Gamma) = w(A)$）にする。

### 分解補題 `split` と制限なしの `assocR` / `expose`

`assocR`, `assocL`, `expose` を簡約する際には、型 $A \triangleleft B$ の計算プランを前後二段へ分解する**分解補題 `split`** が要となる。

$$\operatorname{split} : \mathcal{T}_{A \triangleleft B}(n, e) \longrightarrow \mathcal{T}_A(n, m) \times \mathcal{T}_B(m, e), \qquad m = n - w(A) = e + w(B) \ge 0.$$

プランの構造に関する帰納法により、すべての `ret (seqv L R)` 葉に実在する中間線数 $m \ge 0$ が存在し、`case T₀ T₁` の両枝では型と入力線数 $n$ が一致するため中間線数 $m$ も必ず一致する。両枝を $(L_0, R_0)$ と $(L_1, R_1)$ に分解できれば、前段を `case L₀ L₁`、後段を `case R₀ R₁` として同じ制御線を前段の副出力から後段の入力へ渡せる。

この `split` が常に成功するため、**`assocL`・`assocR`・`expose` の出現位置には一切の制限がいらない**。たとえば `expose` が作るクロージャ `exposed`（$h_f$）は、引数 $v$ を受け取ると元の関数 $f$ を適用して得た $A \triangleleft F$ のプランを `split` し、一階である後段 $R$ を追加の入力なしで `read` して前段 $L$ の副出力へ接続する。

### 開項の `quote`/`read`・構文的 dilation・簡約パス

- **開項の扱い：** 自由変数は `Env.quote` によって $\mathcal{V}_A(a^+, a^-)$ へ変換される（関数変数には `formal A B` を用いる）。末尾では `read` が `Plan` を `n + A⁻ → A⁺ + e` の順方向命令列 `Circ` へ読み出す。
- **構文的 dilation（`Qif/Dilate.lean`）：** C モードの導出を $\Delta^\sharp, \vec{\alpha}: Q, \vec{\zeta}: (Q \multimap I) \vdash_Q M^\sharp : A^\sharp$ へ変換する。`meas` は `α = |1⟩` と `CX` で複製した補数をシンク $\zeta$ へ送り、古典 `if` は `await (mux ...)` の制御線を新たな $\zeta_D$ へ捨てて枝間の干渉を消す（両枝の環境数に差があれば `drain` で余った $\alpha$ をシンクへ流し、不足分を $|0\rangle$ で埋める）。グローバル定義は参照のたびに新鮮な位置ブロックへ展開されるが、`let` で束縛された変数は `qif` の両枝で同じ位置を共有する。
- **簡約パス（`Qif/Simplify.lean`）：** `--no-simplify` を付けない限り、ボトムアップに R1（`let h ◁ q = mux c t e in (h x ◁ q) ↦ mux c (t x) (e x)`）・R2（$\beta$ 簡約）・R3（対の $\beta$ 簡約）を `--budget` の範囲内で最大 8 周適用する。`examples/switch.qif` では簡約により負のカットポート数が 3 から 0 になるが、簡約なしでもコンパイル結果は同じ 8 qubit・18 ゲートのチャネルになる。

### 6 命令の決定的なスタック機械

コンパイラの規則は `eval`, `ap`, `bind`, `invoke`, `split`, `read` の 6 命令（`Cmd`）からなる継続渡しプログラム `Prog` として記述され、`State.step` が型付きスタック上で決定的に実行する（`Qif/Machine/{Rules,Stack}.lean`）。論理関係（`QifProof/Machine/Good.lean`）により、すべての型付き導出に対する停止性が証明されている。

---

## 5. 非有界な `while` と量子 SWAP クロック

反復回数が測定結果によって決まり上限のない `while` ループを、実行済み部分の逆実行（uncomputation）なしに量子的な重ね合わせの下で実行する構成（[`docs/while-progress.pdf`](while-progress.pdf), [`docs/while-progress.ja.md`](while-progress.ja.md)）を解説する。

### 構文規則とコスト次数付き表示的意味

`while` は C モードの規則として導入される（`Term.cwhile`）：

$$\frac{\Gamma ; x : X \vdash_C S : \mathsf{Bool} \otimes X \qquad X\text{ 一階型}}{\Gamma ; \varnothing \vdash_C \mathsf{while}(x.\, S) : X \multimap X}$$

状態型 $X$ は一階型であり（`Qif/While/Template.lean` の `slotShape X` により `I`, `Bool`, `Q`, `qreg k`, `⊗` からなるレジスタ同型な型に限られる）、本体 $S$ は状態変数 $x$ と閉じたグローバル定義 $\Gamma$ 以外を参照できない。

ステップの `false`（終了）と `true`（継続）に対応する CP 写像を $B, D$ とすると、表示的意味は最小不動点

$$W = \mu L.\,(B + L \circ D) = \sum_{r \ge 0} B \circ D^r$$

である。さらにラウンドごとの実行と対応づけるため、終了する回を含めてループ本体を 1 回呼ぶごとにコストを 1 増やす形式変数 $u$ を導入すると、次数付きの方程式

$$W(u) = u\,B(u) + u\,W(u)\,D(u), \qquad W_0 = 0, \qquad W_{k+1} = B_k + \sum_{i+j=k} W_i \circ D_j$$

が得られる。ループを含まない終了のコストは $0$、1 回で終了する単一ループのコストは $1$、二つのループが直列に走って即終了するコストは $2$ となる。

### テンプレート・論理的な呼び出し・待機位置

`Qif/While/Template.lean` はループを含むプログラムを有限のルートテンプレートと各ループの 1 ステップテンプレートへ変換する。
1. `Term.renum` が最外層の `cwhile` に出現順（1, 2, ...）のスロット番号を振る。`let f = F in ...` で 1 度束縛したループは、`qif` の両枝で使われても**一つの論理的な呼び出し**になる。
2. 各ループ `while (x : X) => S` から 1 ステップ版 `stepTerm`：
   $$\lambda x.\ \mathsf{let}\ (b, y) = S[x]\ \mathsf{in}\ \mathsf{if}\ b\ \mathsf{then}\ \mathsf{next}(y)\ \mathsf{else}\ y$$
   を作り、`next` をスロット `0`、内部の入れ子ループを子スロット `1 … m` とおく。
3. ルートおよび各ステップを、スロットを不透明ゲート `Gate.call i |X♯|` とみなして有限コンパイラ＋平坦化へ通し、ループ状態が元のローカル位置へ戻るよう `homeFixup` を付ける。

展開（`Qif/While/Clock.lean`）では、次の二つの識別子を厳密に区別する。

| 識別子 | 割り当てる対象 | SWITCH の両枝で共有するか |
| --- | --- | --- |
| **論理的な呼び出し `addr`**（ルートからのスロット番号列 `[1]` 等） | 測定履歴を含む環境ブロック（`α` と `z`） | **共有する**（同じインスタンスは同じ記録先に書く） |
| **構文上の待機位置 `j ≥ 1`**（命令列 $L_r$ 上の出現番号） | 待機ビット $p_j$ | **位置ごとに別**（それぞれの `p_j` を持つ） |

### SWAP クロックとラウンドごとの実行

位置レジスタ $(p_0, p_1, \dots, p_J)$ は $|10\dots 0\rangle$ に初期化され（$p_0 = 1$ が実行中、$p_j = 1$ が位置 $j$ で待機中）、すべての命令が one-hot 性を保つ。ラウンド $r$ では、現在の展開命令列 $L_r$ を左から一度走査する（`Clock.sweep`）：

| $L_r$ の命令 | 生成されるゲート | 意図 |
| --- | --- | --- |
| 通常のデータゲート $G^g$（ガード $g$） | **`p₀ = 1 ∧ g`** の下で $G$ を実行 | 実行中の成分だけがゲートを進める |
| 待機命令 $\mathsf{wait}_j^g$（ガード $g$） | **`g` のみ**を制御にして $\mathrm{SWAP}(p_0, p_j)$ | **`p₀ = 1` を条件に付けない**。到着成分を待機させ、同時に前回の待機成分を実行位置 $p_0$ へ戻す |

待機命令に `p₀ = 1` を付けないことがこの方式の核心である。初回到着時は $p_0 \leftrightarrow p_j$ により振幅が $p_j$ へ退避し、待機中は他のゲートも別の待機位置の SWAP もその成分に触れない。次のラウンドで再びその $\mathsf{wait}_j^g$ を通過するとき、同じ SWAP によって振幅が $p_0$ へ復帰し、直後に挿入された 1 段分の本体を実行できる。待機位置の前後における実行中の振幅（ガード射影 $P_g$）は

$$a_{\mathrm{out}}(r) = (I - P_g)\,a_{\mathrm{in}}(r) + P_g\,a_{\mathrm{in}}(r - 1), \qquad a_{\mathrm{in}}(-1) = 0$$

を満たす。

各ラウンドの末尾では **$p_0$ だけ**を測る（`halt_r = measure p[0]`）。
- `1` なら終了：データ出力を取り出し、位置・環境レジスタを捨てる。
- `0` なら継続：待機状態をそのまま保持したまま、各フロンティア $\mathsf{wait}_j^g\{a\}$ の直後にガード $g$ 付きの本体を 1 段だけ挿入して $L_{r+1}$ を作り（必要な新規環境ブロック `α` のみ $|1\rangle$ に初期化）、次のラウンドへ進む。

### `examples/while_switch.qif` の干渉確認

`lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"` を実行すると、ラウンド $1 \dots 8$ の終了確率は $2^{-r}$（累積 $255/256$）、制御出力が $|+\rangle$ かつラウンド $r$ までに終了する累積確率は：
- ラウンド 1–2：$1/2$
- ラウンド 3–4：$5/8$
- ラウンド 5–6：$21/32$
- ラウンド 7–8：$85/128$

となり、終了した条件付き確率 $P(+ \mid \text{halted by round } 8) = \frac{85/128}{255/256} = 2/3$ が厳密に得られる。`--measure-sites` を付けてラウンド 0 後に待機位置を測定すると、この累積確率は $255/512$、条件付き確率は $1/2$ へ落ちる。

---

## 6. スモールステップ操作的意味論（推論規則）

Qif の実行モデルの各階層は、Lean 4 で形式化された明示的なスモールステップ操作的意味論によって定義されている。完全な BNF 文法・箱組の推論規則図・量子 SWITCH の具体的な簡約トレース・公理監査の対応表をまとめた論文形式の仕様は [Operational Semantics Paper (PDF)](operational-semantics.pdf)（[LaTeX ソース](operational-semantics.tex)）を参照。

### 6.1 ソース水準の量子古典スモールステップ SOS（`Qif/OpSem/QuantumClassical.lean`）

閉じた C モードのプログラムは、ヒープサイズ $n \in \mathbb{N}$、$n$ 本の qubit 上の密度行列 $\rho \in \mathcal{M}_{2^n \times 2^n}(K)$、および de Bruijn 変数 $x_k$ とヒープワイヤポインタ $q < n$ を持つ実行時項 $M$ からなる状態 $\langle n, \rho, M \rangle$ の上で簡約される。

```text
M, N ::= x_k | q | () | tt | ff | ket(b) | (M ⊗ N) | λA. M | M N
       | let () = M in N | let (x ⊗ y) = M in N | if C then M₁ else M₂
       | meas M | while (x : X). S | gate(k, c)
V, W ::= q | () | b | (V ⊗ W) | λA. M | while (x : X). S | gate(k, c)
E[·] ::= [·] | E N | V E | (E ⊗ N) | (V ⊗ E) | let () = E in N
       | let (x ⊗ y) = E in N | if E then M₁ else M₂ | meas E
```

遷移 $\langle n, \rho, M \rangle \xrightarrow{\ell} \langle n', \rho', M' \rangle$ にはループ費用ラベル $\ell \in \{\bullet, \mathsf{loop}, \mathsf{meas}(b)\}$（`QCLabel`）が付き、`while` 展開時のみ $\mathsf{loop}$ となる。

$$\frac{\mathsf{IsVal}\;V}{\langle n, \rho, E[(\lambda A.\,M)\,V] \rangle \xrightarrow{\bullet} \langle n, \rho, E[M[V/0]] \rangle} \;(\textsc{E-App}\beta) \qquad \frac{}{\langle n, \rho, E[\mathsf{let}\;() = ()\;\mathsf{in}\;N] \rangle \xrightarrow{\bullet} \langle n, \rho, E[N] \rangle} \;(\textsc{E-LetUnit})$$

$$\frac{\mathsf{IsVal}\;V_1 \quad \mathsf{IsVal}\;V_2}{\langle n, \rho, E[\mathsf{let}\;(x \otimes y) = (V_1 \otimes V_2)\;\mathsf{in}\;N] \rangle \xrightarrow{\bullet} \langle n, \rho, E[N[V_1/0, V_2/1]] \rangle} \;(\textsc{E-LetPair})$$

$$\frac{}{\langle n, \rho, E[\mathsf{if}\;\mathsf{tt}\;\mathsf{then}\;M_1\;\mathsf{else}\;M_2] \rangle \xrightarrow{\bullet} \langle n, \rho, E[M_1] \rangle} \;(\textsc{E-IfTrue}) \qquad \frac{}{\langle n, \rho, E[\mathsf{if}\;\mathsf{ff}\;\mathsf{then}\;M_1\;\mathsf{else}\;M_2] \rangle \xrightarrow{\bullet} \langle n, \rho, E[M_2] \rangle} \;(\textsc{E-IfFalse})$$

$$\frac{\mathsf{IsVal}\;V}{\langle n, \rho, E[\mathsf{while}(x:X.\,S)\,V] \rangle \xrightarrow{\mathsf{loop}} \langle n, \rho, E[\mathsf{let}\;(b \otimes y) = S[V/0]\;\mathsf{in}\;\mathsf{if}\;b\;\mathsf{then}\;(\mathsf{while}(x:X.\,S)\,y)\;\mathsf{else}\;y] \rangle} \;(\textsc{E-While})$$

$$\frac{}{\langle n, \rho, E[\mathsf{ket}(b)] \rangle \xrightarrow{\bullet} \langle n+1, \rho \otimes |b\rangle\langle b|, E[n] \rangle} \;(\textsc{E-Ket})$$

$$\frac{\mathsf{wireList?}\;V = \mathsf{some}\;\vec{q} \quad |\vec{q}| = k \quad \mathsf{ValidWires}(n, \vec{q}) \quad \widehat{U}_{\vec{q}} = \mathsf{liftOnWires}(n, \vec{q}, \llbracket c \rrbracket)}{\langle n, \rho, E[\mathsf{gate}(k, c)\,V] \rangle \xrightarrow{\bullet} \langle n, \widehat{U}_{\vec{q}}\,\rho\,\widehat{U}_{\vec{q}}^\dagger, E[V] \rangle} \;(\textsc{E-Gate})$$

$$\frac{q < n \quad b \in \{\mathsf{ff}, \mathsf{tt}\}}{\langle n, \rho, E[\mathsf{meas}\;q] \rangle \xrightarrow{\mathsf{meas}(b)} \langle n, \Pi_{q=b}\,\rho\,\Pi_{q=b}^\dagger, E[b] \rangle} \;(\textsc{E-Meas}_b)$$

`QifProof/OpSem/QuantumClassical.lean` で証明済みの定理：`qc_subject_reduction`（線形ワイヤと型の保存）、`qc_decompose_exists`・`qc_decompose_unique`（評価文脈への一意分解）、`qcStep_deterministic`・`qc_progress`（測定時のトレース保存 $\operatorname{Tr}(\rho_0) + \operatorname{Tr}(\rho_1) = \operatorname{Tr}(\rho)$ を含む進行性）、`qc_graded_adequacy`、および `qc_online_clock_adequacy`。

### 6.2 制御付き文脈によるコヒーレント SOS（`Qif/OpSem/ControlledTerm.lean`）

QC-QC の arXiv 論文における `QifUnitary` 操作的意味論を $\lambda_{\mathrm{qif}}$ の高階構成子へ拡張した体系であり、固定された $N$ 本のレジスタ qubit（`Fin N`）と $S$ 本の物理シンク（`Fin S`）上で項 `CTerm N S` を簡約する。制御付き評価文脈 $\mathcal{E}_c[\cdot]$ は $\lambda$ の内部には入らず、包囲する `qif` の分岐条件リスト $c \in \mathsf{List}(\mathrm{Fin}\;N \times \mathsf{Bool})$ を保持する。

```text
M, N ::= x_k | q | () | (M₁ ⊗ M₂) | (M₁ ◁ M₂) | λA. M | M₁ M₂
       | let () = M₁ in M₂ | let (x ⊗ y) = M₁ in M₂ | let (x ◁ y) = M in (K₁ ◁ K₂)
       | await M | assocL M | assocR M | interch M
       | qif C then M₁ else M₀ | (ζ := M₁); M₂ | gate(k, c)
V, W ::= q | () | (V₁ ⊗ V₂) | (V₁ ◁ V₂) | λA. M | gate(k, c)
G    ::= q | () | (G₁ ⊗ G₂) | (G₁ ◁ G₂)              （基底値; 値形式は (ζ⃗ := q⃗); V）
c    ::= [] | (q, 1) :: c | (q, 0) :: c
E_[] ::= [·]   E_c ::= F[E_c]   E_{(q,1)::c} ::= qif q then E_c else M₀   E_{(q,0)::c} ::= qif q then M₁ else E_c
```

各局所規則 $\longrightarrow_c$ は任意の制御付き文脈 $\mathcal{E}_c[\cdot]$ の下で持ち上げられる。

$$\frac{\langle R, |\psi\rangle \rangle \longrightarrow_c \langle R', |\psi'\rangle \rangle}{\langle \mathcal{E}_c[R], |\psi\rangle \rangle \longrightarrow \langle \mathcal{E}_c[R'], |\psi'\rangle \rangle} \;(\textsc{C-Ctx}) \qquad \frac{\mathsf{IsCVal}\;V}{\langle (\lambda A.\,M)\,V, |\psi\rangle \rangle \longrightarrow_c \langle M[V/0], |\psi\rangle \rangle} \;(\textsc{C-App}\beta)$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2}{\langle \mathsf{let}\;(x \triangleleft y) = (V_1 \triangleleft V_2)\;\mathsf{in}\;(K_1 \triangleleft K_2), |\psi\rangle \rangle \longrightarrow_c \langle (K_1[V_1/0] \triangleleft K_2[V_2/0]), |\psi\rangle \rangle} \;(\textsc{C-LetSeq})$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2}{\langle \mathsf{await}\;(V_1 \triangleleft V_2), |\psi\rangle \rangle \longrightarrow_c \langle (V_1 \otimes V_2), |\psi\rangle \rangle} \;(\textsc{C-Await})$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2, V_3}{\langle \mathsf{assocL}\;((V_1 \triangleleft V_2) \triangleleft V_3), |\psi\rangle \rangle \longrightarrow_c \langle (V_1 \triangleleft (V_2 \triangleleft V_3)), |\psi\rangle \rangle} \;(\textsc{C-AssocL})$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2, V_3}{\langle \mathsf{assocR}\;(V_1 \triangleleft (V_2 \triangleleft V_3)), |\psi\rangle \rangle \longrightarrow_c \langle ((V_1 \triangleleft V_2) \triangleleft V_3), |\psi\rangle \rangle} \;(\textsc{C-AssocR})$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2, V_3, V_4}{\langle \mathsf{interch}\;((V_1 \triangleleft V_2) \otimes (V_3 \triangleleft V_4)), |\psi\rangle \rangle \longrightarrow_c \langle ((V_1 \otimes V_3) \triangleleft (V_2 \otimes V_4)), |\psi\rangle \rangle} \;(\textsc{C-Interch})$$

$$\frac{K_1 \neq x_0}{\langle \mathsf{let}\;(x \triangleleft y) = (\mathsf{qif}\;q\;\mathsf{then}\;M_1\;\mathsf{else}\;M_0)\;\mathsf{in}\;(K_1 \triangleleft K_2), |\psi\rangle \rangle \longrightarrow_c \langle \mathsf{let}\;(x' \triangleleft y) = (\mathsf{qif}\;q\;\mathsf{then}\;K_1[M_1/0]\;\mathsf{else}\;K_1[M_0/0])\;\mathsf{in}\;(x' \triangleleft K_2), |\psi\rangle \rangle} \;(\textsc{C-LetSeqQif})$$

$$\frac{F \in \mathsf{UnaryFrame}}{\langle F[(\zeta \coloneqq q);\,M], |\psi\rangle \rangle \longrightarrow_c \langle (\zeta \coloneqq q);\,F[M], |\psi\rangle \rangle} \;(\textsc{C-SinkLift}) \qquad \frac{\zeta_2 < \zeta_1}{\langle (\zeta_1 \coloneqq q_1);\,(\zeta_2 \coloneqq q_2);\,M, |\psi\rangle \rangle \longrightarrow_c \langle (\zeta_2 \coloneqq q_2);\,(\zeta_1 \coloneqq q_1);\,M, |\psi\rangle \rangle} \;(\textsc{C-SinkSwap})$$

$$\frac{\mathsf{wires}(V) = \vec{q} \quad |\vec{q}| = k \quad \vec{q}\text{ 相異なる} \quad \mathrm{dom}(c) \cap \vec{q} = \emptyset}{\langle \mathsf{gate}(k, \gamma)\,V, |\psi\rangle \rangle \longrightarrow_c \langle V, (C_c\llbracket \gamma \rrbracket_{\vec{q}})|\psi\rangle \rangle} \;(\textsc{C-Gate})$$

$$\frac{M_i = (\vec{\zeta} \coloneqq \vec{a}_i);\,G_i \quad \vec{\zeta}\text{ 昇順} \quad \mathsf{sameGroundShape}(G_1, G_0) \quad \vec{w}_i = \vec{a}_i \mathbin{+\!+} \mathrm{wires}(G_i) \quad \vec{w}_0\text{ 相異なる} \quad \vec{w}_1 \equiv \vec{w}_0 \quad q \notin \vec{w}_0 \quad \mathrm{dom}(c) \cap \vec{w}_0 = \emptyset}{\langle \mathsf{qif}\;q\;\mathsf{then}\;M_1\;\mathsf{else}\;M_0, |\psi\rangle \rangle \longrightarrow_c \langle (\vec{\zeta} \coloneqq \vec{a}_0);\,(G_0 \triangleleft q), (C_{c, q=1}\lceil\sigma\rceil)|\psi\rangle \rangle} \;(\textsc{C-QifMerge})$$

`QifProof/OpSem/ControlledTerm.lean` で証明済みの定理：`ctrlStep_preserves_typing`、`ctrlStep_sound`、`ctrlStar_sound`、`stepCtrlTerm?_sound`、`runCtrlTerm_star`、および高階量子 SWITCH における一致定理（`switchOpSem_reaches_nf`、`switchOpSem_choi_eq`、$P(+) = 3/4$ を与える `switchOpSem_plus_eq`、`switchOpSem_agrees_with_compileQ`）。

### 6.3 1 階（`Type 0`）副出力 CEK 抽象機械（`Qif/Machine/CEK.lean`）

`Qif/Machine/CEK.lean` は、ホスト関数をフレームに持つ `Stack : Type 1` を完全に非関数化（defunctionalize）し、不変条件 $n - e = w(A)$ を満たす副出力値 $\mathcal{V}_A(n,e)$ と計算プラン $\mathcal{T}_A(n,e)$ を操作する 1 階（`Type 0`）の CEK 機械を与える。

```text
v ∈ V_A(n,e) ::= unit | bitw | wire_k | ⟨v₁, v₂⟩ | ⟨L | R⟩ | lam(t, ρ) | prim(g) | castv(a, b) | exposed_{h_F}(f) | formal_{A,B}
T ∈ T_A(n,e) ::= ret(v) | pre(P, T) | post(T, P) | keep_k(T) | case(T₀, T₁)
c            ::= eval(t, ρ) | ap(f, v) | bind(T, κ) | invoke(κ, v) | split(T) | read(T)
s            ::= ⟨c | K⟩ | ret(a) | K       (K ::= ε | f :: K, 58 種の 1 階 CEKFrame)
```

全 118 規則からなる遷移関係 `CEKStep` の主要な推論規則：

$$\frac{x = \mathsf{Env.split}\;s\;\rho}{\langle \mathsf{eval}(f\,a, \rho) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \langle \mathsf{eval}(f, x.\rho_1) \mid \mathsf{appEvalArg}(x, a) :: K \rangle} \;(\textsc{CEK-EvalApp})$$

$$\frac{}{\langle \mathsf{ap}(\mathsf{exposed}_{h_F}(f), v) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \langle \mathsf{ap}(f, v) \mid \mathsf{apExposedSplit}(h_F, f, v) :: K \rangle} \;(\textsc{CEK-ApExposed})$$

$$\frac{}{\langle \mathsf{invoke}(\mathsf{expose}_{h_F}, v) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \mathsf{ret}(\mathsf{ret}(\mathsf{exposeVal}(h_F, v))) \mid K} \;(\textsc{CEK-InvokeExpose})$$

$$\frac{}{\langle \mathsf{split}(\mathsf{case}(T_0, T_1)) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \langle \mathsf{split}(T_0) \mid \mathsf{splitCaseL}(T_1) :: K \rangle} \;(\textsc{CEK-SplitCase})$$

$$\frac{}{\mathsf{ret}(L_1, R_1) \mid \mathsf{splitCaseR}(L_0, R_0) :: K \longrightarrow_{\mathrm{CEK}} \mathsf{ret}(\mathsf{case}(L_0, L_1), \mathsf{case}(R_0, R_1)) \mid K} \;(\textsc{CEK-RetSplitCaseR})$$

$$\frac{}{\langle \mathsf{read}(\mathsf{ret}(f)) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \langle \mathsf{ap}(f, \mathsf{quote}_A) \mid \mathsf{readArrowRead}(f) :: K \rangle} \;(\textsc{CEK-ReadArrow}) \qquad \frac{}{\mathsf{ret}(T) \mid \mathsf{rootRead} :: K \longrightarrow_{\mathrm{CEK}} \langle \mathsf{read}(T) \mid K \rangle} \;(\textsc{CEK-RetRootRead})$$

`QifProof/Machine/CEK.lean` で証明済みの定理：`step_eq_some_iff`、`cekStep_deterministic`、`cek_progress`、`cmd_runs_to_cek`、`cek_reaches_normalize`、および `compileQ` / `denoteQ` との厳密一致を与える `cek_terminates_and_agrees`。

### 6.4 構文的オンライン SWAP クロック遷移系（`Qif/OpSem/WhileClock.lean`）

オンライン SWAP クロックの遷移系は、コンパイル済みループ列 `W : WProgram` と遅延展開された命令列 `ClockList` の上で直接動作する。

```text
ι   ::= gate(G^g) | wait_j^g {f?}     (j ≥ 1, f? : Option Frontier)
φ   ::= scan(pc, ρ) | test(ρ) | extend(ρ₀)
S   ::= ⟨r, L, φ⟩ | done(ρ_out)       (ρ ∈ M(posPorts L.nSites ++ qubits L.nQ))
```

`OnlineStep`（`QifProof/OpSem/WhileClock.lean`）の 6 つの推論規則：

$$\frac{U = \mathsf{onlineGateMat}(K, L, G^g)}{\langle r, L, \mathsf{scan}(\mathsf{gate}(G^g) :: pc, \rho) \rangle \xrightarrow{\bullet} \langle r, L, \mathsf{scan}(pc, U\rho U^\dagger) \rangle} \;(\textsc{Clk-Gate})$$

$$\frac{1 \le j \le L.\mathsf{nSites} \quad W_j^g = \mathsf{onlineWaitMat}(K, L, j, g)}{\langle r, L, \mathsf{scan}(\mathsf{wait}_j^g\{f?\} :: pc, \rho) \rangle \xrightarrow{\bullet} \langle r, L, \mathsf{scan}(pc, W_j^g \rho (W_j^g)^\dagger) \rangle} \;(\textsc{Clk-Wait})$$

$$\frac{}{\langle r, L, \mathsf{scan}([], \rho) \rangle \xrightarrow{\bullet} \langle r, L, \mathsf{test}(\rho) \rangle} \;(\textsc{Clk-ScanEnd}) \qquad \frac{W.\mathsf{root}.n_Q \le L.n_Q}{\langle r, L, \mathsf{test}(\rho) \rangle \xrightarrow{\mathsf{meas}(\mathsf{true})} \mathsf{done}(\mathsf{haltExtract}(W, L, \rho))} \;(\textsc{Clk-TestHalt})$$

$$\frac{}{\langle r, L, \mathsf{test}(\rho) \rangle \xrightarrow{\mathsf{meas}(\mathsf{false})} \langle r, L, \mathsf{extend}(\mathsf{contProject}(L, \rho)) \rangle} \;(\textsc{Clk-TestCont})$$

$$\frac{L' = \mathsf{extend}(W, L) \quad \rho' = \mathsf{embedFresh}(W, L, \rho_0)}{\langle r, L, \mathsf{extend}(\rho_0) \rangle \xrightarrow{\bullet} \langle r + 1, L', \mathsf{scan}(L'.\mathsf{instrs}, \rho') \rangle} \;(\textsc{Clk-Extend})$$

`QifProof/OpSem/WhileClock.lean` で証明済みの定理：`onlineInit_wf`、`online_deterministic`、`onlineStep_preserves_wf`、`online_round_reaches_test`、`online_progress`（$\operatorname{Tr}(\rho_{\mathrm{halt}}) = 0$ の場合を含めて無条件に成立）、および `online_unfold_reachable`。

---

## 7. CLI リファレンス（`qifc`）・OpenQASM・回路図・厳密シミュレーション

### コマンドラインオプション（`Cli.lean`）

```text
qifc [--dialect new|qcqc|lics] [--no-simplify] [--budget N]
     [--emit ir|flat|qasm3|qasm2|viz|svg|stats|sim] [--input SPEC] [--width N] [--out FILE]
     [--rounds R] [--measure-sites]
     (FILE.qif | --example switch)
```

| オプション | 説明 |
| --- | --- |
| `--dialect D` | `new`, `qcqc`, `lics`。ファイル内の `#dialect` 指定より優先される（既定値 `new`）。 |
| `--no-simplify` | 簡約パス（`simplify`）を無効にする。 |
| `--budget N` | `simplify` の書き換えサイズ上限（既定値 `4096`）。 |
| `--emit TARGET` | 出力形式：`qasm3`（既定値）, `qasm2`, `flat`, `viz`, `svg`, `stats`, `ir`, `sim`。 |
| `--input SPEC` | `--emit sim` 用。`prog` 入力 qubit 順に `0`, `1`, `+`, `-`（または `−`）を並べる（例：`"+0"`）、あるいはレジスタ全体の基底番号 `#k`。`while` の既定値は `#0`。有限プログラムで省略すると Choi 行列を出力する。 |
| `--measure-sites` | `while` の `--emit sim` 用。ラウンド 0 後に位置レジスタ全体を測定する破壊実験を行う。 |
| `--rounds R` | `while` プログラムの展開ラウンド数 $0 \dots R$（既定値 `4`）。 |
| `--width N` | `--emit viz` の 1 行最大文字数（既定値 `100`）。 |
| `--out FILE` | 標準出力ではなく `FILE` へ書き出す。 |
| `--example switch` | 内蔵の `examples/switch.qif` をコンパイルする。 |

### ワイヤの役割と OpenQASM 出力

有限コンパイル後の物理レジスタ `q` は次の順序で配置される（`Qif/Qasm.lean`）：
- **入力：** `Γ♯⁺ ++ α₁ … α_nIn ++ a♯⁻ ++ z₀ … z_{p-1}`
- **出力：** `Γ♯⁻ ++ ζ₁ … ζ_nOut ++ a♯⁺`

各ワイヤは以下の 4 種類のいずれかの役割を持つ。
1. **`prog`**：プログラム入出力ポート（`main` の引数にはソース上の仮引数名が付き、返り値は `ret` または `ret.0, ret.1, …` となる）。複数 qubit はビッグエンディアン。
2. **`alpha`**：$|1\rangle$ に初期化される環境入力（`reset; x`）。
3. **`zeta`**：末尾で破棄（部分トレース）される環境シンク。測定や検査は行わない。
4. **`zero`**：`inj` や Q モードのケットにより要求され、$|0\rangle$ に初期化されて回路内で消費される準備 qubit `z₀, z₁, …`。クリーンに戻すべき作業レジスタは存在しない。

OpenQASM 3.0（`--emit qasm3`）は `let prog_in_*` / `let prog_out_*` エイリアスを宣言し、`ctrl @` / `negctrl @` 修飾子で多制御ゲートを出力する。`while` プログラムでは `qubit[J+1] p;` と `qubit[nQ] q;` を宣言し、`p[0]` を $|1\rangle$ に準備して `if (halted == 0) { ... }` の中で各ラウンドを実行し、末尾で `halt_r = measure p[0];` を行う。

OpenQASM 2.0（`--emit qasm2`）は制御付きゲートを `qelib1.inc` の標準ゲート（`cx`, `cy`, `cz`, `ch`, `ccx`, `cu1`, `ry` 等、3 重制御 X には必要時のみ `anc[0]` を 1 本使用）へ厳密分解する。`while` を含むプログラムは途中測定と古典分岐が必要なため `qasm3` のみ対応している。

### 回路図（`--emit viz` / `--emit svg`）

`viz`（Unicode テキスト図）と `svg`（色分けと凡例付きの独立 SVG 画像）はいずれも、左端に入力側の役割、右端に出力側の役割を並べて描く。
- `●`：$|1\rangle$ 制御、`○`：$|0\rangle$ 制御
- `⊕`：制御 $X$ の標的（無制御 $X$ は `[X]`）
- `[H] [Y] [Z] [S] [S†] [T] [T†]`：1 qubit ゲート
- `×`：SWAP の両端
- `while` プログラムでは上段に位置ビット `p0 … pJ` を配置し、ラウンドごとのパネルとして待機 SWAP とラウンド末の `p[0]` 測定を描画する。

### $\mathbb{Q}(\zeta_8)$ による厳密シミュレーション

有限シミュレータ（`Qif/Sim.lean`, `Qif/Simulate.lean`）およびクロック付きシミュレータ（`Qif/While/Sim.lean`）は、円分体

$$\mathbb{Q}(\zeta_8) = \mathbb{Q}(\sqrt{2}, i) = \{a + b\omega + c\omega^2 + d\omega^3 \mid a, b, c, d \in \mathbb{Q}\}, \qquad \omega = e^{i\pi/4},\ \omega^4 = -1$$

上の疎ベクトルで計算を行う。$\sqrt{2} = \omega - \omega^3,\ i = \omega^2$ により Clifford+T ゲート（`X, Y, Z, H, S, Sdg, T, Tdg, CX, CZ, SWAP, CCX`）はすべて厳密に表現され、丸め誤差は一切入らない。出力レポートでは $\mathbb{Q}(\sqrt{2})$ / $\mathbb{Q}(\sqrt{2}, i)$ の厳密値と 6 桁小数の双方を表示する。

---

## 8. 形式検証ガイド（`QifProof`）

コンパイラ・操作的意味論・シミュレータの正しさはすべて `QifProof/` 内で Lean 4 の定理として証明されている。

### モジュール構成

| ディレクトリ | 内容 |
| --- | --- |
| `QifProof/Algebra/`, `QifProof/Linear/` | `QOmega` の環・非負性、有限次元行列 `Mat K xs ys`、ユニタリ性・直和・ブロック置換 |
| `QifProof/Circuit/` | ゲート行列、`Circuit` の合成的意味、`muxGate` の位相保存、平坦化 `lower` の正しさ（`lower_denote_eq`, `lower_run`） |
| `QifProof/Semantics/` | 純粋項の表示的意味（`Pure.lean`）、割当代数（`Asn.lean`）、CPM 意味論（`CPM.lean`）、dilation の adequacy（`cpm_eq_dilate`）、`simplify` の健全性（`sem_simplify`） |
| `QifProof/Machine/` | 証人テンソル（`Witness.lean`）、命令仕様（`Spec.lean`）、各規則の健全性（`SoundEval`, `SoundAp`, `SoundPlan`, `SoundInvoke`）、論理関係による停止性（`Good.lean`）、スモールステップ決定性（`Exec.lean`）、1 階 CEK 機械の正しさ（`CEK.lean`）、準備変数と配置の接続（`PrepSem`, `Bridge`, `LowerOk`）、主定理群（`Root.lean`）、順方向ゲート由来保証（`DaggerFree.lean`） |
| `QifProof/OpSem/` | ソース量子古典 SOS（`QuantumClassical.lean`）、制御付き文脈によるコヒーレント SOS（`ControlledTerm.lean`）、構文的オンライン SWAP クロック（`WhileClock.lean`） |
| `QifProof/While/` | 次数付きループ不動点（`GradedLoop.lean`）、SWAP クロック代数（`Clock.lean`）、展開保存と最早到達（`Unfold.lean`）、操作機械と progress（`Progress.lean`）、marked dilation と一階ループ鎖の adequacy（`Adequacy.lean`）、実装への橋渡し（`Bridge.lean`） |
| `QifProof/Test/` | カーネル検査済みテスト（`Switch`, `SwitchAdequacy`, `Lower`, `Regression`, `SeqProgress`, `Frontend`, `While`, `WhileClock`） |

### 主な証明済み定理と証明範囲

**有限プログラム（`QifProof/Machine/Root.lean`, `DaggerFree.lean`）：**
- **停止性と決定性：** すべての型付き Q 項に対し十分なステップ上限で `compileQ` が必ず成功すること（`compileQ_total`）、結果が上限に依らず一意であること（`compileQ_unique`, `State.step_deterministic`）、および 1 階 CEK 機械が同一の回路へ停止すること（`cekStep_deterministic`, `cek_progress`, `cek_terminates_and_agrees`）。
- **無条件の意味保存：** 任意のゲート解釈 `[GateInterp K]` に対し、準備 qubit を $|0\rangle$ に入れたコンパイル済み回路が $\llbracket t \rrbracket_Q$ と一致すること（`compileQ_sem`, `compileQ_denote`）。高階開項や任意の `assocR`・`expose` を制限なく含む。
- **随伴不使用（ゲート由来）：** 出力回路に含まれるすべてのゲート記号が元の Q 項（または dilation・簡約後の項）に由来すること（`compileQ_gates`, `pipeline_gates`）。
- **CPM adequacy：** すべての C モード項に対し、$\alpha$ を $|1\rangle$、$z$ を $|0\rangle$ とし $\zeta$ をトレースアウトした出力が $\llbracket M \rrbracket_{\mathrm{CPM}}$ に一致すること（`pipeline_adequate`, `pipeline_lower_adequate`）。
- **シミュレータの正しさ：** 疎ベクトル計算が回路の行列表現と一致すること（`Sim.run_spec`, `Sim.apply_eq_denote`）。

**操作的意味論（`QifProof/OpSem/`）：**
- **ソース量子古典 SOS（`QuantumClassical.lean`）：** `qc_subject_reduction`, `qc_decompose_exists`, `qc_decompose_unique`, `qcStep_deterministic`, `qc_progress`, `qc_graded_adequacy`, `qc_online_clock_adequacy`。
- **制御付き文脈 SOS（`ControlledTerm.lean`）：** `ctrlStep_preserves_typing`, `ctrlStep_sound`, `ctrlStar_sound`, `stepCtrlTerm?_sound`, `runCtrlTerm_star`, `switchOpSem_reaches_nf`, `switchOpSem_choi_eq`, `switchOpSem_plus_eq`, `switchOpSem_agrees_with_compileQ`。
- **オンライン SWAP クロック（`WhileClock.lean`）：** `onlineInit_wf`, `online_deterministic`, `onlineStep_preserves_wf`, `online_round_reaches_test`, `online_progress`, `online_unfold_reachable`。

**`while` プログラム（`QifProof/While/`）：**
- **次数付き不動点とトレース：** `whileLoop_fixpoint`, `whileLoop_unique`, `telescoping_eq`, `telescoping_le`。
- **SWAP クロックと展開：** `ctrlGate_unitary`, `waitGate_unitary`, `ClockInstr.applyList_preserves_oneHot`, `ClockInstr.swapClock_recurrence`, `ClockInstr.roundReturned_eq_transferPoly`, `earliest_arrival`, `unfolding_preservation`。
- **Progress と adequacy：** 終了確率が 0 のラウンドを含めた操作的な progress（`measurement_completeness`, `while_operational_progress`, `zero_halting_still_progresses`）、marked dilation 補題（`marked_dilation_channel`）、一階定ステップループ鎖に対する段階的 adequacy と Löwner 順序上の最小不動点特性（`returnLe_eq_gradedSum`, `returnInf_leastFixpoint`）、および実行コンパイラとの接続（`unfold_sites_nodup`, `unfoldToClockInstrs_marked_dilation`, `compileStep_pipeline`, `compileWhile_root_pipeline`）。
- **形式化の範囲について：** Lean 上での段階的 adequacy $\operatorname{Return}_{\le n}(M) = \sum_{k=0}^n C_{M,k}$ は一階の定ステップループ鎖について証明されており（`Adequacy.lean`）、4 つのベンチマーク（`WhileClock.lean`）と表面言語からの一気通貫テスト（`Test/While.lean`）はカーネル検査済みである。高階な入れ子一般に対する adequacy 定理の完全な証明は [`docs/while-progress.pdf`](while-progress.pdf) に与えられている。

### 公理監査（`QifProof/Audit.lean`）

すべての主定理およびカーネル検査済みベンチマークは `QifProof/Audit.lean` にて `#guard_msgs` 付き `#print axioms` で監視されている。使用している公理は Lean 標準の `propext`, `Classical.choice`, `Quot.sound` のみであり、`sorryAx` や独自公理・`native_decide`（`Lean.ofReduceBool`）が混入すると `lake build` の段階で即座にエラーになる。
