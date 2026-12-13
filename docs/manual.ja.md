# Qif マニュアル

*高階量子制御・測定・非有界 `while` のための随伴なし検証済みコンパイラ（Lean 4 実装）*

英語版: [English Manual (manual.md)](manual.md) ·
リポジトリ概要: [README](../README.md) ·
設計の背景: [設計ノート](qcqc-qif-design.md)、[アーキテクチャ計画](architecture-plan.md) ·
研究ノート: [副出力による有限カット除去（LaTeX）](seq-progress.tex)、[高階制御下の測定付き `while`（LaTeX）](while-progress.tex)

---

## 目次

1. [理論と動機](#1-理論と動機)
   1. [Qif とは](#11-qif-とは)
   2. [高階のコヒーレント制御：λ_qif](#12-高階のコヒーレント制御λ_qif)
   3. [測定と古典制御：QC-QC の arXiv 論文](#13-測定と古典制御qc-qc-の-arxiv-論文)
   4. [型、モード、符号付きポート、幅](#14-型モード符号付きポート幅)
   5. [有限量子 SWITCH：3/4 対 1/2](#15-有限量子-switch34-対-12)
   6. [なぜ随伴なしなのか：逆計算に代わる副出力](#16-なぜ随伴なしなのか逆計算に代わる副出力)
   7. [コヒーレント制御下の非有界 `while`：2/3 対 1/2](#17-コヒーレント制御下の非有界-while23-対-12)
   8. [1 ページでまとめる形式検証の成果](#18-1-ページでまとめる形式検証の成果)
2. [インストールとクイックスタート](#2-インストールとクイックスタート)
3. [表層言語リファレンス](#3-表層言語リファレンス)
4. [随伴なしの有限抽象機械](#4-随伴なしの有限抽象機械)
5. [非有界 `while` と SWAP クロック操作的意味論](#5-非有界-while-と-swap-クロック操作的意味論)
6. [OpenQASM 3.0 合成・可視化・厳密シミュレータ](#6-openqasm-30-合成可視化厳密シミュレータ)
7. [形式証明ガイド](#7-形式証明ガイド)
8. [付録：用語集とファイル索引](#8-付録用語集とファイル索引)

**本マニュアルの読み方。** 第 1 章と第 2 章はすべての読者向けである。第 3 章は `.qif` プログラムを書くためのリファレンスである。第 4 章と第 5 章はコンパイラの内部動作（第 4 章は有限プログラム、第 5 章は `while` を含むプログラム）を解説する。第 6 章はコマンドラインツール `qifc` と各出力形式のリファレンスである。第 7 章は Lean 証明群の案内である。

**表記規約。** シェルコマンドはリポジトリのルートから実行する。`lake exe qifc ARGS` がコンパイラを起動する（本文では単に `qifc` と呼ぶ）。*代表例（representative）*と記したリストは出力の構造を示し、記載された数量（量子ビット数、ゲート数、SWAP 数、確率）はコンパイラが計算し Lean カーネル（`QifProof/Test/` および `QifProof/While/CheckWhileClock.lean`）で検査済みの厳密値である。本マニュアルのコマンド実行出力は、本リポジトリで `lake exe smoke` および `lake exe qifc` を実際に実行した結果をそのまま引用している。

---

## 1 理論と動機

### 1.1 Qif とは

Qif は、型付きで線形な小さい量子プログラミング言語から量子ビット回路へのコンパイラである。三つの研究の流れを一つにまとめている。

- **高階のコヒーレント制御**：Hirata と Tsukada による λ_qif 計算（[arXiv:2607.15926v1](https://arxiv.org/abs/2607.15926v1)、LICS 2026）。量子条件分岐 `qif` は*関数*を返してよい。したがってプログラムは、二つの異なる*過程*（たとえばチャネルを合成する二通りの順序）の重ね合わせを作り、後で適用できる。
- **測定と古典制御**：QC-QC の arXiv 論文 *A Physically-Realisable Quantum Programming Language with Quantum-Controlled Quantum Channels*。`meas`、型 `Bool`、古典 `if`、再利用可能な大域定義、および測定を含むプログラムを純粋なプログラムと環境線へ変換する*構文的 dilation* がここから来る。
- **非有界な測定付き反復**：本体が測定・入れ子ループ・高階コードを含んでよい C モードの `while` ループ。結果として得られるチャネルを `qif` の内部で*コヒーレントに*共有して使える。

コンパイラは Lean 4 で書かれ、通常の実行ファイル（`qifc`）として動作する。各パスは全域な Lean 関数であり、`QifProof/` の定理はまさにそれらの関数そのものについて証明されている。スカラーは円分体 ℚ(ζ₈) の厳密な元なので、シミュレーション結果もすべて厳密である。

システム全体を貫く設計判断が二つある。

1. **随伴（adjoint）を使わない。** コンパイルされた回路にはソースプログラムの前向きゲートしか現れない。逆回路は一切合成せず、閉包用アンシラも割り当てず、`|0⟩` に戻すべきワークレジスタも存在しない。高階カットの保留線は機械値の明示的な*副出力*（side outputs）として引き渡される（§1.6 および第 4 章）。
2. **どの枝にいるかを測定しない。** `while` プログラムはラウンドごとに実行される。制御器が測定するのは、プログラム全体が返却したかどうかを伝えるただ 1 ビット `p₀` だけである。コヒーレントな各枝がどこで待機しているかはコヒーレントなワンホット位置レジスタに保持され、SWAP ゲートのみで移動する（§1.7 および第 5 章）。

有限プログラムの代表例（本マニュアルを通して使う）は、二つの脱位相チャネルの**量子 SWITCH**（`examples/switch.qif`）である。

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

`Dz` は Z 基底で測定し結果を再準備する（完全 Z 脱位相）。`Dx` は X 基底での同じ操作である。`main` は制御 `c` と標的 `x` を受け取り、各チャネルのインスタンスを一つずつ束縛し、`embed { … }`（純粋な Q モードコード）の中で `qif` を使って制御が `|1⟩` なら `λy. g (f y)`、`|0⟩` なら `λy. f (g y)` を作る。結果は関数と制御の*保留中の*組 `h ◁ q` である。`h` を `x` に適用してから `|> await` すると組 `標的 ⊗ 制御` が取り出される。

`while` の代表例（`examples/while_switch.qif`）は、`Dz` と `Dx` を、ランダムな回数だけ反復するループ `F` と `Z` に置き換えたものである。

```text
def F : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then
      (true ⊗ X x)
    else
      (false ⊗ x)

def main : Q ⊗ Q ⊸ Q ⊗ Q = λ(c ⊗ x).
  let f = F in
  embed {
    let h ◁ q =
      qif c then (λy. f (Z y)) else (λy. Z (f y))
    in (h x ◁ q)
    |> await
  }
```

### 1.2 高階のコヒーレント制御：λ_qif

λ_qif は有限量子ビット系から型を構成する線形 λ 計算である。

$$
P ::= \mathsf{qreg}\;k \mid I \mid P \otimes P \mid P \triangleleft P \mid P \multimap P
\qquad (Q := \mathsf{qreg}\;1).
$$

- `qreg k` は `k` 量子ビットのレジスタ（`Q = qreg 1` が 1 量子ビット）、$I$ は自明な系である。
- $A \otimes B$ はテンソル積である。
- $A \triangleleft B$（「A が B より前」と読む、BV 論理の*逐次*結合子）は、左成分が右成分の因果的過去に依存する入力をまだ待っているかもしれない組である。その除去規則はこの順序を保つものに限られる。
- $A \multimap B$ は線形関数であり、引数をちょうど一回消費する。

量子条件分岐の型付け規則は一つだけである。

$$
\frac{\Delta_0\vdash_Q c:Q\qquad \Delta_1\vdash_Q t:P\qquad \Delta_1\vdash_Q e:P}
     {\Delta_0,\Delta_1\vdash_Q\mathsf{qif}(c,t,e):P\triangleleft Q}
$$

両枝は*同じ*線形文脈 $\Delta_1$ を共有する。一方の枝が使う資源は、もう一方の枝も使う。結果の型は $P \triangleleft Q$ であり、枝の値が先に来て、制御はその後ろにまだ付いている。$P$ が関数型であっても、結果は制御で添字付けられた二つの関数のコヒーレントな重ね合わせである。

残りの Q モード構文は構造的なものである。

| 構文 | 型 | 意味 |
|---|---|---|
| `await` | $A \triangleleft B \to A \otimes B$（$A$ は一階） | 左成分が通常の値になった逐次組を解放する |
| `expose` | $(X \multimap (A \triangleleft F)) \to (X \multimap A) \triangleleft F$（$F$ は一階） | 一階の末尾を関数の外へ出す |
| `assocL` | $(A \triangleleft B) \triangleleft C \to A \triangleleft (B \triangleleft C)$ | 右結合形への付け替え |
| `assocR` | $A \triangleleft (B \triangleleft C) \to (A \triangleleft B) \triangleleft C$ | 左結合形への付け替え |
| `interch` | $(A \triangleleft C) \otimes (B \triangleleft D) \to (A \otimes B) \triangleleft (C \otimes D)$ | BV の交換（medial）律 |
| `let h ◁ q = M in (N₁ ◁ N₂)` | $M : A \triangleleft B$ から | `h` は `N₁` でのみ、`q` は `N₂` でのみ使える |
| ゲート、`inj n N`、キャスト | | ユニタリゲート、ゼロ拡張 `qreg n ⊸ qreg N`、$I \otimes A \cong A$ などの同型 |

`await` は左成分が一階（$\multimap$ を含まない）であることを要求する。まだ引数を待っている関数は解放できない。SWITCH が `|> await` の*前に* `h x` を適用しているのはこのためである。随伴なしの抽象機械では、両方向の結合律も `expose` も文脈や `A` の一階性に一切制限なくどこにでも書ける（§4.8）。

### 1.3 測定と古典制御：QC-QC の arXiv 論文

QC-QC の arXiv 論文は古典的な層を加える。

- `meas : Q ⊸ Bool` は計算基底で量子ビットを測定する。
- `if b then t else e` は `Bool` で分岐する。結果は**一階**でなければならない。
- `true`、`false`、およびケット `|0⟩`、`|1⟩`。
- 何度でも実体化できる大域定義（`def D = …`）。実体化のたびに独立な新鮮資源となる。

鍵となる構成が**構文的 dilation** である。文脈 $\Delta$、型 $A$ の C モードプログラム $M$ は、純粋な λ_qif 項

$$
\Delta^\sharp,\;\vec\alpha:Q,\;\vec\zeta:(Q\multimap I) \vdash_Q M^\sharp:A^\sharp
$$

に翻訳される。ここで $\sharp$ は `Bool` を 1 量子ビットに置き換え、各 $\alpha$ は $|1\rangle$ に準備される*環境入力*、各 $\zeta$ は量子ビットを飲み込む*環境シンク*である。測定は新鮮な $\alpha$ への CNOT と、そのコピーを新鮮な $\zeta$ へ送ることになる。最後にシンクを部分トレースすると測定チャネルが復元される。コンパイルされた前向き回路のユニタリを $V$、準備量子ビットを $z$（§1.4）と書くと、意味論は次の式で保存される。

$$
\llbracket M\rrbracket_{\rm CPM}(\rho)
= r_A\left(\operatorname{Tr}_{\zeta}
   \big[V\big(s_\Delta(\rho)\otimes |1\cdots1\rangle\langle1\cdots1|_\alpha
   \otimes |0\cdots0\rangle\langle0\cdots0|_z\big)V^\dagger\big]\right),
$$

$s, r$ は `Bool` の符号化と読み出しである。Qif ではこれは定理 `Qif.cpm_eq_dilate`（dilation）と `Qif.pipeline_adequate`（機械の妥当性）の結合である（§7.4, §7.5）。

### 1.4 型、モード、符号付きポート、幅

Qif はすべての項を二つの**モード**のいずれかで検査する。

| モード | 判断 | 使えるもの | 使えないもの |
|---|---|---|---|
| **Q**（量子、純粋） | `Δ ⊢_Q M : P` | λ_qif：λ、適用、`⊗`、`◁`、`let h ◁ q`、`qif`、`await`、`expose`、`assocL`、`assocR`、`interch`、ゲート、ケット、`inj` | `Bool`、`meas`、`true`/`false`、古典 `if`、`while`、大域定義の実体化 |
| **C**（古典制御） | `Γ ; Δ ⊢_C M : A` | λ、適用、`⊗`、`let`、`meas`、`Bool`、`if`、`while`、大域定義、ゲート、ケット、`inj`、`embed { … }` | `◁` 組、`let h ◁ q`、`qif`、後置構造演算子 |

`embed { M }` は `M` を Q モードで検査し、その値を C モードに返す。C モードの変数を `embed` の中で使えるのは、その型が **Bool-free** である場合に限る。測定を行うチャネル `f : Q ⊸ Q` は `Bool` を含まないため、内部で測定していても、あるいは `while` ループであっても、`qif` の中でコヒーレントに使える。

表層の型は次のとおりである。

$$
A ::= Q \mid \mathsf{Bool} \mid I \mid \mathsf{qreg}\;k \mid A \otimes A \mid A \triangleleft A \mid A \multimap A .
$$

$\multimap$ を含まない型を**一階**（FO）と呼ぶ。Lean 内部の型 `Ty` の構成子は `one`（$I$）、`bit`（`Bool`）、`qreg k`、`tensor`、`seq`（$\triangleleft$）、`arr`（$\multimap$）であり、`Q = qreg 1`、`sink = Q ⊸ I` である。

**符号付きポート。** 回路解釈は各型に*正*のポート列 $A^+$（値から出ていく線）と*負*のポート列 $A^-$（値に入ってくる線）を割り当てる。

| $T$ | $T^+$ | $T^-$ |
|---|---|---|
| `qreg k` | $k$ 本の量子ビット | なし |
| `Bool` | 1 本の量子ビット | なし |
| $I$ | なし | なし |
| $A \otimes B$、$A \triangleleft B$ | $A^+ B^+$ | $A^- B^-$ |
| $A \multimap B$ | $A^- B^+$ | $A^+ B^-$ |

すなわち $(A \multimap B)^\pm = A^\mp B^\pm$ である。導出 $\Gamma \vdash A$ は入力 $\Gamma^+ A^-$ と出力 $\Gamma^- A^+$（および入力側の準備量子ビット）をもつ回路へコンパイルされる。したがって関数値は引数を*入力*線、結果を*出力*線としてもち、シンク $\zeta : Q \multimap I$ は正のポートをもたず負のポート 1 本をもつので、文脈の中では物理的な**出力**線になる。純粋な回路の途中に「破棄」ゲートが不要なのはこのためである。

**幅（width）。** 型の幅とは、正のポート数と負のポート数の差である。

$$
w(A) = a^+ - a^-, \qquad w(A \multimap B) = w(B) - w(A).
$$

| 型 | $a^+$ | $a^-$ | $w$ |
|---|---|---|---|
| `Q` | 1 | 0 | 1 |
| `Q ⊸ Q` | 1 | 1 | 0 |
| `Q ⊸ I`（シンク） | 0 | 1 | −1 |
| `Q ⊸ (Q ⊸ Q)` | 1 | 2 | −1 |
| `(Q ⊸ Q) ⊸ Q` | 2 | 1 | 1 |
| `(Q ⊸ Q) ◁ Q` | 2 | 1 | 1 |

幅は負になりうる。型 $A$ の値をちょうど $w(A)$ 本の線に収めようとする機械はそのような値で立ち往生する。第 4 章の副出力機械は、すべての値に文脈へ返す義務のある余剰線の列を持たせるため、幅が非負である必要が一切ない。

**コンパイルされた項の境界。** $\Gamma \vdash_Q t : A$ に対してコンパイルされた前向き命令列の境界は

$$
\Gamma^+\, A^-\, W_p \longrightarrow A^+\, \Gamma^-,
\qquad p = w(A) - w(\Gamma) \ge 0
$$

である。ここで $W_p$ は $|0\rangle$ に初期化され回路によって消費される $p$ 本の準備量子ビットであり、`inj` と Q モードの定数ケットに由来する。ワークレジスタは存在しない。

### 1.5 有限量子 SWITCH：3/4 対 1/2

コヒーレントな枝の中で使われた測定チャネルは環境に*記録*を残す。同じチャネルインスタンスが `qif` の両枝に現れるとき、両枝はその記録を**同じ**環境線に書き込まねばならない。Qif は環境 ID を呼び出しごとや実行ステップごとではなく*束縛*ごと（チャネルインスタンスごと）に割り当てることでこれを保証する。

SWITCH を見ると重要性がわかる。二つの脱位相チャネルの Kraus 演算子を

$$
F_i = |i\rangle\langle i| ,\qquad G_j = |j_\pm\rangle\langle j_\pm| \qquad (|0_\pm\rangle = |+\rangle,\ |1_\pm\rangle = |-\rangle)
$$

と書く。既定の方言では `then` 枝（制御 $|1\rangle$）が $f$ の後に $g$、`|0⟩` 枝が $g$ の後に $f$ を実行する。記録をチャネルごとに保持すると、SWITCH の Kraus 演算子（制御が先）は

$$
K_{ij}=|0\rangle\langle0|\otimes F_iG_j+ |1\rangle\langle1|\otimes G_jF_i
$$

となる。入力 $|+\rangle_c|0\rangle_x$ に対して制御が $|+\rangle$ になる確率は

$$
P(+) = \sum_{i,j}\Big\|\big(\langle+|_c\otimes I\big)K_{ij}|+\rangle|0\rangle\Big\|^2
= \tfrac14\Big(1 + 1 + 2\,\mathrm{Re}\sum_{i,j}\langle F_iG_j0,\,G_jF_i0\rangle\Big)
= \tfrac14(2 + 1) = \tfrac34
$$

である。ところがもし一方の枝で記録を*実行順*（「最初に呼ばれたチャネルがスロット 1 に書く」）に保存すると、枝 $|1\rangle$ は誤った記録添字と結び付き $K'_{ij} = |0\rangle\langle0|\otimes F_iG_j + |1\rangle\langle1|\otimes G_iF_j$ となる。各枝も全体の写像もトレース保存なままだが、干渉項が消えて $P'(+) = \tfrac14(2 + 0) = \tfrac12$ に落ちてしまう。

Qif では次のように動作する。

- dilation は環境の位置を**位置的に**割り当てる。各前提は新鮮なブロックを得、大域定義の実体化ごとに独立ブロックが割り当てられ、一度束縛されて `mux` の両枝で使われる変数は両枝で同じ位置を指す（`Qif/Dilate.lean`）。
- 単純化は*位置的に*代入し、環境線を決して付け直さない（`Qif/Simplify.lean`）。
- Lean カーネルはコンパイルされた SWITCH について両方の数を検査する：`Qif.Examples.SwitchTest.simp_plus`（$3/4$）と `Qif.Examples.SwitchTest.simp_swapped`（制御 $|0\rangle$ 枝で両チャネルのシンクブロックを入れ替えた後の $1/2$）、さらに単純化なしパイプラインの `raw_plus` / `raw_swapped`。

生成された OpenQASM 3 回路でもこの共有を直接見ることができる（§6.3）。どちらの枝でも `g = Dx` は `q[0]`–`q[2]` を、`f = Dz` は `q[3]`–`q[5]` を使用しており、実行順には依存しない。

### 1.6 なぜ随伴なしなのか：逆計算に代わる副出力

型 $(X \multimap A) \triangleleft F$ の項——引数を受け取った*ときに*一階の線 $F$ も生み出す関数——を考える。`expose` がこの型の項を作り、`assocR` や `letSeq` も大きな計算の途中で作り出す。型 $X \multimap A$ の値に完結した専用ワイヤ束を要求する方式は、項全体が閉じていてもここで立ち往生する：$F$ の線は関数が適用されるまで存在せず、必要な幅 $w(X \multimap A)$ が負になりうるからである。

一つの逃げ道は、回路の断片を実行し、逆演算 $U^\dagger$ で巻き戻し（uncompute）、あとでもう一度実行することだが、それにはすべてのゲートの逆演算と、閉包ごとのアンシラと、`|0⟩` へ綺麗に戻るワークレジスタが必要になる。

Qif v2 は `docs/seq-progress.tex` に従って別の道をとる。

- **値は文脈へ線を借りていてよい。** 型 $A$ の機械値 $V_A(n, e)$ は $n$ 本の入力線と $e$ 本の順序付き**副出力（side outputs）**をもち、$n - e = w(A)$ を満たす。負幅の関数とは、単に「入力より副出力の方が多い値」である。副出力はソース側からは触れられないが機械の型に位置が記録された物理線である。
- **計算計画が第一級である。** 計画 $T_A(n, e)$ は 5 構成子（`ret`、`pre`、`post`、`keep`、`case`）からなる有限木である。`qif` の制御線は `case` 節点の最後の入力として入り、最後の副出力としてそのまま抜けていく。
- **すべての逐次計画は分解できる。** 型 $A \triangleleft B$ の計画は、入れ子の `case` の下であっても必ず $A$ の計画と $B$ の計画に分解できる（分解補題、§4.7）。これにより、結合律の書き換えで外側の文脈を覗き見る必要が一切なくなる。

帰結は具体的で機械検証されている。

| 性質 | 内容 | Lean 定理 |
|---|---|---|
| 前向きゲートのみ | 出力されるゲートはすべてソースのゲート記号 | `Qif.compileQ_gates`、`Qif.pipeline_gates` |
| 任意のゲート解釈 | 任意の `[GateInterp K]` 上で正しさが成り立ち、逆ゲート合成が一切不要 | `Qif.compileQ_sem` |
| ワークレジスタ不要 | 準備量子ビットは $\lvert0\rangle$ で入り消費されるだけ（クリーン戻し不要） | `Qif.compileQ_denote` |
| 制限のない構造規則 | 両結合律と `expose` が任意の位置に書け、一階性条件が不要 | `Qif.compileQ_total` |

### 1.7 コヒーレント制御下の非有界 `while`：2/3 対 1/2

C モードのループ `while x => S` は一階の状態 `X` 上で本体 `S : Bool ⊗ X` を実行し、`false` なら状態で終了、`true` なら本体を再実行する。表示的意味は最小不動点

$$
\llbracket \mathsf{while}(x.S) \rrbracket = \mu L.\,(B + L\circ D) = \sum_{r\ge0} B\circ D^{r}
$$

である（$B, D$ は `false`/`true` 枝の完全正値写像）。反復回数に上界はなく、停止しないこともある。

これをコヒーレント制御の下に置く。§1.1 の `while_switch.qif` では、`F` が各ステップで公正なコインを投げ、表なら `X` を掛けて継続し、裏なら終了する。SWITCH は「`F` の後に `Z`」（制御 `|0⟩`）と「`Z` の後に `F`」（制御 `|1⟩`）の重ね合わせを、**単一の論理インスタンス `F`** を共有して実行する。$r$ 回本体に入って抜ける経路は $X^{r-1}$ を施すので、$X^{r-1}Z = (-1)^{r-1}ZX^{r-1}$ により両順序の相対符号は $(-1)^{r-1}$ となる。入力 $|+\rangle|0\rangle$ でラウンド $r$ に返却される重みは $2^{-r}$ であり、$r$ が奇数のときに制御は $|+\rangle$ に、偶数のときに $|-\rangle$ になる。したがって極限の確率は

$$
P(+) = \sum_{j\ge0} 2^{-(2j+1)} = \tfrac12 + \tfrac18 + \tfrac1{32} + \cdots = \tfrac23
$$

となる。二つの順序は回路内部の*異なる時刻*にループを終える（一方は `Z` の前、他方は `Z` の後）。各枝がどこで待機しているかを記録・測定する古典スケジューラは順序を暴露し、干渉を破壊してしまう。実際、ラウンド 0 の後に待機サイトを一度測定しただけで、確率は $\tfrac12$（8 ラウンド時点で `255/512`）に落ちる。

Qif はループを**コヒーレントな SWAP クロック**（第 5 章）上で実行する。

- 実行ビット $p_0$ と物理呼出サイトごとの待機ビット $p_j$ からなるワンホット位置レジスタを用いる（位置同士の重ね合わせが許される）。
- 通常ゲートは $p_0 = 1 \wedge g$ で発火し、待機命令は枝ガード $g$ **のみ**で $\mathrm{SWAP}(p_0, p_j)$ を行う。条件 $p_0 = 1$ を省くことで、1 個の SWAP が「走ってきた振幅を $p_j$ に退避する」と同時に「前ラウンドから $p_j$ で待っていた振幅を $p_0$ に戻す」働きをする。
- 各ラウンド末に **$p_0$ のみ**を測定する。1 なら返却して結果を読み出し、0 なら待機状態全体をそのまま保持したままフロンティアに次の層を 1 段展開して次ラウンドへ進む。

二種類の識別子により干渉が正しく保たれる。**論理呼出アドレス** `a` はソース呼出 1 個（`f` のコイン）の環境レジスタを所有して両枝で共有され、**物理サイト** `j` は待機ビット `p_j` を所有して出現箇所（`Z` の前と後）ごとに分かれる。カーネル検査済みの値（ラウンド 8 まで）：

| 物理量 | 値 | Lean 定理 |
|---|---|---|
| 停止確率 | `255/256` | `switch_totals_8` |
| 待機残留確率 | `1/256` | `switch_totals_8` |
| 停止かつ `+` | `85/128 → 2/3` | `switch_totals_8`、`switch_plus_1/3/5/7` |
| 停止かつ `+`（ラウンド 0 後に待機サイトを測定） | `255/512 → 1/2` | `switch_measured_wait_8` |

§1.5 の二つの有限確率とここの二つの極限は同じ教訓を示す。*コヒーレントな枝の位置も環境記録の識別子と同様、決して古典情報にしてはならない。*

### 1.8 1 ページでまとめる形式検証の成果

**有限プログラム**（`QifProof/Machine/`、`QifProof/Semantics/`、`QifProof/Circuit/`）。カットの形に関する仮定なしに、型付きの導出すべてについて次を証明している。

- 十分なステップ予算で機械コンパイラは必ず停止し（`Qif.compileQ_total`）、結果は予算に依らない（`Qif.compileQ_unique`）。
- 準備量子ビットを $|0\rangle$ としたとき、コンパイルされた前向き列は任意のゲート解釈の下で純粋意味論 $\llbracket t\rrbracket_Q$ を表す（`Qif.compileQ_sem`、`Qif.compileQ_denote`）。
- C モードプログラムの CPM 意味論は、単純化の有無にかかわらず、フラット低水準化の前後とも dilation の $|1\rangle$ 準備・トレースアウト結果に一致する（`Qif.pipeline_adequate`、`Qif.pipeline_lower_adequate`）。
- 出力ゲートはすべてソースのゲート記号である（`Qif.compileQ_gates`、`Qif.pipeline_gates`）。
- スタック機械は決定的で、停止状態でのみ遷移不能になり、実行器はすべての大ステップ導出へ到達する（`Qif.State.step_deterministic`、`Qif.State.step_eq_none_iff`、`Qif.exec_of_runs`）。

**`while`**（`QifProof/While/`）：

- 次数付きループ級数は $W(u) = uB(u) + uW(u)D(u)$ の一意解であり（`whileLoop_fixpoint`、`whileLoop_unique`）、部分和は待機確率とテレスコープ恒等式・不等式を満たす（`telescoping_eq`、`telescoping_le`）。
- クロック命令はワンホット性と待機中のセクタを厳密に保存する（`ctrlGate_preserves_oneHot`、`waitGate_preserves_oneHot`、`sector_ctrlGate_wait`、`sector_waitGate_other`）。
- 待機漸化式（9）と転送多項式等式（10）が成立する（`ClockInstr.swapClock_recurrence`、`ClockInstr.roundReturned_eq_transferPoly`）。
- 遅延展開は途中の待機状態そのものを厳密に保つ（`earliest_arrival`、`unfolding_preservation`）。
- $p_0$ 測定は完備なインストゥルメントであり、停止確率が 0 のラウンドでも到達可能なすべての非終設定が一意の次ステップを持つ（`measurement_completeness`、`while_operational_progress`、`zero_halting_still_progresses`）。
- 印付き dilation 補題（`marked_dilation_channel`）が成立し、一階定数ステップのループ鎖について累積返却チャネルは次数付き和 $\mathrm{Return}_{\le n} = \sum_{k\le n} C_{M,k}$ に一致し（`returnLe_eq_gradedSum`）、Löwner 順序で単調増大して最小不動点へ収束する（`returnLe_monotone_loewner`、`returnInf_leastFixpoint`）。
- 実装ブリッジ `Bridge.lean` が `compileStep`/`compileWhile` と `unfold w n` をクロック定理・印付き dilation へ接続し、4 ベンチマーク（`CheckWhileClock.lean`）と表層 `examples/while_*.qif` パイプライン（`Test/While.lean`）が Lean カーネルで `decide +kernel` 検証されている。

言語全体の一般の高階 `while` に対する妥当性 $\mathrm{Return}_{\le n}(M) = \sum_{k\le n} C_{M,k}$ および $\mathrm{Return}_\infty(M) = \llbracket M\rrbracket_{\rm CPM}$ の証明は `docs/while-progress.tex` にあり、Lean 開発はクロック・展開・progress・dilation の各成分を一般的に、そしてループ鎖の次数付き妥当性を機械検証している（§7.8）。

すべての証明で `sorry`、独自 `axiom`、`native_decide` は一切使っていない。`QifProof/Audit.lean` がビルドごとに公理検査を実行する。

---

## 2 インストールとクイックスタート

### 2.1 必要なもの

| 構成要素 | バージョン | 備考 |
|---|---|---|
| [elan](https://github.com/leanprover/elan) | 最近のもの | `lean-toolchain` で固定されたツールチェーンを導入する |
| Lean 4 / Lake | **4.36.0**（`leanprover/lean4:v4.36.0`） | 外部の Lean パッケージは不要（Mathlib も不要） |
| Python 3.10 以上 | 任意 | `python/check_while_clock.py`（標準ライブラリのみ） |
| NumPy | 任意 | 浮動小数点の独立照合 `python/qcqc_bridge.py` にのみ必要 |
| Web ブラウザ | 任意 | `--emit svg` 出力を表示するときに使用 |

> macOS 27 では Lean 4.19.0 だと `lake exe smoke` が dyld エラーで停止した。これを解消するためツールチェーンを 4.36.0 に上げている。

### 2.2 ビルド

```sh
git clone <repository> qif-lean
cd qif-lean
lake build
```

`lake build` は `lakefile.toml` で宣言された既定のターゲット（ライブラリ `Qif`、`QifProof`、および実行ファイル `qifc`・`smoke`）をすべてビルドする。`QifProof` のビルドによりすべての証明、カーネル評価テスト（`decide +kernel`）、公理監査ガードが再検証される。いずれか一つでも退行すればビルドは失敗する。

§7.10 の再現性確認手順に従ってクリーンリビルドするには次を実行する。

```sh
lake clean && lake build
```

### 2.3 スモークテスト

```sh
lake exe smoke
```

スモークテストは手書きの SWITCH を両パイプラインに通して Choi 行列と両確率を厳密照合し、16 件の回帰テストを実行して意図的な誤り変種を拒絶することを確かめ、さらに `while` SWITCH のラウンド 8 までの要約（コヒーレント SWAP クロック vs 待機サイト測定実験）を検証する。

```text
SWITCH dilate → compile: neg. cuts = 3, nodes = 6937, records = 637, prep = 0, env = 6 α / 6 ζ
  Choi = SWITCH: true, P(+) = 3/4, swapped sinks P(+) = 1/2
SWITCH dilate → simplify → compile: neg. cuts = 0, nodes = 10231, records = 751, prep = 0, env = 6 α / 6 ζ
  Choi = SWITCH: true, P(+) = 3/4, swapped sinks P(+) = 1/2
  higher-order beta: compile = true, simplify+compile = true, neg. cuts 1 -> 0
  injection 1 to 2: compile = true, simplify+compile = true, neg. cuts 0 -> 0
  cast and unit: compile = true, simplify+compile = true, neg. cuts 0 -> 0
  cast between registers: compile = true, simplify+compile = true, neg. cuts 0 -> 0
  function-valued SWITCH: compile = true, simplify+compile = true, neg. cuts 1 -> 0
  open SWITCH / 16 inputs: compile = true, simplify+compile = true, neg. cuts 0 -> 0
  SWITCH / two pending ports: compile = true, simplify+compile = true, neg. cuts 2 -> 0
  relative phase: compile = true, simplify+compile = true, neg. cuts 0 -> 0
  unequal branch work: compile = true, simplify+compile = true, neg. cuts 0 -> 0
  higher-order padded arms: compile = true, simplify+compile = true, neg. cuts 1 -> 0
  expose with memory: compile = true, simplify+compile = true, neg. cuts 1 -> 1
  assoc / await: compile = true, simplify+compile = true, neg. cuts 0 -> 0
  interchange: compile = true, simplify+compile = true, neg. cuts 0 -> 0
  nested arrow: compile = true, simplify+compile = true, neg. cuts 2 -> 0
  rectangular function cut: compile = true, simplify+compile = true, neg. cuts 1 -> 0
  mux + apply: compile = true, simplify+compile = true, neg. cuts 1 -> 0
  negative control (SWITCH, wrong order) rejected: true
regressions: all pass (16 cases × 2 pipelines)
while SWITCH (rounds 0..8): halted = 255/256, pending = 1/256, P(+ ≤ 8) = 85/128, P(+ | returned) = 2/3, measured-sites P(+ ≤ 8) = 255/512
```

注目すべき行は両有限パイプラインの `P(+) = 3/4, swapped sinks P(+) = 1/2`、`regressions: all pass (16 cases × 2 pipelines)`、および `while SWITCH (rounds 0..8)` の行である。「neg. cuts」は Q モード本体のカット論理式における負ポート数を表す（手書き SWITCH は 3、単純化後は 0 だが、機械はそのどちらも扱う）。

### 2.4 最初の有限プログラム

```sh
lake exe qifc examples/switch.qif                 # 標準出力へ OpenQASM 3
lake exe qifc examples/switch.qif --emit stats    # 規模の統計
lake exe qifc examples/switch.qif --emit sim      # 厳密な Choi 行列と P(+)
lake exe qifc examples/switch.qif --emit viz      # テキスト回路図
```

`--emit stats` の出力：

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

`--emit sim` の末尾には §1.5 で導いた値 `P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: 3/4` が出力される。各出力形式の詳細は第 6 章を参照。

### 2.5 最初の `while` プログラム

`while` を含むプログラムには展開するラウンド上限 `0 … R` を `--rounds R` で指定する。

```sh
lake exe qifc examples/while_coin.qif   --rounds 6 --emit sim --input "0"
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"
lake exe qifc examples/while_switch.qif --rounds 2                # 適応的 OpenQASM 3
lake exe qifc examples/while_switch.qif --rounds 1 --emit viz     # クロック回路図
lake exe qifc examples/while_switch.qif --rounds 4 --emit stats
```

`while_switch.qif` を入力 `|+⟩|0⟩` で実行すると、各ラウンドの停止確率 `0, 1/2, 1/4, 1/8, …` と累積 `P(returned by round r ∧ ret.1 = +)` の値 `0, 1/2, 1/2, 5/8, 5/8, 21/32, 21/32, 85/128, 85/128`（ラウンド 0〜8）、さらに停止したときの条件付き確率 `P(+ | returned) = 2/3`（すべての偶数上限で厳密に `2/3`）が表示される。また `lake exe smoke` がラウンド 8 の要約を検査し、`QifProof/Test/While.lean` と `QifProof/While/CheckWhileClock.lean` がこれらを Lean カーネル内で証明している。

### 2.6 Python による独立な照合

Lean コードから独立した二つの Python スクリプトがある（いずれも信頼境界外）。

1. **`python/qcqc_bridge.py`**（NumPy が必要）は有限 SWITCH の hand dilation を旧 NumPy プロトタイプでコンパイルし、独立構成した Kraus 演算子と浮動小数点で照合する。

```sh
python3 python/qcqc_bridge.py
```

```text
compiled      Choi max error = 1.22e-15   P(+) = 0.75000000
simplified    Choi max error = 2.47e-32   P(+) = 0.75000000
new bases     Choi max error = 2.66e-15   P(+) = 0.75000000
wrong order   Choi max error = 0.25   P(+) = 0.50000000
```

2. **`python/check_while_clock.py`**（Python 標準ライブラリのみ）は 4 種類の `while` ベンチマークを $\mathbb{Q}(\sqrt{2})$ の厳密疎ベクトル演算でラウンド 0〜8 までシミュレートし、遅延展開一致・多項式一致・確率保存・閉形式一致を毎ラウンド表明する。

```sh
python3 python/check_while_clock.py
```

```text
switch  rounds 0..8: returned 255/256, pending 1/256, returned and + 85/128
two     rounds 0..8: returned 247/256, pending 9/256, returned and + 55/64
nested  rounds 0..8: returned 201/256, pending 55/256
mixed   rounds 0..8: returned 1/2, pending 1/2
```

### 2.7 トラブルシューティング

| 症状 | 原因と対処 |
|---|---|
| macOS で `lake exe smoke` が dyld エラーで落ちる | 古いツールチェーン。`lean-toolchain` で固定された Lean 4.36.0 を使う |
| `--emit viz` の縦列がずれる | 端末が東アジア曖昧幅文字（`●`, `○`, `⊕`, `α`, `ζ`）を全角幅として描いている。単一幅設定に切り替えるか `--emit svg` を使う |
| `error: --input is only used by --emit sim` | `--input` は `--emit sim` 専用 |
| `error: --width is only used by --emit viz` | `--width` は `--emit viz` 専用 |
| `while` プログラムの `pending` が大きい | `--rounds R` が小さすぎる。`R` を増やす（§5.11） |
| 終了しない `while` ループがある | 仕様通り許容される。各ラウンドで進行し、待機質量が正のまま残る（§5.11） |

---

## 3 表層言語リファレンス

`.qif` ファイルは UTF-8 テキストである。すべての構文に Unicode 表記と ASCII 表記があり、混在させてよい。`examples/switch.qif` と `examples/switch_ascii.qif` は同一の導出へ elaborate される（`Qif.Frontend.Test.switch_ascii_same`）。

### 3.1 字句構造

| トークン | Unicode | ASCII |
|---|---|---|
| ラムダ抽象 | `λ` | `\` または `fun` |
| テンソル積 | `⊗` | `*` |
| 逐次積 | `◁` | `<\|` |
| 線形矢印 | `⊸` | `-o` |
| 基底ケット | `\|0⟩`, `\|1⟩` | `\|0>`, `\|1>` |
| 束縛と本体の区切り | `.` | `=>` |
| パイプ（後置適用） | `\|>` | `\|>` |
| 区切り記号 | `( ) { } . = :` | 同じ |
| 方言指示子 | `#dialect` | 同じ |

- **識別子**：ASCII 英字、`_`、または `λ` 以外のギリシャ小文字で始まり、それら・数字・`'`・添字数字 `₀`–`₉` が続く（`u'`, `α₁`, `ψ`, `t'` 等）。
- **コメント**：`--` から行末まで。
- **エラー位置**：`行:列`（いずれも 1 始まり、Unicode コードポイント単位）。

予約語：`def let in if then else qif embed meas true false fun while await expose assocL assocR interch inj`。型名：`Q`, `Bool`, `I`, `qreg`。

### 3.2 プログラムの構造

```text
program ::= ('#dialect' ('lics' | 'new' | 'qcqc'))? def*
def     ::= 'def' IDENT (':' type)? '=' term
```

先頭に `#dialect` を置いてよい（コメントが先行してもよい）。定義は順に検査され、後続の定義から以前の大域定義を参照できる（非循環。一般再帰は不可）。各定義は閉じており C モードで検査される。エントリポイントは `def main` であり、欠けると `NoMain`、重複定義は `DuplicateDef` になる。型注釈は省略でき、推論できないときのみ `AmbiguousType` になる。

### 3.3 文法

```text
type    ::= tprod (('⊸' | '-o') type)?
tprod   ::= tatom (('⊗' | '*' | '◁' | '<|') tprod)?
tatom   ::= 'Q' | 'Bool' | 'I' | 'qreg' NAT | '(' type ')'

term    ::= term1 ('|>' postop)*
term1   ::= ('λ' | '\' | 'fun') patatom+ ('.' | '=>') term1
          | 'while' patatom ('.' | '=>') term1
          | 'let' letpat '=' term 'in' term1
          | 'if' term 'then' term 'else' term1
          | 'qif' term 'then' term 'else' term1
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

`⊗`, `◁`, `⊸` はいずれも右結合で、`⊗`/`◁` が `⊸` より強く結合する。関数適用は左結合の並置、`|>` は最も結合が弱い（`let h ◁ q = M in (h x ◁ q) |> await` は全体に `await` が掛かる）。`λ` と `while` の本体は右端まで伸びる（`term1`）。

### 3.4 型

| 表層型 | 意味 | ポート $(T^+ / T^-)$ | 幅 |
|---|---|---|---|
| `Q` | 1 量子ビット（`qreg 1` と同じ） | 1 / 0 | 1 |
| `qreg k` | `k` 量子ビットのレジスタ（ビッグエンディアン） | $k$ / 0 | $k$ |
| `Bool` | 古典ビット（C モード専用。dilation で 1 量子ビットへ） | 1 / 0 | 1 |
| `I` | 自明な系（値 `()`） | 0 / 0 | 0 |
| `A ⊗ B` | テンソル対 | 連結 | $w(A)+w(B)$ |
| `A ◁ B` | 逐次対（Q モード値のみ） | 連結 | $w(A)+w(B)$ |
| `A ⊸ B` | 線形関数 | $A^- B^+$ / $A^+ B^-$ | $w(B)-w(A)$ |

- **一階（FO）**：`⊸` を含まない型。
- **Bool-free**：`Bool` を含まない型。C モード変数のうち Bool-free なものだけが `embed` に入れる。
- `while` の状態型 `X` は一階であれば `Bool` を含んでもよい（ただし型に `Bool` を含むループは `embed` 内で使えない）。

### 3.5 モードと `embed`

トップレベルの定義はすべて C モードで検査される。`embed { M }` は `M` を Q モードで検査し値を C モードへ戻す。`embed` 内では Bool を含む変数（`BoolInQMode`）、大域定義の実体化（`GlobalInQMode`）、`meas`/`true`/`false`/`if`（`MeasInQMode`/`BoolInQMode`）、`while`（`WhileInQMode`）が禁止される。逆に C モードで `◁` 組、`let h ◁ q`、`qif`、後置演算子を書くと `QOnlyInCMode` になる。ゲート、`I`、ケット、`inj` はどちらのモードにも書け、C モードでは暗黙に `embed` で包まれる。

### 3.6 項

- **変数・名前解決**：内側からの局所変数 → 大域定義 → ゲート名 → `I` の順（不明な名前は `UnboundVar`）。
- **適用・`let`**：関数適用は回路の意味でのカットであり、負ポートがあれば機械が副出力として引き継ぐ。`let x = M in N` は β 基 `(λx. N) M` に elaborate され、`--no-simplify` では残ったカットポートが `neg. cuts` に数えられる。
- **`let h ◁ q = M in (N₁ ◁ N₂)`**（Q モード）：本体は文字通り `◁` 組でなければならず、`h` は `N₁` のみ、`q` は `N₂` のみで使う（違反は `SeqBinderMisuse`）。
- **`qif` と `if`**：両枝が厳密に同じ集合の線形変数を消費せねばならない（`BranchResourceMismatch`）。`if` の結果は一階に限る（`HigherOrderCif`）。
- **ゲートと `I`**：`X, Y, Z, H, S, Sdg, T, Tdg : Q ⊸ Q`、`CX, CZ, SWAP : Q ⊗ Q ⊸ Q ⊗ Q`、`CCX : Q ⊗ (Q ⊗ Q) ⊸ Q ⊗ (Q ⊗ Q)`、`I : Q ⊸ Q`（`λy. y`）。`Sdg` と `Tdg` はプログラマが書くソース記号であり、コンパイラ自身が任意の回路の逆演算を生成することは一切ない（`Qif.compileQ_gates`）。
- **注入 `inj n N : qreg n ⊸ qreg N`（`n ≤ N`）**：`N − n` 本の `|0⟩` 準備量子ビットを付加する等長埋め込み。準備パス（§4.4）により `zero` ワイヤに変換される。
- **後置構造演算子（Q モード）**：`await`（左成分が一階）、`expose`（末尾が一階。違反は `PrematureAwait`）、および無制限の `assocL`, `assocR`, `interch`。

### 3.7 測定付きループ `while`

#### 構文と型規則

```text
while (x : X) => S            -- 状態型を明示
while x => S                  -- 状態型を推論
while (a ⊗ b) => S            -- パターンで状態を分解
```

型付け規則は

$$
\frac{\Gamma\,;\,x:X\vdash_C S:\mathsf{Bool}\otimes X\qquad X\ \text{first-order}}
     {\Gamma\,;\,\varnothing\vdash_C \mathsf{while}(x.S):X\multimap X}
$$

である。

- `while` は **C モード専用**である（`embed` 内は `WhileInQMode`）。
- 状態型 `X` は**一階**でなければならない（違反は `HigherOrderWhile`）。本体 `S` の内部で高階関数や `qif`・測定・入れ子ループを使うのは自由である。
- 本体は状態変数と大域定義を除いて**閉じていなければならず**、外側の線形変数を捕捉できない（`WhileCapture`）。反復をまたいで引き継ぐ線形状態はすべて状態変数 `x` に通す。
- 本体 `S` は `Bool ⊗ X` を返さねばならない（違反は `TypeMismatch`）。

各呼出は `S[x]` を実行して `(b ⊗ x')` を得、`false` なら `x'` を返して終了、`true` なら新鮮な本体コピーを `x'` 上で再実行する。終了回の判定も 1 ラウンドと数える。大域定義を複数回参照すると独立なコインを持つ別々のインスタンスになる一方、`let f = F in …` で一度束縛して `qif` の両枝で使うと**単一の論理インスタンス**を共有する（§5.5）。

**例。** 単一ループ `examples/while_coin.qif`（`|0⟩` に対しラウンド $k+1$ で確率 $2^{-(k+1)}$ で終了し極限 $\tfrac23|0\rangle\langle0|+\tfrac13|1\rangle\langle1|$）、SWITCH `examples/while_switch.qif`（§1.1）、2 ループ SWITCH `examples/while_two.qif`（コイン＋`X` とコイン＋`Z` を両順序で合成）、および入れ子ループ `examples/while_nested.qif`（各外側ステップが内側ループ `inner` を呼んでから自らのコインを振る）：

```text
def inner : Q ⊸ Q =
  while x =>
    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)

def main : Q ⊸ Q =
  while t =>
    let t' = inner t in
    if meas (H |0⟩) then (true ⊗ t') else (false ⊗ t')
```

外側に入るだけで 1 ラウンド、さらに `inner` に入るのに少なくとも 1 ラウンドかかるため、ラウンド 0・1 の停止確率は 0 である。

### 3.8 線形性

すべての変数はちょうど一回消費されねばならない（未使用 `LinearUnused`、二重使用 `LinearDuplicate`）。`qif` と `if` の両枝は束縛 ID と型の集合として同じ線形資源を使えばよく、テキスト上の出現順序は問わない（`Qif.Frontend.Test.branch_order_irrelevant`）。

### 3.9 elaboration

elaboration は二パスで構成される（`Qif/Frontend/Elab.lean`）。(1) 名前解決、メタ変数付き単一化による型推論、線形使用集合検査、方言ごとの枝順決定、`while` 側面条件検査、(2) 降順束縛 ID による正規文脈と文脈分割 `Split`・交換 `Exchange` を伴う内在型付き項 `Term m Γ a` の構築である。

### 3.10 方言と `then` 枝の規約

内部表現 `mux(c, arm₀, arm₁) : P ◁ Q` では `arm₀` が `|0⟩`、`arm₁` が `|1⟩` に対応する。`qif c then t else e` の解釈を方言で選択する（`--dialect` > `#dialect` > 既定 `new`）。

| 方言 | 指定 | `qif c then t else e` の解釈 | 結果型 | 制約 |
|---|---|---|---|---|
| `new`（既定） | `#dialect new` / `--dialect new` | `mux(c, e, t)`（`then` が `\|1⟩`、QC-QC arXiv 論文流） | `P ◁ Q` | なし |
| `lics` | `#dialect lics` / `--dialect lics` | `mux(c, t, e)`（`then` が `\|0⟩`、LICS 論文流） | `P ◁ Q` | なし |
| `qcqc` | `#dialect qcqc` / `--dialect qcqc` | `swap(await(mux(c, e, t)))` | `Q ⊗ P` | `P` が一階（`DialectError`） |

### 3.11 エラー一覧

コンパイルエラーは標準エラー出力に `error: LINE:COL: Kind: message` として出力され、終了コード 1 で終了する。主な種類：
`ParseError`, `UnboundVar`, `LinearUnused`, `LinearDuplicate`, `BranchResourceMismatch`, `PrematureAwait`, `BoolInQMode`, `MeasInQMode`, `GlobalInQMode`, `QOnlyInCMode`, `HigherOrderCif`, `SeqBinderMisuse`, `WhileInQMode`, `HigherOrderWhile`, `WhileCapture`, `TypeMismatch`, `AmbiguousType`, `DialectError`, `DuplicateDef`, `NoMain`, `InternalError`。

**`examples/bad/` の `while` 拒絶例（`lake exe qifc` の実測出力）：**

```text
-- examples/bad/while_capture.qif
error: 2:48: WhileCapture: the body of while may use only its state variable (and globals), but it uses 'u' : Q (bound at 2:14); a loop body is repeated, so it cannot capture an outer linear variable: pass it through the state instead

-- examples/bad/while_higher_order.qif
error: 2:12: HigherOrderWhile: the state of while must be first-order (while-progress rule (1): x : X with X first-order), but it has type Q ⊸ Q; a loop cannot iterate a function

-- examples/bad/while_in_embed.qif
error: 3:25: WhileInQMode: while is a C-mode construct and cannot be used inside embed { … }; bind the loop outside first, e.g. let f = while … in embed { … f … }
```

`WhileCapture` の修正方法は、外側の線形変数をループ状態 `Q ⊗ Q` の一部として毎回受け渡すことである。

### 3.12 例題一覧

| ファイル | 内容 | 型 |
|---|---|---|
| `examples/switch.qif` | Z と X の脱位相チャネルによる量子 SWITCH（既定方言） | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/switch_ascii.qif` | 上記の ASCII 構文版 | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/switch_lics.qif` | 上記の `lics` 方言版 | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/choose_gate.qif` | 制御に応じて `X`（`\|1⟩`）か `H`（`\|0⟩`）を選択 | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/qcqc_choose.qif` | `qcqc` 方言の一階 `qif` | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/dephase.qif` | 測定と再準備 `λu. if meas u then \|1⟩ else \|0⟩` | `Q ⊸ Q` |
| `examples/bell.qif` | `embed { CX (H \|0⟩ ⊗ \|0⟩) }` | `Q ⊗ Q` |
| `examples/while_coin.qif` | 公正コインで継続する `X` 反復ループ | `Q ⊸ Q` |
| `examples/while_switch.qif` | 上記ループと `Z` の量子 SWITCH | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/while_two.qif` | 独立な二つの測定付きループの量子 SWITCH | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/while_nested.qif` | 外側ループが各反復で内側ループ `inner` を呼ぶ入れ子ループ | `Q ⊸ Q` |

---

## 4 随伴なしの有限抽象機械

本章では有限プログラムがコンパイラを通過する流れを追う。機械部分（§4.4–§4.12）は `docs/seq-progress.tex` の構成であり、`Qif/Machine/` に実装され、`QifProof/Machine/` で形式証明されている。式番号 (1)–(11) は同ノートの番号である。

### 4.1 パイプライン

| パス | 入力 → 出力 | Lean | 検証 |
|---|---|---|---|
| 1. elaboration | ソース文字列 → 型付き導出 `Term .c [] A` | `Qif.Frontend.elabProgram` | `QifProof/Test/Frontend.lean` |
| 2. dilation | C モード導出 → `Γ♯, α⃗ : Q, ζ⃗ : Q ⊸ I` 上の Bool なし Q モード導出 | `Qif/Dilate.lean` | `Qif.dilate_typed`, `Qif.dilate_quantum`, `Qif.cpm_eq_dilate` |
| 3. 単純化（任意） | Q 導出 → 同境界の Q 導出 | `Qif/Simplify.lean` | `Qif.denoteQ_simplify` |
| 4a. 準備パス | Q 導出 → `p` 本の準備量子ビット上の均衡かつ `inj` なし導出 | `Qif/Machine/Prep.lean` | `QifProof/Machine/PrepSem.lean` |
| 4b. 正規化 | 均衡導出 → スタック機械上の計算計画 `Plan` | `Qif/Machine/Rules.lean`, `Stack.lean` | `Qif.Runs.sound`, `Qif.normalize_runs`, `Qif.State.step_deterministic` |
| 4c. 読出し | `Plan` → 前向き命令列 `Circ k` → 型付き回路 | `Qif/Machine/Circ.lean` | `Qif.Circ.denote_toCircuit`, `Qif.compileQ_sem` |
| 5. フラット低水準化 | 型付き回路 → フラット量子ビット回路 | `Qif/Circuit/Lower.lean` | `Qif.lower_denote_eq`, `Qif.compileQ_lower` |

`Qif.compileQ` がパス 4a–4c、`Qif.pipeline` が C モードプログラムに対するパス 2–4 である。第 6 章の各種プリンタはフラット回路を読み取る。

### 4.2 dilation

dilation（`Qif/Dilate.lean`）は C モード導出を、$|1\rangle$ に準備される環境入力 `α : Q` と末尾でトレースアウトされる環境シンク `ζ : Q ⊸ I` を伴う純粋 Q モード導出へ変換する。`meas u` は `u` から新鮮な `α` への `CX` の後にそのコピーを新鮮な `ζ` へ送り（`u` が `Bool` を担う）、`true`/`false` は `|1⟩`/`|0⟩`、古典 `if b then t else e` は共通環境ポートへパディングされた `mux` の結果を `await` して制御 `b` を新鮮な `ζ` へ送る。大域定義の参照ごとに新しい `α`/`ζ` ブロックが発行される一方、`let f = D in embed { … }` で一度束縛された変数 `f` は `mux` の両枝で**同じ環境位置**を指し続け、後から番号が付け直されることは一切ない。これが §1.5 の `3/4` と §1.7 の `2/3` を支える仕組みである。

### 4.3 単純化

コンパイル前に任意の単純化パス（`Qif/Simplify.lean`）が左から右へ

```text
let h ◁ q = mux(c, t, e) in (h x ◁ q)   →   mux(c, t x, e x)
```

およびそれにより生じる β 基の簡約を適用する（予算 `--budget N`、既定 4096）。代入は位置を保存するため環境線を決して付け直さない（`Qif.denoteQ_simplify`）。SWITCH では手書き項の 3 個の負のカットポートを単純化がすべて消去するが、単純化の有無にかかわらず最終的には同じ 8 量子ビット・18 ゲートの回路に落ちる。

### 4.4 準備パス

抽象機械はあらゆる判断で $w(\Gamma) = w(A)$ が成立する**均衡（balanced）**導出の上で動作する。`r` 本のゼロを付加する注入 `inj` は出力幅を `r` 増やして均衡を破るため、最初に除去する。判断 $\Gamma \vdash A$ に対して $p = w(A) - w(\Gamma) \ge 0$ を定め、`p` 個の新鮮変数 `t.zctx` を文脈の後ろへ通し、各 `inj k K` を割当済み変数 `z₁ … z_{K-k}` を付加する閉包 `λx. cast(z₁ ⊗ … ⊗ z_{K-k} ⊗ x)` で置き換える（分岐の両枝は同じ割当ブロックを共有する）。コンパイル後、これらは $|0\rangle$ に初期化されて回路に消費される**準備量子ビット** `z₀, z₁, …`（役割 `zero`）になる。

| プログラム | 準備量子ビット数 | 根拠 |
|---|---|---|
| `x : Q ⊢ inj 1 2 x : qreg 2` | 1 | `Qif.Test.SeqProgress.injEx_zero` |
| `examples/bell.qif`（`CX (H \|0⟩ ⊗ \|0⟩)`） | 2（`z0, z1` 上の `h; cx`） | `--emit stats` |
| `examples/switch.qif` | 0 | `--emit stats` |

### 4.5 機械データ：副出力を持つ値と計画

機械は次の二種類のデータを扱う（いずれも型 $A$ と二つの自然数で添字付けられる）。

- **値** $V_A(n, e)$：$n$ 本の入力線と $e$ 本の順序付き**副出力**（side outputs）。
- **計画** $T_A(n, e)$：同じ添字の値で終わる有限の計算木。

どちらも保存等式（均衡条件）を満たす。

$$
n = w(A) + e \qquad (1)\text{、すなわち }n - e = w(A).
$$

Lean の不変条件は `Qif.Val.inv : n + A.neg = A.pos + e`（および `Plan.inv`, `Env.inv`）である。負の幅をもつ値とは、単に入力より副出力の方が多い値であり、文脈へ返す義務のある物理線のリストとして表現される。

| 型 | 値 $V_A(n, e)$ | 添字 $(n, e)$ |
|---|---|---|
| $I$ | 空の値 | $(0, 0)$ |
| 量子ビット | ワイヤ 1 本 | $(1, 0)$ |
| $A \otimes B$ | 値の組 | 入力数は和、副出力リストは対順に連結 |
| $A \multimap B$ | 環境付き閉包（ソース閉包、基本ゲート、`exposed` 閉包、形式閉包 `formal`） | (1) を満たす任意の $(n, e)$ |
| $A \triangleleft B$ | 計画対 $\langle L \mid R\rangle$（$L : T_A(n, m)$, $R : T_B(m, e)$） | $(n, e)$ (3) |

関数値 $f : V_{A\multimap B}(n, e)$ は**適用インターフェース**

$$
v : V_A(d, r) \;\longmapsto\; \mathsf{apply}(f, v) : T_B(n + d,\, e + r) \qquad (2)
$$

を持つ。`Qif/Machine/Data.lean` の型 `Val : Ty → Nat → Nat → Type` は構成子 `unit`, `bitw`, `wire k`, `pair`, `seqv L R`, `lam t h ρ`, `prim g`, `castv`, `exposed hF f he`, `formal A B` を持つ。

**計画構成子。** $k$ 本上の前向き一階命令列を $P : k \to k$ と書くとき、計画 `Plan : Ty → Nat → Nat → Type` は次の 5 構成子からなる（`Plan.seqOk` が列の整形式性を記録する）。

| 計画 | 前提 | 結果 | 意味 |
|---|---|---|---|
| $\mathsf{ret}(v)$ | $v : V_A(n, e)$ | $T_A(n, e)$ | 値 $v$ を返す |
| $\mathsf{pre}(P, T)$ | $P : n \to n$, $T : T_A(n, e)$ | $T_A(n, e)$ | 入力側への前合成 |
| $\mathsf{post}(T, P)$ | $T : T_A(n, e)$, $P : e \to e$ | $T_A(n, e)$ | 副出力側のみへの後合成 |
| $\mathsf{keep}_k(T)$ | $T : T_A(n, e)$ | $T_A(n + k, e + k)$ | 末尾 $k$ 本の入力をそのまま末尾 $k$ 本の副出力へ通す |
| $\mathsf{case}(T_0, T_1)$ | $T_i : T_A(n, e)$ | $T_A(n + 1, e + 1)$ | 末尾入力を制御線として分岐し、そのまま末尾副出力へ通す |

### 4.6 線形束縛 `bind`

追加の入力幅 $d$・追加の副出力幅 $f$ をもつ $A \to B$ 型クライアント $K$ は、**着信する副出力長 $r$ に依らず一様に** $v : V_A(n, r) \mapsto T_B(n + d, r + f)$ を返す。計画 $T : T_A(n, e)$ への束縛 $\mathsf{bind}(T, K) : T_B(n + d, e + f)$ は計画上の構造再帰で定義される。

$$
\begin{aligned}
 \mathsf{bind}(\mathsf{ret}(v),K)&\to K(v),\\
 \mathsf{bind}(\mathsf{pre}(P,T),K)&\to\mathsf{pre}(P\otimes\mathsf{id}_d,\mathsf{bind}(T,K)),\\
 \mathsf{bind}(\mathsf{post}(T,P),K)&\to\mathsf{post}(\mathsf{bind}(T,K),P\otimes\mathsf{id}_f),\\
 \mathsf{bind}(\mathsf{keep}_k(T),K)&\to\mathsf{keep}_k(\mathsf{bind}(T,K)),\\
 \mathsf{bind}(\mathsf{case}(T_0,T_1),K)&\to\mathsf{case}(\mathsf{bind}(T_0,K),\mathsf{bind}(T_1,K)).
\end{aligned}
\qquad (4)
$$

対構成 $T \boxtimes U$ は $T$ を束縛し次いで $U$ を束縛して対を返す。どちらの成分にも一階性を要求しない。

### 4.7 分解補題 `split`

> **分解補題 (5).** $T : T_{A\triangleleft B}(n, e)$ ならば、構造再帰によって中間幅
> $$m = n - w(A) = e + w(B) \ge 0$$
> をもつ $L : T_A(n, m)$ と $R : T_B(m, e)$ が求まり、合成 $\langle L \mid R\rangle$ は $T$ と同じ意味をもつ。

$(L, R) = \mathsf{split}(T)$、$(L_i, R_i) = \mathsf{split}(T_i)$ とおくと：

$$
\begin{aligned}
 \mathsf{split}(\mathsf{ret}(\langle L\mid R\rangle))&\to (L,R),\\
 \mathsf{split}(\mathsf{pre}(P,T))&\to (\mathsf{pre}(P,L),R),\\
 \mathsf{split}(\mathsf{post}(T,P))&\to (L,\mathsf{post}(R,P)),\\
 \mathsf{split}(\mathsf{keep}_k(T))&\to (\mathsf{keep}_k(L),\mathsf{keep}_k(R)),\\
 \mathsf{split}(\mathsf{case}(T_0,T_1))&\to(\mathsf{case}(L_0,L_1),\mathsf{case}(R_0,R_1)).
\end{aligned}
\qquad (5)
$$

`case` 行では、両枝が同じ型と入力幅 $n_0$ をもつため（内部で異なる閉包や入れ子の `case` を使っていても）中間幅 $n_0 - w(A)$ が一致し、制御線 1 本を前段から中間境界経由で後段へそのまま通すだけで $\mathsf{case}(L_0, L_1) \star \mathsf{case}(R_0, R_1) = \mathsf{case}(L_0 \star R_0, L_1 \star R_1)$ が成り立つ。Lean では `mid A n = n + A.neg - A.pos` であり、`split` の返り値は `Plan A n (mid A n) × Plan B (mid A n) e` 型である。

### 4.8 構造規則

$[L \mid R] := \mathsf{ret}(\langle L \mid R\rangle)$ と記す。

- **両方向の結合律 (6)**：
  - $\mathsf{assocL}(\langle P \mid T\rangle) \to [L \mid [R \mid T]]$（$(L, R) = \mathsf{split}(P)$）、
  - $\mathsf{assocR}(\langle L \mid P\rangle) \to [[L \mid R] \mid T]$（$(R, T) = \mathsf{split}(P)$）。
  左成分が保留中の関数であっても高階文脈であっても制限なく使える。
- **逐次積導入 (7) と交換則**：$[\mathsf{keep}_d(T) \mid \mathsf{keep}_e(U)]$ および $\mathsf{interch}(\langle L\mid R\rangle, \langle M\mid N\rangle) \to [L \boxtimes M \mid R \boxtimes N]$。
- **`letSeq` (8)**：二つの独立クライアント $K, H$ に対し $[\mathsf{keep}_u(\mathsf{bind}(L, K)) \mid \mathsf{keep}_f(\mathsf{bind}(R, H))]$。
- **`expose` (9)**：一階末尾 $F$（$b = w(F)$）をもつ関数 $f : V_{X \multimap (A \triangleleft F)}(n, e)$ から $[\mathsf{ret}(h_f) \mid J]$ を構成する（$h_f : V_{X \multimap A}(n, e+b)$, $J : T_F(e+b, e)$）。後に引数 $v : V_X(d, r)$ が到着すると、$h_f$ は (i) $P = \mathsf{apply}(f, v)$、(ii) $(L, R) = \mathsf{split}(P)$、(iii) $D = \mathsf{read}_F(R)$（$F$ が一階ゆえ負の追加線なし）、(iv) $\mathsf{post}(L, \pi \circ D)$ を返す。負幅となりうる閉包も正の副出力リストによって通常の値として表せる。
- **`await`**：一階左成分 $L$ を読み出して $\mathsf{ret}(\mathsf{quote}_F) \boxtimes R$ に前置する。
- **選択 (10)**：両枝 $T_0, T_1 : T_A(n, e)$ から $[\mathsf{case}(T_0, T_1) \mid J_Q]$（$J_Q : T_Q(e+1, e)$）を返す。

### 4.9 境界：`quote` と `read`

任意の型 $A$ に対し、形式変数 $\mathsf{quote}_A : V_A(a^+, a^-)$ と読出し

$$
\mathsf{read}_A : T_A(n, e) \longrightarrow \{\text{一階命令列 } n + a^- \to a^+ + e\} \qquad (11)
$$

が型帰納法で定義される。`quote_{A ⊸ B}` は引数 $v$ に対して $\mathsf{read}_A(\mathsf{ret}(v))$ を呼び出し $\mathsf{quote}_B$ を返して残りを `keep` で流す形式閉包であり、逆に $\mathsf{read}_{A\multimap B}(\mathsf{ret}(f))$ は境界置換付きで $\mathsf{read}_B(\mathsf{apply}(f, \mathsf{quote}_A))$ である。特に環境シンク `Q ⊸ I` では `quote` が **入力 0 本・副出力 1 本** をもち、適用されるとその引数をその副出力線へ直接流す。Lean では `Val.quote`（文脈は `Env.quote`）と `read : Circ (n + A.neg)` である。

### 4.10 ソース項の評価

`eval(t, ρ)` は導出に対する構造再帰であり、変数・定数・λ 閉包・適用・対・ゲート・構造演算子の各規則を組み合わせて、環境 `ρ` の入力と副出力を過不足なく使う計画を返す。

### 4.11 コマンドとスタック機械

Lean 実装（`Qif/Machine/Rules.lean`, `Qif/Machine/Stack.lean`）は小ステップ遷移を決定的なスタック機械として定式化する。`Cmd` は `eval`, `ap`, `bind`, `invoke`, `split`, `read` の 6 命令（`Val.quote` は純粋関数）、`Client` は `appArg`, `appFun`, `pairL`, `pairR`, `letUnit`, `letPair`, `letSeq`, `await`, `expose`, `assocL`, `assocR`, `interch`, `mux` の 13 継続である。トップレベルプログラムは `normalize t := call (eval t.prep _ (Env.quote (Γ ++ t.zctx))) (fun T => call (read T) ret)` であり、`Prog.exec` / `Qif.normalizeExec` が `defaultFuel = 100000000` で停止まで実行し、`Prog.steps` がステップ数を数える（`--emit stats` の `machine : 10756 step(s)`）。非終状態には一意の次ステップがあり（`Qif.State.step_deterministic`, `Qif.State.step_eq_none_iff`）、任意の高階クライアントの下で実行木に必ず到達する（`Qif.exec_of_runs`）。

### 4.12 機械が停止し正しい理由

残余項の木サイズが減少せず（例：`expose` 閉包が元の $f$ を呼ぶ）単純な構文測度では停止性が言えないため、型に関する単項論理関係（*good* な値と計画）を定義し、**Binding**・**Splitting**・**Boundary**（`quote`/`read`）の三補題を経て**基本補題**（`QifProof/Machine/Good.lean`, `Qif.normalize_runs`）を証明する。並行して、各値・計画に符号付きテンソル証人 $u : W_n \to |A| \otimes W_e$ を対応させ、最弱事前条件補題群（`QifProof/Machine/Witness.lean`, `Spec.lean`, `Sound*.lean`, `Qif.Runs.sound`）により読み出された一階命令列が相対位相まで含めて導出のテンソル表示に厳密一致することを示す。

### 4.13 実験トレース I：右結合律の下で変化する制御

$H = Q \multimap Q$ として開いた項 $c : Q \vdash t = \mathsf{letSeq}(\mathsf{qif}(c; F_0, F_1);\ h.h,\ q.\mathsf{qif}(Uq; G_0, G_1)) : H \triangleleft (H \triangleleft Q)$ に `assocR` を施す。左半分の計画 $H \triangleleft H$ は幅 $0$ でありながら $(1, 1)$ 添字をもち、元の制御 $c$ を受け取って**更新後の制御** $c' = U(c)$ を副出力として後段 $\mathsf{case}_{c'}(G_0, G_1)(y)$ へ渡す。カーネル検証済み実例（`Qif.Test.SeqProgress.traceI_compiles`, `traceI_sem`、$F_0=S, F_1=T, U=H, G_0=X, G_1=Y$）：

```text
qubits: c = q0, x = q1, y = q2          outputs (x', y', c') on [q1, q2, q0]
1  negctrl(q0) s q1        -- case_c(F₀, F₁)(x)
2  ctrl(q0)    t q1
3              h q0        -- c' ← U(c)
4  negctrl(q0) x q2        -- case_c'(G₀, G₁)(y)
5  ctrl(q0)    y q2
```

### 4.14 実験トレース II：未知クライアントを通した `expose`

$D = Q \multimap (Q \multimap Q)$、$f = \lambda x.\,\mathsf{qif}(Ux; F_0, F_1)$ に対し $g : D \multimap Q \vdash \mathsf{await}(\mathsf{letSeq}(\mathsf{expose}(f);\ h.\,g\,h,\ q.\,q)) : Q \otimes Q$ をコンパイルする。$h_f : V_D(0, 1)$ は幅 $-1$ ゆえ入力 0 本・副出力 1 本をもち、形式クライアント $\mathsf{quote}_{D\multimap Q}$ と組み合わさって $D^- = (x, y)$ と $Q^+ = z$ から $(z, c, v)$ を前向きに計算する（構文簡約なしの開項でありながら随伴不要）。カーネル検証：`traceII_compiles`/`traceII_sem` およびクライアント具体化版 `traceIIInst_compiles`/`traceIIInst_sem`。

### 4.15 実験トレース III：コヒーレント選択の内部での分解

`assocL (qif(c; [S | X], [T | Y]))` は `[[S, T] | [[X, Y] | J_Q]]` に変換され、第 1 段 `[S, T]` と第 2 段 `[X, Y]` の両方を通過する制御線 `q0` が最終段まで保持される（`traceIII_compiles`, `traceIII_sem`）。

### 4.16 命令列からフラット回路へ

読出しが生成する前向き命令列 `Circ : Nat → Type`（`id`, `gate`, `swap`, `seq`, `par`, `ctrl` 構成子のみ；逆ゲートなし、`Qif/Machine/Circ.lean`）は `Circ.toCircuit` で構造化回路へ移り（`Qif.Circ.denote_toCircuit`）、さらにフラット低水準化（`Qif/Circuit/Lower.lean`）が物理量子ビットを割り当てて多重制御ゲートへ落とす（`Qif.lower_denote_eq`, `QifProof/Machine/LowerOk.lean`）。スイッチ例では両パイプラインとも **8 量子ビット、18 ゲート（SWAP 6 個）、最大制御数 2** に落ちる（`Qif.Examples.LowerTest.switchSimp_lower`, `switchRaw_lower`）。

---

## 5 非有界 `while` と SWAP クロック操作的意味論

本章は `while` を含むプログラムの実行方式を説明する。理論は `docs/while-progress.tex`（式 (1)–(10)）に従い、実装は `Qif/While/`、証明は `QifProof/While/` にある。

全体を 1 段落で要約するとこうなる：各ループ本体を第 4 章の有限機械で**一度だけ**コンパイルし、再帰呼出を不透明なスロットにした**テンプレート**を得る。実行は**ラウンド**単位で行う。各ラウンドは有限命令列を 1 回走査（sweep）し、未展開の呼出（`wait`）に達した振幅をコヒーレントな位置レジスタへ退避させる。ラウンド末には実行ビット `p₀` だけを測定する。プログラムが返却していなければ、フロンティアに 1 層分のテンプレートを継ぎ足し、待機状態をそのまま引き継いで次のラウンドを開始する。逆算も再起動も行わない。

### 5.1 ループ規則と表示的意味

C モードの型付け規則 (1)：

$$
\frac{\Gamma\,;\,x:X\vdash_C S:\mathsf{Bool}\otimes X\qquad X\ \text{first-order}}
     {\Gamma\,;\,\varnothing\vdash_C \mathsf{while}(x.S):X\multimap X}.
$$

`false` で終了し `true` で $S$ を再実行するため、最後の判定も 1 ステップに数える。`let f = F in embed { … }` と束縛されたループは `qif` の両枝で**単一の論理インスタンス**を共有する一方、閉定義の異なる参照は別々のインスタンスになる。

**表示的意味 (2)。** `false`/`true` 枝の CP 写像を $B, D : X \to X$ とおくと和 $B+D$ はトレース非増加であり、意味は最小不動点

$$
\llbracket \mathsf{while}(x.S)\rrbracket = \mu L.\,(B + L\circ D) = \sum_{r\ge0} B\circ D^{r}
$$

となる。非返却確率には入れ子内の損失と無限継続の両方が寄与する。

### 5.2 ラウンドが数えるもの：次数付きループ方程式

形式コスト変数 $u$ を用いてプログラムのチャネルを次数付き級数 $C_M(u) = \sum_{k\ge0} u^k C_{M,k}$ に展開する。$C_{M,k}$ は**ちょうど $k$ 回のループ本体進入**を経て返却する部分である。ループはコスト級数 $B(u), D(u)$ に対して

$$
W(u) = u\,B(u) + u\,W(u)\,D(u),
\qquad W_0 = 0,\qquad W_{k+1} = B_k + \sum_{i+j=k} W_i\,D_j
\qquad (3)
$$

を満たす。終了時の進入も入れ子内側の進入も各 1 コスト（1 ラウンド）を消費するため、無ループはラウンド 0、即終了ループはラウンド 1、直列 2 ループや入れ子ループはラウンド 2 から返却質量が現れる。Lean（`QifProof/While/GradedLoop.lean`）では `whileLoop_fixpoint`, `whileLoop_unique`, `whileLoop_const`, `returnLe_const`, `telescoping_eq`, `telescoping_le` として証明されている。

### 5.3 テンプレートとスロット

非循環の大域定義を実体化展開した上で、各最外ループ出現を区別されたスロット $i : X_i \multimap X_i$ へ置換して**ルートテンプレート**を作り、各ループには 1 ステップテンプレート

$$
\lambda x.\ \mathsf{let}\ (b,y)=S[x]\ \mathsf{in}\ \mathsf{cif}\ b\ \mathsf{then}\ \mathsf{call}_{\rm next}(y)\ \mathsf{else}\ y
\qquad (4)
$$

を作る。実装（`Qif/While/Template.lean`）では `Term.renum` が最外ループにスロット番号を振り、`stepTerm` が (4) を構築し（`next` はスロット `0`、本体内ループは子スロット `1 … m`）、`compileStep` と `compileWhile` がルートおよび各テンプレートを `Qif.pipeline`（`Qif.normalizeExec` 使用）＋`Qif.lower`＋`homeFixup`（状態を `nIn … nIn+w-1` の両端に保つ SWAP 修正）で有限コンパイルする。各テンプレートは展開回数に依らず**一度だけ**コンパイルされる。

### 5.4 私的レジスタソートとレジスタ補題

スロット展開後に環境ブロックが大きくなっても既存のゲートやガードやデータ位置が変わらないことはパラメトリック性（**レジスタ補題**、`docs/while-progress.tex` pp. 4–5）で保証される：子スロット $i$ ごとに私的ソート $E_i$ を導入してポート数をソート別自由アーベル群で勘定すると、どの有限ブロックを後から $E_i$ に挿し替えても既存の指令列はそのまま有効であり続ける。

### 5.5 論理呼出アドレス `a` と物理サイト `p_j`

| 識別子 | 指す対象 | 所有物 | `qif` の両枝で共有するか |
|---|---|---|---|
| **論理アドレス** `a` | 1 個のソース呼出（ある深度における束縛済みループ 1 個） | その呼出の環境レジスタ（コイン、`α`、`ζ`、私的ブロック） | **共有する**：両枝のコピーが同じレジスタに作用 |
| **物理サイト** `j` | 生成された命令列上のスロット命令 1 箇所 | 待機ビット `p_j` | **共有しない**：出現ごとに固有のビット |

実装（`Qif/While/Clock.lean`）では `Frontier.addr`（`Block.addr`）が `List Nat` 型の論理アドレスであり、`extend` が `frontierAddrs` と `allocate` で**異なる論理アドレスごとに 1 個の環境ブロック**を辞書順で割り当て、`rewrite` で**待機出現ごとに新鮮な物理サイト `j`** を割り当てる。

### 5.6 リストの成長：遅延 1 層展開

各有限テンプレートを平坦化し、`mux` の制御リテラルをガード $g$ として全命令へ継承させる。初期リスト $L_0$ から $L_{n+1}$ を作る際、現在の未展開フロンティア（深さ $n+1$）を左から右へ 1 度だけ書き換える：

$$
\underbrace{\mathsf{wait}_j^g\{a\}}_{\text{未展開}}
\quad\Longrightarrow\quad
\underbrace{\mathsf{wait}_j^g}_{\text{サイト } j\text{ を保持}}\ \cdot\ \mathrm{guard}_g(\mathrm{body}(a)).
\qquad (5)
$$

既存の待機サイト番号は決して変わらず、同じパスで新たに生じたフロンティアはそのパスでは展開しない。証明では待機命令に遅延多項式 $D_g(z) = (I - P_g) + zP_g$ (6) を割り当てて転送多項式 $U_n(z)$ を作る。

### 5.7 ワンホット位置レジスタと走査（sweep）

位置レジスタは実行ビット $p_0$（`|0⟩_pos` で $p_0 = 1$ が「実行中」）とサイト別待機ビット $p_1, \dots, p_J$ からなり、各基底成分でちょうど 1 ビットだけが高い（**one-hot**、位置の量子重ね合わせは許される）。1 回の**走査（sweep）**はリスト $L_r$ を左から右へ 1 回通り各命令を規則 (8) でゲートへ変換する：

$$
\begin{array}{ccl}
   G^g\text{（データゲート）} &\longmapsto& p_0=1 \text{ かつ } g\text{ を条件とする } G,\\[2pt]
   \mathsf{wait}_j^g &\longmapsto& g\text{ のみを条件とする }\mathrm{SWAP}(p_0,p_j).
\end{array}
\qquad (8)
$$

**`wait` が $p_0 = 1$ を制御に付けない理由**が要である。これにより 1 個の制御 SWAP が同時に **(1) 捕捉**：$p_0=1$ かつ $g$ の実行振幅を $p_j$ へ退避し、**(2) 解放**：前ラウンドから $p_j$ で待っていた振幅を即座に $p_0$ へ戻して直後の命令から再開させる。他のサイトで待機中の振幅は $p_0=0$ かつ $j \neq k$ なので一切影響を受けず、すでに通過した接頭辞がやり直されることもない。Lean では `QifProof/While/Clock.lean` の `ctrlGate_preserves_oneHot`, `waitGate_preserves_oneHot`, `sector_ctrlGate_wait`, `sector_waitGate_other`, `ctrlGate_unitary`, `waitGate_unitary` がこれらを証明する。

### 5.8 唯一の測定：各ラウンド末の `p₀`

走査の最後に計算基底で **$p_0$ のみ**を測定する。結果 `1` なら環境と位置レジスタを捨ててデータ結果を返し、結果 `0` なら（非正規化の）待機状態全体を保ったままフロンティアを規則 (5) で 1 層展開して次のラウンドへ進む。どの $p_j$ や環境記録も決して測定しない。Lean（`QifProof/While/Progress.lean`）では相 `MachinePhase`（`scan | measureP0 | extend`）、決定的遷移 `DetStep`、測定遷移 `MeasureStep`、整形式性 `ConfigWF` を定義している。

### 5.9 なぜ SWAP が多項式の係数を 1 つ取り出すのか

リストの第 $i$ 命令直後に実行セクタ $p_0=1$ に乗っているデータベクトルを $a_i(r)$（前ラウンドまでに未返却、非正規化）とおくと、一意サイト $j$・ガード射影 $P$ の待機命令において、サイト $j$ に待っていた前ラウンドの $P a_{i-1}(r-1)$ と今回通過する $(I-P)a_{i-1}(r)$ が実行ワイヤ上で**コヒーレントに足し合わされ**、基本漸化式 (9) と転送等式 (10) が成り立つ：

$$
a_i(r) = (I-P)\,a_{i-1}(r) + P\,a_{i-1}(r-1) \qquad (9), \qquad
a_m(r) = [z^r]\,U_L(z)\,v \qquad (10).
$$

Lean：`ClockInstr.swapClock_recurrence`, `ClockInstr.aAfter_eq_transferPoly`, `ClockInstr.roundReturned_eq_transferPoly`。

### 5.10 なぜ遅延展開は厳密か

> **最速到着補題 (`earliest_arrival`).** 深さ $d$ の待機サイトはラウンド $d-1$ より前に捕捉されず、その SWAP 後（解放側）はラウンド $d$ より前に実行されない。
> **展開保存定理 (`unfolding_preservation`).** 境界深さが $\ge n+1$ の木を展開した $L_{n+1}$ でのラウンド $0 \dots n$ の実行・待機状態および返却振幅は、補助レジスタ埋め込み `embedState` の下で $L_n$ のそれらと**状態ベクトル全体として**厳密一致する。

（`QifProof/While/Unfold.lean`）

### 5.11 Progress と Adequacy

- **印付き dilation 補題 (7)**（`marked_dilation_channel`, `Adequacy.lean`）：$[z^k]\,U_n(z)\,J_n$ を二重化してから環境 $E$ をトレースアウトすると $C_{M,k}$ に一致し、異なる次数間の交差項は消える。
- **Progress**（`Progress.lean`）：`measurement_completeness`（$P_{\rm halt}^\dagger P_{\rm halt} + P_{\rm cont}^\dagger P_{\rm cont} = I$）、`trace_haltReturn_add_contState`、`scan_reaches_measureP0`、`while_operational_progress`、そして返却確率が 0 のラウンドでも止まらない `zero_halting_still_progresses`。
- **Adequacy**（`Adequacy.lean`）：一階定数ステップのループ鎖について `loopChain_roundChannel_eq_whileLoop`、`returnLe_eq_gradedSum`（$\mathrm{Return}_{\le n} = \sum_{k=0}^n C_{M,k}$）、`operational_trace_telescoping`、`returnLe_monotone_loewner`、`returnInf_leastFixpoint` が成立する。また未返却残留確率は $\Pr_\rho[\text{pending after }n] = 1 - \sum_{r=0}^n \mathrm{Tr}(C_{M,r}(\rho))$ である。

### 5.12 ラウンドを追う：ループの量子 SWITCH

`while_switch.qif`（§1.1）を入力 $|+\rangle_c|0\rangle_x$ で実行すると、$r$ 回継続してコスト $r+1$ で返却する成分の Kraus 演算子は $K_r = 2^{-(r+1)/2}(P_0 \otimes ZX^r + P_1 \otimes X^r Z)$ であり、奇数ラウンドでは制御が $|+\rangle$、偶数ラウンドでは $|-\rangle$ に揃うため $P(+ \mid \text{returned}) \to 2/3$ となる。

`lake exe qifc examples/while_switch.qif --rounds 7 --emit sim --input "+0"` の実測出力（`ret.1` が制御 `c`、`ret.0` が標的 `x`）：

```text
Halting statistics (p[0] = 1 at the end of the sweep of round r):
  round  P(return in r)    P(returned by r)    pending after r
  0      0 ≈ 0.000000      0 ≈ 0.000000        1 ≈ 1.000000
  1      1/2 ≈ 0.500000    1/2 ≈ 0.500000      1/2 ≈ 0.500000
  2      1/4 ≈ 0.250000    3/4 ≈ 0.750000      1/4 ≈ 0.250000
  3      1/8 ≈ 0.125000    7/8 ≈ 0.875000      1/8 ≈ 0.125000
  4      1/16 ≈ 0.062500   15/16 ≈ 0.937500    1/16 ≈ 0.062500
  5      1/32 ≈ 0.031250   31/32 ≈ 0.968750    1/32 ≈ 0.031250
  6      1/64 ≈ 0.015625   63/64 ≈ 0.984375    1/64 ≈ 0.015625
  7      1/128 ≈ 0.007813  127/128 ≈ 0.992188  1/128 ≈ 0.007813

Partial sums P(returned by round r ∧ output qubit = +):
  round  ret.0    ret.1
  0      0        0
  1      1/4      1/2
  2      3/8      1/2
  3      7/16     5/8
  4      15/32    5/8
  5      31/64    21/32
  6      63/128   21/32
  7      127/256  85/128

Conditional on returning by round 7 (divide by 127/128):
  ret.0 (q[1], the same physical qubit as input x): P(0 | returned) = 85/127 ≈ 0.669291    P(+ | returned) = 1/2 ≈ 0.500000
  ret.1 (q[0], the same physical qubit as input c): P(0 | returned) = 1/2 ≈ 0.500000    P(+ | returned) = 85/127 ≈ 0.669291
```

偶数上限（たとえば `--rounds 8`）では停止質量 $1-4^{-m}$、停止かつ `+` 質量 $\tfrac23(1-4^{-m})$ により `P(+ | returned) = 2/3` が厳密に成り立つ。

### 5.13 その他のベンチマーク：2 ループ、入れ子、部分発散

- **2 ループ SWITCH**（`examples/while_two.qif`）：独立なフェアコインループ $F$（$X$）と $G$（$Z$）の組。ラウンド 2 から返却が始まり、極限の `P(+) = 8/9`。`lake exe qifc examples/while_two.qif --rounds 5 --emit sim --input "+0"` の実測：ラウンド 0〜5 の `P(returned by r)` は `0, 0, 1/4, 1/2, 11/16, 13/16`、制御 `ret.1` の累積 `P(returned ∧ +)` は `0, 0, 1/4, 1/2, 5/8, 3/4`。
- **入れ子ループ**（`examples/while_nested.qif`）：停止質量母関数 $w(u) = u^2/(4 - 2u - u^2)$ の係数 `0, 0, 1/4, 1/8, 1/8` に一致（§6.11 に `--rounds 4 --emit sim --input "0"` の完全出力）。
- **部分発散**（`CheckWhileClock.lean` / `python/check_while_clock.py` の `mixed`）：古典コインが `0` なら即返却し `1` なら無限継続するループに入る。ラウンド 0 で `1/2` 停止し、以後は返却質量 0 のまま `pending = 1/2` で進行を続ける（`zero_halting_still_progresses`）。

| ベンチマーク（ラウンド 8） | 停止質量 | 待機残留 | 停止かつ `+` | 極限 `+` | Lean 定理 |
|---|---|---|---|---|---|
| `F` と `Z` の SWITCH | `255/256` | `1/256` | `85/128` | `2/3` | `switch_totals_8` |
| 2 ループ SWITCH | `247/256` | `9/256` | `55/64` | `8/9` | `two_totals_8` |
| 入れ子ループ | `201/256` | `55/256` | — | — | `nested_totals_8` |
| 部分発散 `mixed` | `1/2` | `1/2` | — | — | `mixed_totals_8` |

### 5.14 待機サイトの測定が干渉を壊す実験

ラウンド 0 の後に位置レジスタ全体を測定すると（どのサイトで待機しているかを見分けると）両腕の順序が暴露されて干渉が消滅し、制御 `ret.1 = +` の確率は `255/512 → 1/2` に低下する（`switch_measured_wait_lt_unmeasured` で $255/512 < 85/128$ を証明）。`qifc` では `--measure-sites` フラグがこの実験を実行する。`lake exe qifc examples/while_switch.qif --rounds 8 --measure-sites --emit sim --input "+0"` はヘッダに `destructive experiment: the whole position register is measured after round 0 (which wait site), which removes the interference between the sites` と出力し、`ret.1` の累積 `+` 質量が `85/128` から `255/512`（`P(+ | returned) = 1/2`）へ落ちることを確認する（`lake exe smoke` も同様）。

### 5.15 実装契約

この方式の実装が守るべき契約（`docs/while-progress.tex` 最終ページ）：ソース境界では一階状態の C モード `while` と非捕捉・非有界再帰禁止、コンパイル境界では副出力付き有限機械によるテンプレート単位の 1 回コンパイルと論理環境ブロック・サイト番号・親ガード継承の保存、実行境界では `p₀` と `p_j` の位置レジスタ上の有限走査と `p₀` のみの測定である。三つの独立な証明義務（レジスタ補題 §5.4、次数一致 §5.11、待機状態の拡張保存 §5.10）がこれらを支えている。

---

## 6 OpenQASM 3.0 合成・可視化・厳密シミュレータ

### 6.1 `qifc` コマンドライン

```text
qifc [--dialect new|qcqc|lics] [--no-simplify] [--budget N]
     [--emit ir|flat|qasm3|qasm2|viz|svg|stats|sim] [--input SPEC] [--width N]
     [--rounds R] [--measure-sites] [--out FILE] (FILE.qif | --example switch)
```

| オプション | 既定値 | 意味 |
|---|---|---|
| `FILE.qif` | | 入力ソース（ちょうど 1 つ） |
| `--example switch` | | 組み込みの `examples/switch.qif` を使う |
| `--dialect new\|qcqc\|lics` | ファイル内 `#dialect`、なければ `new` | 表層方言の上書き（§3.10） |
| `--no-simplify` | 単純化あり | β/mux 単純化を省略 |
| `--budget N` | `4096` | 単純化のサイズ予算 |
| `--emit ir\|flat\|qasm3\|qasm2\|viz\|svg\|stats\|sim` | `qasm3` | 出力形式を選択（下記各節） |
| `--input SPEC` | | `--emit sim` の入力状態指定 |
| `--width N` | `100` | `--emit viz` の最大行幅 |
| `--rounds R` | `4`（`while` 時） | `while` を含むプログラムの展開・実行ラウンド上限 `0 … R`（§6.11） |
| `--measure-sites` | オフ | `--emit sim`（`while` 時）でラウンド 0 後に位置レジスタを測定する破壊実験（§5.14） |
| `--out FILE` | 標準出力 | 指定ファイルへ出力 |
| `--help` | | 使用法を表示 |

終了コード：`0` 成功、`1` コンパイル・低水準化・I/O エラー、`2` コマンドライン構文エラー。

### 6.2 ワイヤの配置と役割

| 役割 | タグ | 意味 |
|---|---|---|
| プログラム入出力 | `prog` | `main` の引数名（`c`, `x` など）と返り値（`ret`, `ret.0`, …） |
| 環境入力 | `alpha` | $|1\rangle$ に準備（`reset; x`） |
| 環境シンク | `zeta` | 末尾で破棄（トレースアウト）；**測定・検査しない** |
| 準備量子ビット | `zero` | `z0, z1, …`、$|0\rangle$ に準備して回路に消費される |

入力は $\Gamma^{\sharp+} \mid \alpha \mid A^{\sharp-} \mid z$、出力は $\Gamma^{\sharp-} \mid \zeta \mid A^{\sharp+}$ の順である。ワークレジスタも閉包アンシラも存在しないため「クリーンに戻す」必要はない。`while` を含む場合はこれに位置レジスタ `p[0]`（$|1\rangle$ 開始、各ラウンド末に測定）と `p[1..J]`（$|0\rangle$ 開始、非測定）が加わる。

### 6.3 OpenQASM 3 出力の読み方

`lake exe qifc examples/switch.qif`（または `--emit qasm3`）を実行すると次を出力する（抜粋）：

```text
OPENQASM 3.0;
include "stdgates.inc";

// Generated by qifc, the Qif compiler, from its verified flat lowering (Qif.lower_denote_eq).
// source: examples/switch.qif
// program type: (Q ⊗ Q) ⊸ Q ⊗ Q
// pipeline: dilate → simplify → compile → lower
// 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate.
…
qubit[8] q;

let prog_in_c = q[6];
let prog_in_x = q[7];
let prog_out_ret_0 = q[2];
let prog_out_ret_1 = q[6];

// alpha: environment inputs, prepared in |1>.
reset q[0]; x q[0]; … reset q[5]; x q[5];

// Gates (18), in execution order:
negctrl @ h q[6], q[7];
negctrl @ cx q[6], q[7], q[0];
negctrl @ negctrl @ x q[6], q[7], q[1];
negctrl @ negctrl @ swap q[6], q[7], q[1], q[2];
…
ctrl @ h q[6], q[2];
```

`q[0..2]` が常に `Dx`、`q[3..5]` が常に `Dz` の環境であり、両腕（1–10 番の `negctrl @ q[6]` 群と 11–18 番の `ctrl @ q[6]` 群）で同じ環境量子ビットを共有していることが読み取れる。逆ゲート（`U†`）は一切現れない（`Qif.pipeline_gates`）。定数ケットや注入がある `examples/bell.qif` では `z0, z1` が `zero` ロールとして `reset` される。

### 6.4 OpenQASM 2 出力

`--emit qasm2` は `qelib1.inc` 上で各フラットゲートを `cx, cy, cz, ch, ccx, cu1, ry`（必要なら 3 制御 `x` のために 1 本のアンシラ `anc[0]` を使用）へ厳密分解する。サポート対象外の多重制御、および**適応的なラウンド分岐 `if (halted == 0)` と途中測定を必要とする `while` プログラム**では `--emit qasm3` を促すエラーを返す。

### 6.5 フラット回路一覧

`--emit flat` は検証済み `FlatCircuit`（`Qif.lower_denote_eq` の対象）を `inputs [...]`、`outputs [...]`、ワイヤ役割コメント、および実行順ゲート列として出力する。

### 6.6 統計

有限プログラムに対する `--emit stats` は `type`, `parameters`, `pipeline`, `neg. cuts`, `machine`（`Prog.steps`）, `IR nodes`, `IR records`, `preparation`, `environment`, `flat`, `controls` を出力する（§2.4）。`--no-simplify` との比較により、負のカットポート（SWITCH では `4` → `0`）やステップ数への単純化の効果を確認できる（`flat` はどちらも同じ 8 量子ビット・18 ゲート）。

### 6.7 IR 一覧

`--emit ir` は elaborate 済みプログラム（`-- elaborated program`）、dilation（と単純化）後の Q モード本体（負のカットポート数付き）、コンパイル済み命令木サイズを出力する。

### 6.8 回路の可視化

`--emit viz` は `Qif/Viz.lean` による Unicode テキスト回路図、`--emit svg` は独立 SVG を出力する（`●`/`○` が正・負制御、`⊕` が制御 X 標的、`× ×` が SWAP、`» «` が `--width N` による折返し）。`examples/choose_gate.qif` の出力：

```text
Qif circuit diagram: 2 qubits, 2 gates (0 swaps), at most 1 control(s) per gate
source: examples/choose_gate.qif
program type: (Q ⊗ Q) ⊸ Q ⊗ Q
pipeline: dilate → simplify → compile → lower

gates 1–2 of 2
q0  prog c ───○───●── prog ret.1
              │   │
q1  prog x ──[H]──⊕── prog ret.0
```

### 6.9 厳密シミュレータ

`Qif/Algebra/QOmega.lean` は円分体 $\mathbb{Q}(\zeta_8)$（$\omega = e^{i\pi/4}$, $a + b\omega + c\omega^2 + d\omega^3$）の厳密演算を提供する。引数なしの `--emit sim` は疎シミュレータ（`Qif/Sim.lean`、`Qif.Sim.run_spec` で証明済み）により $(d_{\rm In}d_{\rm Out})\times(d_{\rm In}d_{\rm Out})$ の Choi 行列を出力し、`(Q ⊗ Q) ⊸ Q ⊗ Q` 型の場合は入力 $|+\rangle|0\rangle$ に対する制御の $P(+)$（SWITCH では `3/4`）を併記する。

### 6.10 指定入力でのシミュレーション：`--emit sim --input SPEC`

`SPEC` にはプログラム入力各量子ビットに対する `0`, `1`, `+`, `-`（ビッグエンディアン順）または `#k`、無入力プログラムに対する `""` を指定する。出力状態 $\rho_{\rm out}$、計算基底確率、各出力量子ビットの Z/X 周辺分布、Choi 行列経由の厳密照合結果が表示される（例：`examples/switch.qif --emit sim --input "+0"` で `ret.1` の `P(+) = 3/4`）。

### 6.11 `while` を含むプログラム：`--rounds R`

`while` を含むプログラムに対して `qifc` は第 5 章のパイプライン（`Qif/While/`）を実行する：`Term.renum` でルートとループテンプレートを抽出し、`compileStep`/`compileWhile` が各テンプレートを `Qif.pipeline`＋`Qif.lower`＋`homeFixup` でコンパイルし、`unfold` が `--rounds R`（既定 `4`）まで展開し、`Qif/While/Emit.lean` が出力・厳密シミュレーションを行う（`qasm2` のみ非対応）：

| ターゲット | `while` プログラムに対する出力 |
|---|---|
| `qasm3` | 適応的 OpenQASM 3：ラウンドごとのブロックと末尾の `halt_r = measure p[0];` |
| `flat` | クロックリスト `L_R`、ワイヤ役割、環境ブロック一覧、各ラウンドの規模 |
| `stats` | ルート回路、テンプレート群、各ラウンド `L_r` の規模、`p`/`q` 量子ビット数、環境ブロック数、走査ゲート総数 |
| `viz`, `svg` | 各ラウンドのクロック回路図（待機 SWAP と末尾の `p0` 測定付き） |
| `sim` | ラウンドごとの厳密停止統計と累積返却密度行列（`--measure-sites` 対応） |
| `ir` | elaborate 済みプログラム、ルートテンプレート、および `call0`, `call1`, … スロット付きループテンプレート |

#### クロックプログラムの読み方

`lake exe qifc examples/while_switch.qif --rounds 1 --emit qasm3` の実測出力（冒頭コメントヘッダ略）：

```text
qubit[5] p;
qubit[6] q;
bit halted = 0;
bit halt_0;
bit halt_1;

let prog_in_c = q[0];
let prog_in_x = q[1];
let prog_out_ret_0 = q[1];
let prog_out_ret_1 = q[0];

// clock: start running
reset p;
x p[0];

// loop environment blocks start in |0>.
reset q[2];
reset q[3];
reset q[4];
reset q[5];

// ===== round 0 =====
// sweep of L_0: 4 instructions (2 data gates, 2 waits, 2 frontier)
negctrl @ swap q[0], p[0], p[1];
ctrl @ negctrl @ z p[0], q[0], q[1];
ctrl @ ctrl @ z p[0], q[0], q[1];
ctrl @ swap q[0], p[0], p[2];
halt_0 = measure p[0];
halted = halt_0;

// ===== round 1 =====
if (halted == 0) {
  // unfold: new environment blocks of round 1
  //   [1] (template 0): q[2..5]
  x q[2];
  x q[3];
  x q[4];
  x q[5];
  // sweep of L_1: 20 instructions (16 data gates, 4 waits, 2 frontier)
  negctrl @ swap q[0], p[0], p[1];
  ctrl @ negctrl @ x p[0], q[0], q[3];
  ctrl @ negctrl @ h p[0], q[0], q[3];
  ctrl @ negctrl @ cx p[0], q[0], q[3], q[2];
  ctrl @ negctrl @ negctrl @ x p[0], q[0], q[3], q[4];
  ctrl @ negctrl @ negctrl @ swap p[0], q[0], q[3], q[4], q[5];
  ctrl @ negctrl @ ctrl @ x p[0], q[0], q[3], q[1];
  negctrl @ ctrl @ swap q[0], q[5], p[0], p[3];
  ctrl @ negctrl @ swap p[0], q[0], q[4], q[3];
  ctrl @ negctrl @ z p[0], q[0], q[1];
  ctrl @ ctrl @ z p[0], q[0], q[1];
  ctrl @ swap q[0], p[0], p[2];
  ctrl @ ctrl @ x p[0], q[0], q[3];
  ctrl @ ctrl @ h p[0], q[0], q[3];
  ctrl @ ctrl @ cx p[0], q[0], q[3], q[2];
  ctrl @ ctrl @ negctrl @ x p[0], q[0], q[3], q[4];
  ctrl @ ctrl @ negctrl @ swap p[0], q[0], q[3], q[4], q[5];
  ctrl @ ctrl @ ctrl @ x p[0], q[0], q[3], q[1];
  ctrl @ ctrl @ swap q[0], q[5], p[0], p[4];
  ctrl @ ctrl @ swap p[0], q[0], q[4], q[3];
  halt_1 = measure p[0];
  halted = halt_1;
}
```

すべての通常ゲートが先頭に `p[0]` 制御を持つのに対し、待機 `swap` には `p[0]` 制御がなく、かつラウンド 1 で展開された単一論理ブロック `[1] = q[2..5]` を `q[0] = 0` 腕（サイト `p[3]`）と `q[0] = 1` 腕（サイト `p[4]`）の両方が共有している点がコード上に直接現れている。各ラウンド末の測定は `halt_r = measure p[0];` だけである。

#### フラットリスト・統計・シミュレーション

`lake exe qifc examples/while_switch.qif --rounds 4 --emit stats` の実測出力：

```text
type        : (Q ⊗ Q) ⊸ Q ⊗ Q
parameters  : c, x
pipeline    : dilate → simplify → compile (root and loop templates) → lower → unfold → SWAP clock
root        : 2 qubits, 4 gates (0 swaps), at most 1 control(s) per gate; 0 α, 0 ζ, 0 zero
templates   : 1
  template 0: state Q (1 qubit(s)), 4 α + 0 zero input(s) per instance, 8 gates, 1 slot(s) {0 → template 0}
rounds      : 0 … 4
  L_0: 4 instructions (2 data gates, 2 waits, 2 frontier), 2 data qubits, 2 wait site(s)
  L_1: 20 instructions (16 data gates, 4 waits, 2 frontier), 6 data qubits, 4 wait site(s)
  L_2: 36 instructions (30 data gates, 6 waits, 2 frontier), 10 data qubits, 6 wait site(s)
  L_3: 52 instructions (44 data gates, 8 waits, 2 frontier), 14 data qubits, 8 wait site(s)
  L_4: 68 instructions (58 data gates, 10 waits, 2 frontier), 18 data qubits, 10 wait site(s)
qubits      : 11 position (p) + 18 data (q) = 29
env blocks  : 4 (one per logical call address)
sweep gates : 180 in all rounds (+ 5 measurement(s) of p[0])
```

`lake exe qifc examples/while_nested.qif --rounds 4 --emit sim --input "0"` の実測全出力：

```text
Exact simulation of the clocked program, rounds 0 … 4 (SWAP clock; arithmetic in ℚ(ζ₈) = ℚ(√2, i)).
program inputs  : arg (q[0])
input state     : |0⟩
program outputs : ret (q[0], the same physical qubit as input arg)
clock           : p[0] running, 25 wait site(s) by round 4; each round sweeps L_r and measures p[0] only
environment     : root 0 α / 0 ζ / 0 zero; 10 loop environment block(s) (one per logical call address)

Halting statistics (p[0] = 1 at the end of the sweep of round r):
  round  P(return in r)  P(returned by r)  pending after r
  0      0 ≈ 0.000000    0 ≈ 0.000000      1 ≈ 1.000000
  1      0 ≈ 0.000000    0 ≈ 0.000000      1 ≈ 1.000000
  2      1/4 ≈ 0.250000  1/4 ≈ 0.250000    3/4 ≈ 0.750000
  3      1/8 ≈ 0.125000  3/8 ≈ 0.375000    5/8 ≈ 0.625000
  4      1/8 ≈ 0.125000  1/2 ≈ 0.500000    1/2 ≈ 0.500000

Returned state of the program outputs, summed over rounds 0 … 4 (unnormalised; trace = P(returned by round 4)):
       |0⟩  |1⟩
  |0⟩  3/8  0
  |1⟩  0    1/8
trace = 1/2 ≈ 0.500000

Marginals of each output qubit, jointly with returning by round 4 (Z basis: P(0), P(1); X basis: P(+), P(−)):
  ret (q[0], the same physical qubit as input arg):
    Z basis: P(0) = 3/8 ≈ 0.375000    P(1) = 1/8 ≈ 0.125000
    X basis: P(+) = 1/4 ≈ 0.250000    P(−) = 1/4 ≈ 0.250000

Partial sums P(returned by round r ∧ output qubit = +):
  round  ret
  0      0
  1      0
  2      1/8
  3      3/16
  4      1/4

Conditional on returning by round 4 (divide by 1/2):
  ret (q[0], the same physical qubit as input arg): P(0 | returned) = 3/4 ≈ 0.750000    P(+ | returned) = 1/2 ≈ 0.500000

Checks:
  P(returned by round 4) + pending mass = 1 (pending mass 1/2, computed from the pending state)
```

### 6.12 カーネル検証済み `while` ベンチマークと `lake exe smoke`

§5.13 の 4 ベンチマーク（`switch`, `two`, `nested`, `mixed`）は `QifProof/While/CheckWhileClock.lean` でラウンド 8 まで `decide +kernel` 検査され、`examples/while_*.qif` 上の表層→クロックパイプライン全体も `QifProof/Test/While.lean` で検査される。さらに `lake exe smoke` が有限 SWITCH・16 回帰・ラウンド 8 の `while` SWITCH を一括検査する。

```text
while SWITCH (rounds 0..8): halted = 255/256, pending = 1/256, P(+ ≤ 8) = 85/128, P(+ | returned) = 2/3, measured-sites P(+ ≤ 8) = 255/512
```

### 6.13 レシピ集

| 用途 | コマンド |
|---|---|
| OpenQASM 3 へコンパイル | `lake exe qifc prog.qif > prog.qasm` |
| OpenQASM 2 へコンパイル（有限のみ） | `lake exe qifc prog.qif --emit qasm2 > prog.qasm` |
| elaboration と IR の確認 | `lake exe qifc prog.qif --emit ir` |
| 単純化の効果の比較 | `--emit stats` を `--no-simplify` 有無で比較 |
| Choi 行列・単一入力の厳密検査 | `--emit sim` または `--emit sim --input "+0"` |
| 回路図（端末／SVG） | `--emit viz`（幅指定 `--width 60`）または `--emit svg --out c.svg` |
| `while` を 5 ラウンド展開して出力 | `lake exe qifc loop.qif --rounds 5 > loop.qasm` |
| `while` の停止速度と状態を確認 | `lake exe qifc loop.qif --rounds 10 --emit sim --input "0"` |
| 待機サイト測定による干渉破壊実験 | `lake exe qifc examples/while_switch.qif --rounds 8 --measure-sites --emit sim --input "+0"` |
| 有限および `while` スモーク全体を実行 | `lake exe smoke` |
| LICS 論文／QC-QC 規約へ切替 | `--dialect lics` または `--dialect qcqc` |

---

## 7 形式証明ガイド

### 7.1 `QifProof/` の構成

コンパイラ本体（`Qif/`）は定義と実行可能コードのみを含み、すべての証明は `QifProof/` に置かれる（外部ライブラリおよび Mathlib は一切不使用）。カーネル評価テストはすべて `decide +kernel` / `rfl` のみを使い、`native_decide`・`sorry`・独自 `axiom` は一切ない。

| ディレクトリ | 内容 |
|---|---|
| `QifProof/Algebra/` | スカラー有限和（`Sum.lean`） |
| `QifProof/Linear/` | 基底ベクトル、行列（積・随伴・Kronecker・ユニタリ性）、ブロック・多重制御、直和、置換 |
| `QifProof/Circuit/` | ゲートユニタリ性（`Gate`）、構造化回路の意味論（`Semantics`）、位相厳密 `Mux`、低水準化（`Lower`） |
| `QifProof/Semantics/` | 純粋意味論（`Pure`）、単純化保存（`Simplify`）、CPM と dilation 妥当性（`CPM`, `Adequacy`） |
| `QifProof/Dilate.lean`, `Sim.lean` | dilation 型付け（`dilate_typed`, `dilate_quantum`）、疎シミュレータの等価性 |
| `QifProof/Machine/` | 副出力機械：証人テンソル、規則健全性、論理関係と停止性、決定性、準備パス、主定理群（§7.4） |
| `QifProof/While/` | `while` 計算と SWAP クロック・展開・progress・妥当性・実装ブリッジ・ベンチマーク（§7.6） |
| `QifProof/Test/` | カーネル検査済みテスト（`SeqProgress`, `Switch`, `SwitchAdequacy`, `Lower`, `Frontend`, `Regression`, `While`） |
| `QifProof/Audit.lean` | すべての主定理とテストに対する `#print axioms` 監査（§7.9） |

### 7.2 スカラー・行列・回路

`QOmega.instCommRing`/`normSq_nonneg`, `Mat.adj_*`, `Mat.Unitary.*`, `Gate.unitary`, `Circuit.denote_unitary`/`denote_ctrl`, `muxGate_apply`/`muxGate_plus`, `lower_run`/`lower_denote_eq`, `Sim.run_spec`/`apply_eq_denote`。随伴（`Mat.adj`）は仕様記述側（ユニタリ性と CPM 意味論）にのみ現れ、回路構成側には一切現れない。

### 7.3 項・単純化・dilation

`dilate_typed`, `dilate_quantum`, `Program.dilated_quantum`, `denoteQ_simplify`, `sem_simplify`, `cpm_dilateM`, `cpm_eq_dilate`。

### 7.4 副出力機械の証明一覧（`QifProof/Machine/`）

| ファイル | 役割 | 主な定理 |
|---|---|---|
| `Bits.lean` | 割当のビット列と和 | `bits` の分割・結合補題 |
| `Circ.lean` | 任意 `[GateInterp K]` 上の命令列意味論 | `Circ.amp`、合成・並列・置換補題 |
| `Witness.lean` | 値・計画の証人テンソル | `Val.W_quote`, `Env.W_quote`, `seqIntro_W`, `Env.split_spec` |
| `Spec.lean`, `Sound*.lean` | 各機械コマンドの最弱事前条件 | `Runs.sound`, `evalRule_wp`, `apRule_wp`, `invokeRule_wp`, `bindRule_wp`, `splitRule_wp`, `readRule_wp`, `Cmd.rule_wp` |
| `Good.lean` | 単項論理関係と基本補題・停止性 | `bind_good`, `split_good`, `quote_good`, `fundamental`, `normalize_runs` |
| `Exec.lean` | 小ステップ決定性・到達性 | `State.step_deterministic`, `State.step_eq_none_iff`, `exec_of_runs`, `Runs.unique` |
| `PrepSem.lean`, `Bridge.lean`, `LowerOk.lean` | 準備パス、回路接続、低水準化全域性 | `sem_prep`, `Compiled.circ_denote`, `Compiled.lower_ok` |
| `DaggerFree.lean` | 随伴なし性の証明 | `Runs.sound_gen`, `normalize_gates` |
| `Root.lean` | 有限コンパイラの主定理 | `normalize_sound`, `normalize_correct`, `compileQ_total`, `compileQ_unique`, `compileQ_sem`, `compileQ_denote`, `pipelineQ_sem`, `pipeline_adequate`, `compileQ_lower`, `pipeline_lower_adequate`, `compileQ_gates`, `pipeline_gates` |

### 7.5 カーネル検査済みテスト（`QifProof/Test/`）

- `Test/SeqProgress.lean`：`seq-progress.tex` pp. 15–17 の実験トレース I, II, III（`trace{I,II,IIInst,III}_{compiles,sem}`）と `injEx_zero`。
- `Test/Switch.lean`, `SwitchAdequacy.lean`, `Lower.lean`：有限 SWITCH の Choi 行列・`P(+) = 3/4` vs `1/2`・CPM 妥当性・8 量子ビット 18 ゲート低水準化。
- `Test/Frontend.lean`, `Regression.lean`：パースからコンパイルまでの SWITCH、方言対称性、エラー種別の拒絶テスト、16 件 × 2 パイプライン回帰。
- `Test/While.lean`：`Frontend.elabProgram → Qif/While/Template → Qif/While/Clock/Sim` と `QifProof/While/Bridge` を結ぶ `decide +kernel` テスト（`switch_type`, `switch_has_loop`, `inline_switch_same_lists`, `reject_{higher_order,higher_order_used,in_embed,capture,body_type}`, `switch_layout`, `switch_sites_nodup`, `switch_compiles_and_bridges`, `switch_rounds_8`, `switch_conditional_8`, `switch_measured_8`, `coin_rounds_6`, `two_rounds_6`, `nested_rounds_6`）。

### 7.6 `while` 証明一覧（`QifProof/While/`、名前空間 `Qif.While`）

- **`GradedLoop.lean`**：`whileLoop_succ`, `whileLoop_fixpoint`, `whileLoop_unique`, `whileLoop_const`, `returnLe_const`, `telescoping_eq`, `telescoping_le`, `trace_adjoin_of_isometry`。
- **`Clock.lean`**：`swap0_invol`, `ctrlGate_preserves_oneHot`, `waitGate_preserves_oneHot`, `applyList_preserves_oneHot`, `sector_*`, `ctrlGate_unitary`, `waitGate_unitary`, `ClockInstr.swapClock_recurrence`, `ClockInstr.aAfter_eq_transferPoly`, `ClockInstr.roundReturned_eq_transferPoly`。
- **`Unfold.lean`**：`wellGuarded_expansion`, `earliest_arrival`, `embedState_inOneHot`, `unfolding_preservation`。
- **`Progress.lean`**：`measurement_completeness`, `trace_haltReturn_add_contState`, `applyListMat_preserves_oneHotMat`, `detStep_deterministic`, `detStep_preserves_wf`, `scan_reaches_measureP0`, `while_operational_progress`, `zero_halting_still_progresses`。
- **`Adequacy.lean`**：`expandTreeAux_isExpansion`, `marked_dilation_channel`, `cumulativeChannel_eq_sum`, `unfolding_preservation_mat`, `loopStep_trace_preserving`, `loopChain_distinctSites`, `transferPoly_loopChainPrefix`, `loopChain_roundChannel_eq_whileLoop`, `returnLe_eq_gradedSum`, `operational_trace_telescoping`, `returnLe_monotone_loewner`, `returnLe_trace_le`, `returnInf_leastFixpoint`。
- **`Bridge.lean`（実装への接続）**：`unfold_sites_bound`, `unfold_sites_nodup`, `unfoldToClockInstrs_distinctSites`, `unfoldToClockInstrs_preserves_oneHot`, `unfoldToClockInstrs_roundReturned_eq_transferPoly`, `unfoldToClockInstrs_marked_dilation`, `compileStep_pipeline`, `compileWhile_root_pipeline`。
- **`CheckWhileClock.lean`**：`evalSparse_{filterNZ,mergeAdd,normalizeTerms,stepInstr}`, `distinctSites_{switch,two,nested,mixed}_8`, `{switch,two,nested,mixed}_check_8`, `{switch,two,nested,mixed}_totals_8`, `switch_plus_{1,3,5,7}`, `switch_measured_wait_{1,3,5,8}`, `switch_measured_wait_lt_unmeasured`。

### 7.7 全体の噛み合わせと 7.8 `while` 証明の検証範囲

`while` の正しさは **(1) 意味論**（`GradedLoop.lean`）、**(2) クロック代数**（`Clock.lean`＋`Adequacy.lean` の `marked_dilation_channel`）、**(3) 遅延展開保存**（`Unfold.lean`）の三本柱から成り、これらが一階定数ステップのループ鎖で `returnLe_eq_gradedSum` に統合され、`Progress.lean` が操作的進行性と `p₀` 測定の完備性を保証する。さらに `Bridge.lean` が実コンパイラ（`Template.lean`, `Clock.lean`）を `Qif.pipeline` および `DistinctSites`・転送多項式・印付き dilation 定理へ直接接続し、`Test/While.lean` と `CheckWhileClock.lean` が `decide +kernel` で実例を検査する。言語全体の任意の高階入れ子 `while` に対する一般妥当性証明は `docs/while-progress.tex` の論文証明による。

### 7.9 公理監査（`QifProof/Audit.lean`）

`QifProof/Audit.lean` は有限コンパイラおよび `while` 開発（`GradedLoop`, `Clock`, `Unfold`, `Progress`, `Adequacy`, `Bridge`, `CheckWhileClock`, `Test.While`）のすべての主定理とテストに対し、`#guard_msgs in #print axioms` を実行する（`while` 関連だけでも 100 件超の監査ガードを含む）。許可されている公理は Lean 標準公理 `[propext, Classical.choice, Quot.sound]`（またはその部分集合）のみであり、`sorryAx`、独自 `axiom`、`Lean.ofReduceBool`（`native_decide`）が混入すれば `lake build` が即座に失敗する。

### 7.10 再現性チェックリスト

| 手順 | コマンド | 期待結果 |
|---|---|---|
| クリーンビルド | `lake clean && lake build` | `Qif`, `QifProof`（監査含む）, `smoke`, `qifc` がエラー・警告ゼロでビルド |
| `sorry` / `native_decide` なし | `grep -rn "sorry\|native_decide" Qif QifProof` | 証明内での使用ゼロ |
| 独自 `axiom` なし | `grep -rn "^axiom" Qif QifProof` | 一致なし |
| スモークテスト | `lake exe smoke` | 有限 `3/4` vs `1/2`、16 回帰通過、`while` `85/128` (`2/3`) vs `255/512` |
| Python 照合 | `python3 python/qcqc_bridge.py` / `python3 python/check_while_clock.py` | 4 ベンチマークと誤差チェック一致 |
| CLI 実行 | `lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"` | `returned = 255/256`, `pending = 1/256`, `P(+ \| returned) = 2/3` |

### 7.11 主な定理索引

| 定理 | ファイル | 章節 |
|---|---|---|
| `compileQ_total`, `compileQ_unique`, `compileQ_sem`, `compileQ_denote` | `QifProof/Machine/Root.lean` | 1.8, 4.12 |
| `pipeline_adequate`, `pipeline_lower_adequate`, `compileQ_gates`, `pipeline_gates` | `QifProof/Machine/Root.lean`, `DaggerFree.lean` | 1.6, 1.8, 4.12 |
| `normalize_runs`, `Runs.sound`, `State.step_deterministic`, `lower_denote_eq` | `QifProof/Machine/`, `Circuit/Lower.lean` | 4.11–4.16 |
| `cpm_eq_dilate`, `sem_simplify`, `Sim.run_spec`, `SwitchTest.simp_plus` | `QifProof/Semantics/`, `Sim.lean`, `Test/Switch.lean` | 1.3–1.5, 4.2–4.3 |
| `whileLoop_fixpoint`, `whileLoop_unique`, `telescoping_eq`, `telescoping_le` | `QifProof/While/GradedLoop.lean` | 5.2, 5.11 |
| `swapClock_recurrence`, `aAfter_eq_transferPoly`, `roundReturned_eq_transferPoly` | `QifProof/While/Clock.lean` | 5.9 |
| `earliest_arrival`, `unfolding_preservation` | `QifProof/While/Unfold.lean` | 5.10 |
| `measurement_completeness`, `while_operational_progress`, `zero_halting_still_progresses` | `QifProof/While/Progress.lean` | 5.8, 5.11 |
| `marked_dilation_channel`, `returnLe_eq_gradedSum`, `returnInf_leastFixpoint` | `QifProof/While/Adequacy.lean` | 5.11 |
| `unfold_sites_nodup`, `unfoldToClockInstrs_marked_dilation`, `compileWhile_root_pipeline` | `QifProof/While/Bridge.lean` | 5.3, 5.9, 7.6 |
| `switch_check_8`, `switch_plus_7`, `switch_measured_wait_lt_unmeasured` | `QifProof/While/CheckWhileClock.lean` | 5.12–5.14 |
| `switch_compiles_and_bridges`, `switch_rounds_8`, `switch_conditional_8` | `QifProof/Test/While.lean` | 6.12, 7.5 |

---

## 8 付録：用語集とファイル索引

### 8.1 用語集

| 用語 | 意味 |
|---|---|
| **α（環境入力）** | dilation や古典分岐で環境に準備される $|1\rangle$ 入力量子ビット（`alpha`） |
| **ζ（環境シンク）** | 環境を持ち去り末尾でトレースアウトされる出力量子ビット（`zeta`；非測定） |
| **準備量子ビット** | $|0\rangle$ で入り回路に消費されるワイヤ `z0, z1, …`（`zero`；定数ケットや `inj`） |
| **幅 $w(A)$** | $a^+ - a^-$（正ポート数 − 負ポート数） |
| **副出力（side output）** | 値・計画 $V_A(n,e), T_A(n,e)$ が負ポートの代わりに外側へ返す順序付き物理線 |
| **均衡条件** | 不変式 $n = w(A) + e$（seq (1)） |
| **計画** $T_A(n,e)$ | `ret`, `pre`, `post`, `keep_k`, `case` からなる有限計算木 |
| **分解補題（split）** | $T_{A\triangleleft B}(n, e)$ を中間境界 $m = n - w(A) = e + w(B)$ で二分（seq (5)） |
| **quote / read** | 形式値の生成（`Val.quote`）と一階命令列 $n + a^- \to a^+ + e$ への読出し（seq (11)） |
| **論理呼出 `a`** | 展開木におけるループ 1 個のアドレス；環境ブロックを所有し `qif` 両枝で共有される |
| **物理サイト `j`** | 命令列中の待機位置 1 箇所；待機ビット `p_j` を所有し出現ごとに固有 |
| **待機命令 $\mathsf{wait}_j^g$** | `p₀` 制御なしのガード付き `SWAP(p₀, p_j)`（捕捉と解放を同時に行う） |
| **走査（sweep）／ラウンド** | `L_r` を 1 回通るユニタリ走査と、その末尾の `p₀` のみの測定 |
| **遅延・転送多項式** | $D_g(z) = (I - P_g) + zP_g$ と命令列全体の積 $U_L(z)$ |
| **印付き dilation** | $[z^k]U_n(z)J_n$ の二重化＋トレースが次数付きチャネル $C_{M,k}$ に一致すること（while (7)） |

### 8.2 ファイル索引

| パス | 内容 |
|---|---|
| `Main.lean`, `Cli.lean` | スモークテスト（`lake exe smoke`）と `qifc` CLI |
| `Qif/Syntax.lean`, `Qif/Frontend/` | 型・項・判断、字句解析・構文解析・elaboration・方言 |
| `Qif/ParamNames.lean` | `main` の引数名抽出 |
| `Qif/Dilate.lean`, `Qif/Simplify.lean` | dilation と β/mux 単純化 |
| `Qif/Machine/` | 副出力機械（`Data`, `Rules`, `Stack`, `Prep`, `Circ`） |
| `Qif/Compiler.lean`, `Qif/Circuit/` | 有限パイプラインとフラット低水準化 |
| `Qif/Channel.lean`, `Qif/Sim.lean`, `Qif/Simulate.lean`, `Qif/Algebra/` | Choi 行列、$\mathbb{Q}(\zeta_8)$ 厳密疎シミュレータ |
| `Qif/Qasm.lean`, `Qif/Viz.lean`, `Qif/Examples/` | OpenQASM 3/2、Unicode/SVG 回路図、組み込み回帰群 |
| `Qif/While/{Template,Clock,Sim,Emit}.lean`, `Qif/While.lean` | テンプレート、SWAP クロック展開、厳密シミュレーション、出力器 |
| `QifProof/Machine/`, `QifProof/While/`, `QifProof/Test/`, `QifProof/Audit.lean` | 形式証明群（`Bridge.lean`, `CheckWhileClock.lean`, `Test/While.lean` 含む）と公理監査（第 7 章） |
| `examples/*.qif`, `examples/bad/` | 正常・異常サンプル集 |
| `python/` | 浮動小数点照合と Python 厳密クロック検算 |
| `docs/seq-progress.tex`, `docs/operational-semantics.ja.md` | 有限副出力機械の研究ノート |
| `docs/while-progress.tex`, `docs/while-progress.ja.md` | 測定付き `while` の研究ノート |
| `docs/architecture-plan.md`, `docs/qcqc-qif-design.md` | アーキテクチャ計画と設計背景 |

### 8.3 式番号索引

| 式番号 | 内容 | 節 |
|---|---|---|
| seq (1)–(3) | 均衡条件 $n = w(A) + e$、適用インターフェース、逐次値 $\langle L\mid R\rangle$ | 4.5 |
| seq (4)–(5) | `bind` 定義と分解補題 $m = n - w(A) = e + w(B)$ | 4.6–4.7 |
| seq (6)–(10) | `assocL`/`assocR`、逐次積導入、`letSeq`、`expose`、`case` 選択 | 4.8 |
| seq (11) | 読出し $n + a^- \to a^+ + e$ | 4.9 |
| while (1)–(3) | `while` 型規則、最小不動点、次数付きループ方程式 | 5.1–5.2 |
| while (4)–(6) | 1 ステップテンプレート、遅延展開規則、遅延多項式 $D_g(z)$ | 5.3, 5.6 |
| while (7)–(10) | 印付き dilation、走査規則、SWAP 漸化式、転送多項式等式 | 5.7, 5.9, 5.11 |

*マニュアル終わり。*
