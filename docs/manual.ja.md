# Qif マニュアル

*測定を伴う高階量子制御のための検証済みコンパイラ（Lean 4 実装）*

英語版: [English Manual (manual.md)](manual.md) ·
リポジトリ概要: [README](../README.md) ·
設計の背景: [設計ノート](qcqc-qif-design.md)、[アーキテクチャ計画](architecture-plan.md)、
[抽象機械（LaTeX）](qif-machine.tex)

---

## 目次

1. [はじめにと理論](#1-はじめにと理論)
2. [インストールとビルドとクイックスタート](#2-インストールとビルドとクイックスタート)
3. [表層言語リファレンス](#3-表層言語リファレンス)
4. [コンパイラの構成とパス](#4-コンパイラの構成とパス)
5. [回路合成とアセンブリと可視化とシミュレーション](#5-回路合成とアセンブリと可視化とシミュレーション)
6. [形式検証と証明ガイド](#6-形式検証と証明ガイド)
7. [付録 用語集とファイル索引](#7-付録-用語集とファイル索引)

本文中の「§n.m」は節番号を指す。節の構成と内容は英語版 [manual.md](manual.md) と同一である。

---

## 1 はじめにと理論

### 1.1 Qif とは

Qif は、型付きで線形な小さい量子プログラミング言語から量子ビット回路へのコンパイラである。
この言語は二つの研究の流れを組み合わせている。

- **高階のコヒーレント制御**: Hirata と Tsukada による λ_qif 計算
  （[arXiv:2607.15926v1](https://arxiv.org/abs/2607.15926v1)、LICS 2026）。量子条件分岐 `qif`
  は*関数*を返してよい。したがってプログラムは、二つの異なる*過程*（たとえばチャネルを合成する
  二通りの順序）の重ね合わせを作り、それを後で適用できる。
- **測定と古典制御**: QC-QC の arXiv 論文 *A Physically-Realisable Quantum Programming Language
  with Quantum-Controlled Quantum Channels*。`meas`、型 `Bool`、古典 `if`、再利用可能な大域定義、
  そして測定を含むプログラムを純粋なプログラムと環境線に変換する*構文的 dilation* がここから来る。

コンパイラは Lean 4 で書かれ、通常の実行ファイル（`qifc`）として動く。各パスは全域的で構造的再帰の
Lean 関数であり、`QifProof/` の定理はまさにそれらの関数についての定理である。スカラーは円分体
ℚ(ζ₈) の元として厳密に表されるため、シミュレーション結果も厳密である。

本マニュアルを通して使う代表例は、二つの脱位相チャネルの**量子 SWITCH**（`examples/switch.qif`）
である。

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

`Dz` は Z 基底で測定して結果を再準備する（Z 基底の完全脱位相）。`Dx` は X 基底での同じ操作である。
`main` は制御 `c` と標的 `x` を受け取り、各チャネルのインスタンスを一つずつ束縛する。そして
`embed { … }` の中（純粋な Q モードのコード）で `qif` を使い、制御が `|1⟩` なら関数
`λy. g (f y)` を、`|0⟩` なら `λy. f (g y)` を作る。結果は関数と制御の*保留中の*組 `h ◁ q` である。
`h` を `x` に適用してから `await` すると、組 `標的 ⊗ 制御` が取り出される。

### 1.2 高階のコヒーレント制御 λ_qif

λ_qif は有限次元系から型を作る線形 λ 計算である。

$$
P ::= d \mid I \mid P \otimes P \mid P \triangleleft P \mid P \multimap P \qquad (Q := 2).
$$

- $d$ は次元 $d$ の qudit（量子ビットは $Q = 2$）、$I$ は自明な系である。
- $A \otimes B$ はテンソル積である。
- $A \triangleleft B$（「A が B より前」と読む。BV 論理の*逐次*結合子）は、左成分が右成分の因果的な
  過去に依存する入力をまだ待っているかもしれない組である。その順序を尊重する除去規則しかない。
- $A \multimap B$ は線形関数であり、引数をちょうど一回消費する。

量子条件分岐の型付け規則は一つだけである。

$$
\frac{\Delta_0\vdash_Q c:2\qquad \Delta_1\vdash_Q t:P\qquad \Delta_1\vdash_Q e:P}
     {\Delta_0,\Delta_1\vdash_Q\mathsf{qif}(c,t,e):P\triangleleft 2}
$$

二つの枝は*同じ*線形文脈 $\Delta_1$ を共有する。一方の枝が使う資源は、もう一方の枝も使う。結果の型は
$P \triangleleft 2$ であり、枝の値が先に来て、制御はその後ろにまだ付いている。$P$ が関数型であっても、
結果は制御で添字付けられた二つの関数のコヒーレントな重ね合わせである。

残りの Q モード構文は構造的なものである。

| 構文 | 型 | 意味 |
|---|---|---|
| `await` | $A \triangleleft B \to A \otimes B$、$A$ は一階 | 左成分がただの値になった逐次組を解放する |
| `expose` | $A \multimap (B \triangleleft C) \to (A \multimap B) \triangleleft C$、$C$ は一階 | 一階の末尾を関数の外へ出す |
| `assocL` | $(A \triangleleft B) \triangleleft C \to A \triangleleft (B \triangleleft C)$ | 結合の付け替え |
| `assocR` | $A \triangleleft (B \triangleleft C) \to (A \triangleleft B) \triangleleft C$ | 結合の付け替え |
| `interch` | $(A \triangleleft C) \otimes (B \triangleleft D) \to (A \otimes B) \triangleleft (C \otimes D)$ | BV の交換（medial）律 |
| `let h ◁ q = M in (N₁ ◁ N₂)` | $M : A \triangleleft B$ から | `h` は `N₁` でのみ、`q` は `N₂` でのみ使える |
| ゲート、`inj n N`、キャスト | | ユニタリゲート、等長埋め込み $n \hookrightarrow N$、$I \otimes A \cong A$ などの同型 |

`await` は左成分が**一階**（$\multimap$ を含まない）であることを要求する。まだ引数を待っている関数は
解放できない。SWITCH が `|> await` の*前に* `h x` を適用しているのはまさにこのためである。

### 1.3 測定と古典制御 QC-QC の arXiv 論文

QC-QC の arXiv 論文は古典的な層を加える。

- `meas : Q ⊸ Bool` は量子ビットを計算基底で測定する。
- `if b then t else e` は `Bool` で分岐する。結果は**一階**でなければならない。
- `true`、`false`、およびケット `|0⟩`、`|1⟩`。
- 何度でも実体化できる大域定義（`def D = …`）。実体化のたびに新しい独立な資源になる。

その鍵となる構成が**構文的 dilation** である。文脈 $\Delta$、型 $A$ の C モードプログラム $M$ は、
*純粋な* λ_qif 項

$$
\Delta^\sharp,\;\vec\alpha:2,\;\vec\zeta:(2\multimap I) \vdash_Q M^\sharp:A^\sharp
$$

に翻訳される。ここで $\sharp$ は `Bool` を量子ビットに置き換え、各 $\alpha$ は $|1\rangle$ に準備される
*環境入力*、各 $\zeta$ は*環境シンク*（量子ビットを飲み込む $I$ への関数）である。測定は、新しい
$\alpha$ への CNOT と、そのコピーを新しい $\zeta$ へ送ることになる。最後にシンクを部分トレースすると
測定チャネルが復元される。意味論は次の意味で保存される。

$$
\llbracket M\rrbracket_{\rm CPM}(\rho)
= r_A\left(\operatorname{Tr}_{\zeta}
   [V(s_\Delta(\rho)\otimes |1\cdots1\rangle\langle1\cdots1|_\alpha)V^\dagger]\right),
$$

$V$ はコンパイルされた等長写像、$s$ と $r$ は `Bool` の符号化と読み出しである。Qif ではこれは定理
`Qif.cpm_eq_dilate`（dilation）と `Qif.adequacy`（コンパイル）の組み合わせである（§6.9）。

### 1.4 型とモードとポート

Qif はすべての項を二つの**モード**のいずれかで検査する。

| モード | 判断 | 使えるもの | 使えないもの |
|---|---|---|---|
| **Q**（量子、純粋） | `Δ ⊢_Q M : P` | λ_qif: λ、適用、`⊗`、`◁`、`let h ◁ q`、`qif`、`await`、`expose`、`assocL`、`assocR`、`interch`、ゲート、ケット、`inj` | `Bool`、`meas`、`true`/`false`、古典 `if`、大域定義の実体化 |
| **C**（古典制御） | `Γ ; Δ ⊢_C M : A` | λ、適用、`⊗`、`let`、`meas`、`Bool`、`if`、大域定義、ゲート、ケット、`inj`、`embed { … }` | `◁` 組、`let h ◁ q`、`qif`、後置演算子 |

`embed { M }` は `M` を Q モードで検査し、その値を C モードに返す。C モードの変数を `embed` の中で
使えるのは、その型が **Bool を含まない**場合に限る。測定を行うチャネル `f : Q ⊸ Q` は Bool を含まない
ので、実装が測定をしていても `qif` の中でコヒーレントに使える。

表層の型は次のとおりである。

$$
A ::= Q \mid \mathsf{Bool} \mid I \mid \mathsf{qudit}\ n \mid A \otimes A \mid A \triangleleft A \mid A \multimap A .
$$

$\multimap$ を含まない型を**一階**（FO）と呼ぶ。内部の Lean の型 `Ty` の構成子は `one`（$I$）、
`bit`（`Bool`）、`qudit d`、`tensor`、`seq`（$\triangleleft$）、`arr`（$\multimap$）であり、
`Q = qudit 2`、`sink = Q ⊸ I` である。

**ポート**。回路解釈は各型に*正*のポートの列 $T^+$（値から出ていく線）と*負*のポートの列 $T^-$
（値に入ってくる線）を割り当てる。

| $T$ | $T^+$ | $T^-$ |
|---|---|---|
| $d$ | $[d]$ | $[\,]$ |
| `Bool` | $[2]$ | $[\,]$ |
| $I$ | $[\,]$ | $[\,]$ |
| $A \otimes B$、$A \triangleleft B$ | $A^+ \mathbin{+\!\!+} B^+$ | $A^- \mathbin{+\!\!+} B^-$ |
| $A \multimap B$ | $A^- \mathbin{+\!\!+} B^+$ | $A^+ \mathbin{+\!\!+} B^-$ |

$\Gamma \vdash A$ の導出は、入力 $\Gamma^+ A^-$、出力 $\Gamma^- A^+$ の回路にコンパイルされる（Lean では
`inputs Γ a = ctxPorts true Γ ++ a.ports false`、`outputs Γ a = ctxPorts false Γ ++ a.ports true`）。
したがって関数値は引数を*入力*線として、結果を*出力*線として持つ。シンク $\zeta : Q \multimap I$ は正の
ポートを持たず負のポートを一本持つので、文脈の中では物理的な**出力**線になる。純粋な回路の途中に
「破棄」ゲートが要らないのはこのためである。

関数型の値が *cut*（適用、または関数を束縛する `let`）で消費されると、その負のポートは**保留**される。
生産者の回路は、消費者がまだ生成していない線からの入力を待っている。コンパイラはこのような保留線を
固定のマクロで閉じる（§4.5）。それが常に合法であることの証明が検証の核心である（§6.7）。

### 1.5 なぜ環境 ID をコヒーレントな枝の間で共有するのか

コヒーレントな枝の中で使われた測定チャネルは、環境に*記録*を残す。同じチャネルインスタンスが `qif`
の両方の枝に現れるとき、二つの枝はその記録を**同じ**環境線に書かなければならない。Qif は環境 ID を
*束縛*ごと（チャネルインスタンスごと）に発行し、呼び出しごとや実行ステップごとには決して発行しない
ことで、これを保証する。

SWITCH を見るとその重要性がわかる。二つの脱位相チャネルの Kraus 演算子を

$$
F_i = |i\rangle\langle i| ,\qquad G_j = |j_\pm\rangle\langle j_\pm| \qquad (|0_\pm\rangle = |+\rangle,\ |1_\pm\rangle = |-\rangle)
$$

と書く。既定の方言では `then` 枝（制御 $|1\rangle$）は $f$ を先に、次に $g$ を実行し、`else` 枝
（制御 $|0\rangle$）は $g$ を先に実行する。記録をチャネルごとに保存すると、SWITCH の Kraus 演算子は
（制御を先に書いて）

$$
K_{ij}=|0\rangle\langle0|\otimes F_iG_j+ |1\rangle\langle1|\otimes G_jF_i
$$

となる。入力 $|+\rangle_c|0\rangle_x$ に対し、制御が $|+\rangle$ に見出される確率は

$$
P(+) = \sum_{i,j}\Big\|\big(\langle+|_c\otimes I\big)K_{ij}|+\rangle|0\rangle\Big\|^2
= \tfrac14\sum_{i,j}\big\|F_iG_j|0\rangle + G_jF_i|0\rangle\big\|^2
= \tfrac14\Big(1 + 1 + 2\,\mathrm{Re}\sum_{i,j}\langle F_iG_j0,\,G_jF_i0\rangle\Big)
$$

である。干渉項の和には $i = 0$ だけが寄与し、各 $j$ が $\tfrac14$ を与えるので和は $\tfrac12$ であり、

$$
P(+) = \tfrac14\,(2 + 1) = \tfrac34
$$

となる。

ここで、一方の枝だけ記録を*実行順*に保存した（「最初に呼ばれたチャネルがスロット 1 に書く」）と
しよう。すると枝 $|1\rangle$ の演算子は誤った記録の添字と対になり、
$K'_{ij} = |0\rangle\langle0|\otimes F_iG_j + |1\rangle\langle1|\otimes G_iF_j$ となる。各枝は依然として正当な
チャネルであり、写像全体もトレースを保存したままだが、干渉項の和
$\sum_{i,j}\langle F_iG_j0, G_iF_j0\rangle$ は $\tfrac14 - \tfrac14 = 0$ になり、

$$
P'(+) = \tfrac14\,(2 + 0) = \tfrac12
$$

となる。正規化の検査ではこの違いを検出できない。検出できるのは環境 ID の管理だけである。Qif では次の
ようになっている。

- dilation は環境の位置を**位置的に**割り当てる。各前提は新しいブロックを得て、大域定義の実体化は
  それぞれ自分のブロックを得る。一度束縛されて `mux` の両方の枝で使われる変数は、両方の枝で同じ位置を
  指す（`Qif/Dilate.lean`）。
- 単純化は*位置的に*代入し、環境線を決して付け直さない（`Qif/Simplify.lean`）。
- Lean のカーネルは、コンパイルされた SWITCH について両方の数を検査する。
  `Qif.Examples.SwitchTest.simp_plus`（$3/4$）と `Qif.Examples.SwitchTest.simp_swapped`
  （制御 $|0\rangle$ の枝で二つの脱位相チャネルのシンクブロックを交換した後の $1/2$）であり、単純化
  なしのパイプラインについても同様に `raw_plus` と `raw_swapped` がある。

生成された回路でもこの共有を見ることができる（§5.3）。両方の枝で、脱位相チャネル `g = Dx` は環境
量子ビット `q[0]`〜`q[2]` に、`f = Dz` は `q[3]`〜`q[5]` に書き込み、どちらが先に実行されるかには
よらない。

### 1.6 何が証明されているか

すべての型の付いたプログラムについて、コンパイルされた回路はユニタリであり、ゼロのワークレジスタ上で
はプログラムの表示として作用し、ワークレジスタをゼロに戻す（`Qif.compile_spec`）。単純化の後も同じ
ことが成り立つ（`Qif.compile_simplify_denote`）。すべての C モードプログラムの CPM（密度行列）意味論
は、コンパイルされた dilation をトレースし $|1\rangle$ を準備して読んだものに等しい（`Qif.adequacy`、
`Qif.adequacy_simplify`）。フラットな量子ビット回路は、量子ビットの付け替えを除いて構造化回路に等しい
（`Qif.lower_denote_eq`）。コンパイルを一歩ずつ行う抽象機械は決定的で、進行し、停止し、`compile` を
計算する（`Qif.Machine.*`）。証明は `sorry`、独自の公理、`native_decide` のいずれも使わない。
`QifProof/Audit.lean` の公理監査がビルドのたびにこれを検査する。詳細は §6 にある。

---

## 2 インストールとビルドとクイックスタート

### 2.1 必要なもの

| 構成要素 | バージョン | 備考 |
|---|---|---|
| [elan](https://github.com/leanprover/elan) | 最近のもの | `lean-toolchain` で固定されたツールチェーンを導入する |
| Lean 4 / Lake | **4.36.0**（`leanprover/lean4:v4.36.0`） | 外部の Lean パッケージは不要（Mathlib も不要） |
| Python 3.10 以上と NumPy | 任意 | 独立な照合 `python/qcqc_bridge.py` にだけ必要 |

> macOS 27 では、Lean 4.19.0 で `lake exe smoke` が dyld エラーで停止した。これを解消するため
> ツールチェーンを 4.36.0 に上げた。

### 2.2 ビルド

```sh
git clone <repository> qif-lean
cd qif-lean
lake build
```

`lake build` は `lakefile.toml` で宣言された既定のターゲットをビルドする。ライブラリ `Qif`
（コンパイラ）と `QifProof`（証明、テスト、公理監査）、実行ファイル `smoke`（ルート `Main.lean`）と
`qifc`（ルート `Cli.lean`）である。`QifProof` のビルドは、すべての証明、カーネルで評価される
すべてのテスト（`decide +kernel`）、すべての公理監査のガードを検査し直す。どれか一つでも退行すると
ビルドが失敗する。

### 2.3 スモークテスト

```sh
lake exe smoke
```

スモークテストは手書きの SWITCH を二つのパイプラインに通し、16 件の回帰テストを実行する。期待される
出力は次のとおりである。

```text
mux + apply: [2, 2] -> [2, 2]
environment sink: [] -> [2]
applyChosen: closures = 1 -> 0 after simplify, work = 4 -> 4, records = 200 (explicit splits: 200)
SWITCH dilate → compile: closures = 3, records = 7583, work = 64 -> 64, env = 6 α / 6 ζ
  clean = true, Choi = SWITCH: true, P(+) = 3/4, swapped sinks P(+) = 1/2
SWITCH dilate → simplify → compile: closures = 0, records = 952, work = 1 -> 1, env = 6 α / 6 ζ
  clean = true, Choi = SWITCH: true, P(+) = 3/4, swapped sinks P(+) = 1/2
  higher-order beta: compile = true, simplify+compile = true, closures 1 -> 0
  injection 2 to 3: compile = true, simplify+compile = true, closures 0 -> 0
  cast and unit: compile = true, simplify+compile = true, closures 0 -> 0
  cast below arrow: compile = true, simplify+compile = true, closures 0 -> 0
  function-valued SWITCH: compile = true, simplify+compile = true, closures 1 -> 0
  open SWITCH / 16 inputs: compile = true, simplify+compile = true, closures 0 -> 0
  SWITCH / two pending ports: compile = true, simplify+compile = true, closures 2 -> 0
  relative phase: compile = true, simplify+compile = true, closures 0 -> 0
  unequal branch work: compile = true, simplify+compile = true, closures 0 -> 0
  higher-order padded arms: compile = true, simplify+compile = true, closures 1 -> 0
  expose with memory: compile = true, simplify+compile = true, closures 1 -> 1
  assoc / await: compile = true, simplify+compile = true, closures 0 -> 0
  interchange: compile = true, simplify+compile = true, closures 0 -> 0
  nested arrow: compile = true, simplify+compile = true, closures 2 -> 0
  rectangular function cut: compile = true, simplify+compile = true, closures 1 -> 0
  mux + apply: compile = true, simplify+compile = true, closures 1 -> 0
  negative control (SWITCH, wrong order) rejected: true
regressions: all pass (16 cases × 2 pipelines)
```

### 2.4 最初のプログラムをコンパイルする

```sh
lake exe qifc examples/switch.qif                 # OpenQASM 3 を標準出力へ
lake exe qifc examples/switch.qif --emit stats    # 規模の統計
lake exe qifc examples/switch.qif --emit sim      # 厳密な Choi 行列と P(+)
lake exe qifc examples/switch.qif --emit viz      # テキストの回路図
```

`--emit stats` の出力は次のとおりである。

```text
type        : (Q ⊗ Q) ⊸ Q ⊗ Q
parameters  : c, x
pipeline    : dilate → simplify → compile
closures    : 0
IR records  : 976
work        : 1 → 1
environment : 6 α input(s), 6 ζ sink(s)
flat        : 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
controls    : [(0, 0), (1, 10), (2, 8)] (number of controls, gate count)
```

コマンドラインの完全なリファレンスは §5.1 にある。

### 2.5 Python による独立な照合

```sh
python3 python/qcqc_bridge.py
```

`python/qcqc_bridge.py` は SWITCH を手で dilation したもので、NumPy の試作 `python/qif_machine.py`
でコンパイルし、独立に構成した Kraus 演算子と比較する。信頼する経路の一部ではなく、同じ構成を浮動小数点
で確かめる健全性検査である。出力は次のとおりである。

```text
Compiler transitions: 167
Closed leaf dimensions: [2, 2, 2]
Gate records including permutations: 934
Compiler transitions: 231
Closed leaf dimensions: []
Gate records including permutations: 44
compiled      Choi max error = 1.22e-15   P(+) = 0.75000000
simplified    Choi max error = 2.47e-32   P(+) = 0.75000000
new bases     Choi max error = 2.66e-15   P(+) = 0.75000000
wrong order   Choi max error = 0.25   P(+) = 0.50000000
```

最後の行は §1.5 で述べた、環境の管理を故意に壊した場合である。

---

## 3 表層言語リファレンス

`.qif` ファイルは UTF-8 のテキストである。どの構文にも Unicode の綴りと ASCII の綴りがあり、自由に
混ぜて書ける。`examples/switch.qif` と `examples/switch_ascii.qif` は同じ導出に elaboration される
（`Qif.Frontend.Test.switch_ascii_same` で検査）。

### 3.1 字句構造

| トークン | Unicode | ASCII |
|---|---|---|
| ラムダ | `λ` | `\` または `fun` |
| テンソル | `⊗` | `*` |
| 逐次 | `◁` | `<\|` |
| 線形矢印 | `⊸` | `-o` |
| 基底状態 | `\|0⟩`、`\|1⟩` | `\|0>`、`\|1>` |
| ラムダ本体の区切り | `.` | `=>` |
| パイプ（後置適用） | `\|>` | `\|>` |
| 区切り記号 | `( ) { } . = :` | 同じ |
| 方言指令 | `#dialect` | 同じ |

- **識別子**は ASCII 英字、`_`、または `λ` 以外のギリシャ小文字で始まり、それらの文字、数字、`'`、
  下付き数字 `₀`〜`₉` が続く（`u'`、`α₁`、`ψ` は識別子である）。
- **自然数**は十進表記である（`2`、`16`）。
- **コメント**は `--` から行末までである。
- エラーメッセージの**位置**は `行:列` で、どちらも 1 始まり、Unicode のコードポイント単位で数える。

キーワード: `def let in if then else qif embed meas true false fun await expose assocL assocR
interch inj`。型のキーワード: `Q`、`Bool`、`I`、`qudit`。

### 3.2 プログラムの構造

```text
program ::= ('#dialect' ('lics' | 'new' | 'qcqc'))? def*
def     ::= 'def' IDENT (':' type)? '=' term
```

- 省略可能な `#dialect` 指令が最初に来る（その前にコメントを書いてもよい）。これは `then` 枝の規約
  を選ぶ（§3.8）。コマンドラインのフラグ `--dialect` はこれより優先する。
- プログラムは定義の列である。定義は順に検査され、各定義はそれより前の定義を使える。各定義は**閉じて**
  おり（前の大域定義、ゲート、`I` は参照できるが、自由な局所変数は持たない）、C モードで検査される。
- エントリポイントは `def main` である。これがないプログラムは拒否される（`NoMain`）。同じ名前を二度
  定義すると拒否される（`DuplicateDef`）。
- 型注釈 `def f : T = …` は省略できる。型は単一化で推論される。型を決定できない束縛子には注釈が必要
  である（`AmbiguousType`）。

### 3.3 文法

```text
type    ::= tprod (('⊸' | '-o') type)?
tprod   ::= tatom (('⊗' | '*' | '◁' | '<|') tprod)?          -- right-associative
tatom   ::= 'Q' | 'Bool' | 'I' | 'qudit' NAT | NAT | '(' type ')'

term    ::= term1 ('|>' postop)*                              -- '|>' has the lowest precedence
term1   ::= ('λ' | '\' | 'fun') patatom+ ('.' | '=>') term1
          | 'let' letpat '=' term 'in' term1
          | 'if' term 'then' term 'else' term1                -- classical (C-mode)
          | 'qif' term 'then' term 'else' term1               -- quantum (Q-mode)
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

優先順位と結合性:

- 型の中で `⊗` と `◁` は右結合で、同じく右結合の `⊸` より強く結合する。`Q ⊗ Q ⊸ Q ⊗ Q` は
  `(Q ⊗ Q) ⊸ (Q ⊗ Q)` である。
- 適用は左結合の並置である（`H (d (H u))`）。
- `|>` はすべての中で**最も弱い**。`let h ◁ q = M in (h x ◁ q) |> await` は
  `(let h ◁ q = M in (h x ◁ q)) |> await` を意味し、`qif c then t else e |> await` は `qif` 全体を
  await する。
- 組は右に入れ子になる。`(a ⊗ b ⊗ c)` は `(a ⊗ (b ⊗ c))` である。

### 3.4 型

| 表層の型 | 意味 | ポート $(T^+ / T^-)$ |
|---|---|---|
| `Q` | 量子ビット。`2` や `qudit 2` と同じ | $[2]$ / $[\,]$ |
| `qudit n`、`n` | 次元 `n ≥ 1` の qudit（`qudit 0` は拒否） | $[n]$ / $[\,]$ |
| `Bool` | 古典ビット（C モードのみ）。dilation で量子ビットになる | $[2]$ / $[\,]$ |
| `I` | 自明な系（unit）。値は `()` | $[\,]$ / $[\,]$ |
| `A ⊗ B` | テンソル組 | 連結 |
| `A ◁ B` | 逐次組（Q モードの値のみ） | 連結 |
| `A ⊸ B` | 線形関数 | $A^- B^+$ / $A^+ B^-$ |

- **一階（FO）**: 型のどこにも `⊸` が現れない。
- **Bool を含まない（量子的）**: 型のどこにも `Bool` が現れない。`embed` の中で使える C モード変数は
  このような型のものだけである。

### 3.5 モードと `embed`

最上位の定義はすべて C モードで検査される。`embed { M }` は `M` を Q モードで検査する。

- C モードで束縛された変数は、型が Bool を含まない場合に限り `embed` の中で使える（そうでなければ
  `BoolInQMode`）。
- 大域定義は `embed` の中では**実体化**できない（`GlobalInQMode`）。先に外で束縛する。
  `let f = Dz in embed { … f … }` のように書く。
- `meas`、`true`、`false`、古典 `if` は `embed` の中では拒否される（`MeasInQMode`、`BoolInQMode`）。
- 逆に、Q モード専用の構文（`◁` 組、`let h ◁ q`、`qif`、後置演算子）は C モードでは
  `QOnlyInCMode` として拒否される。メッセージは「… is a Q-mode construct; write it inside embed { … }」
  である。

ゲート、`I`、ケット、`inj` はどちらのモードでも書ける。C モードではエラボレータがそれらを暗黙の `embed`
で包む（表示では、たとえば `embed { X } |1⟩` となる）。

### 3.6 項

#### 変数と名前解決

識別子は次の順に解決される。局所変数（内側から）、大域定義、ゲート名、`I`。見つからない名前は
`UnboundVar` エラーである。

#### 関数とパターン

```text
λx. M                 λ(x : Q). M            λ(c ⊗ x). M          λ((a : Q) ⊗ (b : Q)). M
\x. M                 fun x => M             λx y. M              -- several binders
```

パターン `(p ⊗ q)` はテンソル組を分解し、`()` は unit に一致する。`λx y. M` は `λx. λy. M` である。

#### 適用

`f x` は `f` を `x` に適用する。関数値の式の適用は、回路の意味での **cut** である。関数型が負の
ポート（高階の引数や結果）を持つと、cut は保留線を作り、コンパイラが後でそれを閉じる（§4.5）。

#### `let`

```text
let x = M in N          -- elaborated as (λx. N) M
let (a ⊗ b) = M in N    -- tensor pattern
let () = M in N         -- consume a unit
let x : T = M in N      -- annotated
```

変数パターンの `let` は β 簡約基 `(λx. N) M` に elaboration される。単純化はこのような簡約基を取り除く。
単純化しない場合、関数を束縛する `let` は高階の cut であり、閉鎖を一つ要する
（`examples/switch.qif --no-simplify` の閉鎖数が 4 になるのはこのためである。§4.7 参照）。

#### 組

`(M ⊗ N)` はどちらのモードでもテンソル組を作る。`(M ◁ N)` は逐次組を作る（Q モードのみ）。

#### `let h ◁ q`（Q モード）

```text
let h ◁ q = M in (N₁ ◁ N₂)
```

`M : A ◁ B` を `h : A` と `q : B` に分解する。本体は文字どおり `◁` 組でなければならない。`h` は
`N₁` でのみ、`q` は `N₂` でのみ使える（そうでなければ `SeqBinderMisuse`）。保留中の制御の*下で*
作業する方法はこれだけである。

#### 量子条件分岐 `qif`（Q モード）

```text
qif c then T else E           -- c : Q, T and E : P, result P ◁ Q (dialects new and lics)
```

二つの枝は同じ型を持ち、まったく同じ線形変数を消費しなければならない（そうでなければ
`BranchResourceMismatch`）。`|1⟩` でどちらの枝が選ばれるかは方言で決まる（§3.8）。`qcqc` 方言では
結果は `Q ⊗ P` で、一階でなければならない。

#### 古典条件分岐 `if`（C モード）

```text
if b then T else E            -- b : Bool, T and E : A with A first-order
```

結果は一階でなければならない（そうでなければ `HigherOrderCif`。高階の制御には `qif` を使う）。二つの
枝は同じ線形変数を消費しなければならない。

#### 測定と古典値（C モード）

`meas : Q ⊸ Bool` は計算基底で測定する。`true`、`false : Bool`。

#### ケット

`|0⟩`、`|1⟩ : Q` はどちらのモードでも使える。Q モードでは `|0⟩` は `inj 1 2 (cast ())`（自明な系を
最初の基底状態に埋め込むもの）、`|1⟩` は `X |0⟩` である。

#### ゲートと `I`

| 名前 | 型 | 行列 |
|---|---|---|
| `X`、`Y`、`Z` | `Q ⊸ Q` | Pauli |
| `H` | `Q ⊸ Q` | Hadamard |
| `S`、`Sdg` | `Q ⊸ Q` | 位相 $\mathrm{diag}(1, i)$ とその随伴 |
| `T`、`Tdg` | `Q ⊸ Q` | $\mathrm{diag}(1, \omega)$、$\omega = e^{i\pi/4}$ とその随伴 |
| `CX`、`CZ`、`SWAP` | `Q ⊗ Q ⊸ Q ⊗ Q` | 制御 X（制御が先）、制御 Z、交換 |
| `CCX` | `Q ⊗ (Q ⊗ Q) ⊸ Q ⊗ (Q ⊗ Q)` | Toffoli |
| `I` | `Q ⊸ Q` | 恒等。`λy. y` に elaboration される |

内部のゲート集合には qudit のシフト `xd` もあるが、表層言語からは使えない。

#### 埋め込み

`inj n N : qudit n ⊸ qudit N`（`0 < n ≤ N` が必要）は `n` 準位の系を `N` 準位の系の最初の `n` 準位に
埋め込む。これは等長写像であり、ワークレジスタを使ってコンパイルされる（§4.5）。次元が 2 の冪でない
線はコンパイルとシミュレーションはできるが、量子ビットへの低水準化はできない（§4.6）。

#### 後置の構造演算子（Q モード）

`M |> await`、`M |> expose`、`M |> assocL`、`M |> assocR`、`M |> interch`、または前置形
`await M` など。型は §1.2 の表のとおりである。`await` は一階の左成分を、`expose` は一階の末尾を
必要とする（そうでなければ `PrematureAwait`）。

#### 型注釈

任意の場所で `(M : T)`。`λ(x : T). …`、`let x : T = … in …`、`def f : T = …`。

### 3.7 線形性

すべての変数は線形であり、**ちょうど一回**使わなければならない（`LinearUnused`、`LinearDuplicate`）。
量子データの複製はない。再利用できる名前は大域定義だけであり、大域定義の各使用は自分の環境線を持つ
新しいインスタンスである。

`qif` と `if` では、二つの枝が同じ線形変数の集合を使わなければならない。資源は構文上の順序ではなく、
一意な束縛 ID と型で比較される。二つの枝はそれらを異なる順序で書いてよい
（`Qif.Frontend.Test.branch_order_irrelevant`）。

### 3.8 方言と `then` 枝の規約

量子条件分岐の内部表現は `mux(c, arm₀, arm₁) : P ◁ Q` であり、`arm₀` は `|0⟩` で、`arm₁` は `|1⟩` で
選ばれる。二つの元論文は `then` の意味が食い違うので、方言は明示的に選ぶものとし、型から推測することは
ない。

| 方言 | 選び方 | `qif c then t else e` の elaboration | 結果の型 | 制限 |
|---|---|---|---|---|
| `new`（既定） | `#dialect new` または `--dialect new` | `mux(c, e, t)`: `then` は `\|1⟩`（QC-QC の arXiv 論文と同じ） | `P ◁ Q` | なし |
| `lics` | `#dialect lics` または `--dialect lics` | `mux(c, t, e)`: `then` は `\|0⟩`（LICS 論文と同じ） | `P ◁ Q` | なし |
| `qcqc` | `#dialect qcqc` または `--dialect qcqc` | `swap(await(mux(c, e, t)))` | `Q ⊗ P`（制御が先） | `P` は一階（`DialectError`） |

決定の順序: `--dialect` フラグがあればそれ、なければファイルの `#dialect` 指令、それもなければ `new`。
古典 `if` はどの方言でも同じである（`then` が `true`）。

`examples/switch_lics.qif` は `lics` 方言で二つの枝を逆の順に書いた SWITCH であり、
`examples/switch.qif` と同じ導出に elaboration される（`Qif.Frontend.Test.dialect_directive_lics`）。
一方、これに `--dialect new` を強制すると別の導出になる（`dialect_override`）。単一の `qif` について、
ある原文に対する `lics` は、枝を入れ替えた原文に対する `new` に等しい（`dialect_lics_new_mirror`）。
`examples/qcqc_choose.qif` は `qcqc` の形を示す。

```text
#dialect qcqc
def main = λ(c ⊗ x). embed { qif c then X x else H x }
```

`--emit ir` はその elaboration を、swap を明示して表示する。

```text
-- elaborated program
def main : (Q ⊗ Q) ⊸ Q ⊗ Q :=
  (λ(x0 : Q ⊗ Q). (let (x1 ⊗ x2) = x0 in embed { (let (x3 ⊗ x4) = (mux(x1, (H x2), (X x2)) |> await) in (x4 ⊗ x3)) }))
```

### 3.9 elaboration による導出の構成

elaboration は構文解析されたプログラムに対し二つのパスを走らせる（`Qif/Frontend/Elab.lean`）。

1. **推論**。名前解決、新しい束縛 ID、モードの検査、メタ変数を含む型の一階単一化、線形使用集合、枝の
   資源の一致、`let h ◁ q` の形、方言による枝の順序。
2. **構成**。内在的に型付けされた `Term m Γ a` を作る。文脈は正準な順序（束縛 ID の降順）に保たれるので、
   新しく束縛された変数は常に先頭にある。文脈の**分割**（`Split Γ Γ₁ Γ₂`、どの変数をどの前提に渡すか）は
   整列済みリストのマージとして計算され、必要な箇所では**交換**が合成される。`qif` の二つの枝は文字どおり
   同じ順序付き文脈を受け取る。副条件（一階の `await`、`expose`、`if`、Bool を含まない `embed`、一階の
   `qcqc` の `qif`）はここでもう一度検査される。

利用者が分割や交換を書くことはない。エラボレータがすべてを合成する。

### 3.10 エラー

エラーは標準エラー出力に `error: 行:列: 種類: メッセージ` の形で報告され、`qifc` は終了状態 1 で終わる。
種類は次のとおりである。

| 種類 | 原因 |
|---|---|
| `ParseError` | 構文エラー |
| `UnboundVar` | 未知の識別子 |
| `LinearUnused` | 線形変数が一度も使われない |
| `LinearDuplicate` | 線形変数が二度使われる |
| `BranchResourceMismatch` | `qif`/`if` の枝が異なる変数を消費する |
| `PrematureAwait` | 一階でない成分への `await`/`expose` |
| `BoolInQMode` | `embed` の中の `Bool`、`true`/`false`、古典 `if` |
| `MeasInQMode` | `embed` の中の `meas` |
| `GlobalInQMode` | `embed` の中での大域定義の実体化 |
| `QOnlyInCMode` | `embed` の外の Q モード構文 |
| `HigherOrderCif` | 結果が高階の古典 `if` |
| `SeqBinderMisuse` | `let h ◁ q` の束縛子の誤用、または本体が `◁` 組でない |
| `TypeMismatch` | 単一化の失敗（「…: expected T, but got U」）や不正な型 |
| `AmbiguousType` | 型を推論できない束縛子（「add a type annotation」） |
| `DialectError` | 未知の方言、または `qcqc` 方言での高階の `qif` |
| `DuplicateDef` | 同じ名前の二重定義 |
| `NoMain` | 「the program has no `def main`」 |
| `InternalError` | 内部の不変条件の破れ（起きないはずのもの） |

#### `examples/bad/` の拒否例

以下の各ファイルは拒否される。示したメッセージは `lake exe qifc examples/bad/FILE.qif` の実際の出力で
ある（メッセージ本文は英語のまま）。

**`premature_await.qif`**

```text
-- PrematureAwait: the left component of qif c then X else I has type Q ⊸ Q (not first-order).
def main = λc. embed { await (qif c then X else I) }
```

```text
error: 2:24: PrematureAwait: await needs a first-order left component, but it has type Q ⊸ Q: a pending function cannot be awaited; apply it first, e.g. let h ◁ q = … in (h x ◁ q) |> await
```

**`branch_mismatch.qif`**（`else` 枝から `g` が抜けた SWITCH）

```text
    let h ◁ q =
      qif c then (λy. g (f y)) else (λy. f y)
```

```text
error: 10:7: BranchResourceMismatch: the branches of qif must consume exactly the same linear variables: the then branch uses {g : Q ⊸ Q (bound at 7:7), f : Q ⊸ Q (bound at 6:7)}, the else branch uses {f : Q ⊸ Q (bound at 6:7)}
```

**`unused.qif`**

```text
def main = λ(x ⊗ y). x
```

```text
error: 2:18: LinearUnused: linear variable 'y' (bound at 2:18) is never used; every linear variable must be used exactly once
```

**`duplicate.qif`**

```text
def main = λx. embed { CX (x ⊗ x) }
```

```text
error: 2:32: LinearDuplicate: linear variable 'x' (bound at 2:13) is used more than once (first use at 2:28, second use at 2:32); linear variables are used exactly once
```

**`bool_in_embed.qif`**

```text
def main = λu. let b = meas u in embed { b }
```

```text
error: 2:42: BoolInQMode: variable 'b' : Bool (bound at 2:20) has a classical (Bool) type and cannot be used inside embed { … }; only Bool-free values can enter Q-mode
```

**`meas_in_embed.qif`**

```text
def main = λu. embed { meas u }
```

```text
error: 2:24: MeasInQMode: meas is a C-mode operation and cannot be used inside embed { … }; measure outside the embed and bind the result
```

**`higher_order_cif.qif`**

```text
def main = λu. if meas u then X else H
```

```text
error: 2:16: HigherOrderCif: the classical if must have a first-order result (QC-QC arXiv paper), but its branches have type Q ⊸ Q; use qif inside embed { … } for higher-order control
```

**`seq_binder.qif`**

```text
def main = λc. embed { let h ◁ q = qif c then X else H in (q ◁ h) }
```

```text
error: 2:60: SeqBinderMisuse: 'q' is bound by the right of ◁ in let h ◁ q and may only be used in the right component of the body
```

**`qcqc_higher_order.qif`**

```text
#dialect qcqc
def main = λc. embed { qif c then X else H }
```

```text
error: 3:24: DialectError: in the qcqc dialect (the QC-QC arXiv paper) qif must have a first-order result, but its branches have type Q ⊸ Q; use #dialect new or #dialect lics for higher-order qif
```

#### テストで扱われるその他の拒否

`QifProof/Test/Frontend.lean` は、次の各プログラムが表の種類で拒否されることをカーネルで検査する。

| プログラム | 種類 |
|---|---|
| `def main = λx. y` | `UnboundVar`（「unknown identifier 'y'」） |
| `def main = λ(x ⊗ y). embed { X (x ⊗ y) }` | `TypeMismatch` |
| `def main = λx x` | `ParseError` |
| `def main = λx. x` | `AmbiguousType`（「add a type annotation, e.g. λ(x : Q). …」） |
| `def f = H` | `NoMain` |
| `def D = H` の後に `def main = λx. embed { D x }` | `GlobalInQMode`（「bind it outside first, e.g. let y = D in …」） |
| `def main = λc. qif c then X else H` | `QOnlyInCMode` |
| `def main = embed { (λy. (X y ◁ I)) \|> expose }` | `PrematureAwait`（末尾 `Q ⊸ Q` が一階でない） |
| `def main = λ(c ⊗ x). embed { let h ◁ q = qif c then X else H in (h x ⊗ q) }` | `SeqBinderMisuse`（本体が `◁` 組でない） |

### 3.11 例題集

| ファイル | プログラム | 型 |
|---|---|---|
| `examples/switch.qif` | Z 脱位相と X 脱位相の SWITCH（既定の方言） | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/switch_ascii.qif` | 同じものを ASCII 構文で | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/switch_lics.qif` | 同じものを `lics` 方言で | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/choose_gate.qif` | `X`（制御 `\|1⟩`）と `H`（制御 `\|0⟩`）をコヒーレントに選ぶ | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/qcqc_choose.qif` | `qcqc` 方言の一階の `qif` | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/dephase.qif` | 測定と再準備: `λu. if meas u then \|1⟩ else \|0⟩` | `Q ⊸ Q` |
| `examples/bell.qif` | `embed { CX (H \|0⟩ ⊗ \|0⟩) }` | `Q ⊗ Q` |

SWITCH の ASCII 版:

```text
def Dz : Q -o Q = \u. if meas u then |1> else X |1>
def Dx : Q -o Q = fun u => let d = Dz in H (d (H u))

def main : Q * Q -o Q * Q = fun (c * x) =>
  let f = Dz in
  let g = Dx in
  embed {
    let h <| q =
      qif c then (\y. g (f y)) else (\y. f (g y))
    in (h x <| q)
    |> await
  }
```

---

## 4 コンパイラの構成とパス

### 4.1 概観

```text
 .qif source
   │  Qif/Frontend/{Lexer,Parser,Elab}.lean          Pass 1: elaboration
   ▼
 Program { globals, main : Term .c [] a }            C-mode derivation
   │  Qif/Dilate.lean                                Pass 2: dilation
   ▼
 Γ♯, α⃗ : Q, ζ⃗ : Q ⊸ I ⊢_Q M♯ : a♯                    pure Q-mode derivation
   │  Qif/Simplify.lean  (optional, --no-simplify)   Pass 3: simplification
   ▼
 same type, fewer higher-order cuts
   │  Qif/Compile.lean, Qif/Circuit/*.lean           Pass 4: compilation
   ▼
 Compiled Γ a = { r, s, circ : Circuit (Γ⁺ a⁻ ++ [r]) (Γ⁻ a⁺ ++ [s]) }
   │  Qif/Circuit/Lower.lean                         Pass 5: flat lowering
   ▼
 FlatCircuit (multi-controlled qubit gates)
   │  Qif/Qasm.lean, Qif/Viz.lean (printers)        OpenQASM 3 / OpenQASM 2 / diagrams
   ▼
 output
```

パスは `Qif/Compiler.lean` にまとめられている。`Passes`（三つの項のパス）、`pipeline opts t`（dilate、
必要なら simplify、compile）、`Artifact` レコード（`nIn`、`nOut`、`body`、`compiled`）、
`Program.compile` である。すべてのパスは全域的で構造的再帰なので、Lean のカーネルはパイプライン全体を
評価できる（`QifProof/Test/` のテストはこうして動く）。

### 4.2 パス 1 elaboration

入力はソーステキスト、出力は `globals`、`ctx = []`、`ty`、`main : Term .c [] ty` を持つ `Program`、
または構造化されたエラーである。エントリポイントは `Qif.Frontend.elabProgram` である。

内在的な構文 `Term m Γ a`（`Qif/Syntax.lean`）はモード、文脈、型で添字付けられており、存在する項は
型が正しい。文脈の管理は明示的なデータである。

- `Split Γ Γ₁ Γ₂` は `Γ` の変数を二つの前提にどう配るかを、順序を保って表す。
- `Exchange Γ Γ'` は文脈の置換であり、証明ではなくデータとして保持される。そのため同じ型の線どうしの
  交換も実行時に見えるままである。
- `mux` の二つの枝は一つの文脈を共有する。

モード別の構成子:

| 共通 | Q モードのみ | C モードのみ |
|---|---|---|
| `var`、`unit`、`exch`、`lam`、`app`、`pair`、`letUnit`、`letPair` | `gate`、`inj`、`cast`、`seq`、`letSeq`、`awaitQ`、`expose`、`assocL`、`assocR`、`interch`、`mux` | `embed`、`meas`、`bconst`、`ket`、`cif`、`glob` |

分割と交換を自動で合成する二段階のアルゴリズムは §3.9 で述べた。

### 4.3 パス 2 構文的 dilation

`Qif.dilate : Term .c Γ a → Dilated Γ a` は

$$
\Gamma^\sharp,\ \alpha_1 \dots \alpha_{n_{\rm In}} : 2,\ \zeta_1 \dots \zeta_{n_{\rm Out}} : 2 \multimap I \ \vdash_Q\ M^\sharp : a^\sharp
$$

を生成する。環境文脈 `env nIn nOut` は、すべての α の後にすべての ζ が並んだものである。α は
$|1\rangle$ に準備される環境入力、ζ は環境シンクであり、最後にトレースアウトされる物理的な出力線で、
清浄性は決して検査されない。

新しさは**位置的**である。各前提の環境は新しい位置のブロックであり、ブロックは前提の順に左から右へ
連結され、カウンタは要らない。その帰結:

- 大域定義（`glob`）の各実体化は自分のブロックを得る。
- 一度束縛され `mux` の両方の枝で使われる線形変数は、両方の枝で同じ位置を指す。

変換規則:

| C モードの構文 | dilation | 使う α / ζ |
|---|---|---|
| `meas` | `λu. let v ⊗ e = CX (u ⊗ α) in (ζ e ; v)`: 元の線が Bool、コピー（α = $\|1\rangle$ なので補数）は新しいシンクへ | 1 / 1 |
| `true`、`\|1⟩` | `α` | 1 / 0 |
| `false`、`\|0⟩` | `X α` | 1 / 0 |
| `if b then M₁ else M₀`（一階） | `let a ⊗ c = awaitQ (mux b♯ M₀' M₁') in (ζ_D c ; a)` | 両枝の和集合、釣り合いのシンク、制御用シンク ζ_D |
| `glob D` | `D` の dilation の新しいコピー | `D` 自身のブロック |
| `embed M` | `M` のまま | なし |

ここで `(ζ e ; v)` は `let () = ζ e in v` の略である。古典 `if` では両方の枝が同じ文脈を受け取る。
両枝の環境の和集合に、$z = \max(n_1 - m_1, n_0 - m_0)$ 本の釣り合いのシンクのブロックを加えたもの
である。枝 $b$ は*もう一方の*枝の α を、もう一方の枝のシンクと釣り合いのシンクに流し、残ったシンクを
定数 $|0\rangle$ = `inj 1 2 (cast ())` で埋める。その後、制御を新しい最後のシンク ζ_D に送るので、
枝の間の干渉は残らない。これはまさに古典的な分岐である（量子 `qif` にはこのような詰め物は決して
しない）。

`examples/dephase.qif`（`λu. if meas u then |1⟩ else |0⟩`）は α を 3 本、ζ を 3 本持つ本体に dilation
される。`--emit ir` で見られる（`?` はソース上の名前を持たない環境変数を表す）。

```text
-- Q-mode body (dilate → simplify), 0 closure(s)
(λ(x0 : Q). (let (x1 ⊗ x2) = (mux((let (x1 ⊗ x2) = (CX (x0 ⊗ ?)) in (let () = (? x2) in x1)), (let () = (let () = (? ?) in ()) in (X ?)), (let () = (let () = (? ?) in ()) in ?)) |> await) in (let () = (? x2) in x1)))
```

定理: `Qif.dilate_typed`、`Qif.dilate_quantum`（出力はどこにも Bool を含まない）、`Qif.cpm_eq_dilate`
（意味の正しさ、§6.9）。

### 4.4 パス 3 単純化

`Qif.simplify budget : Term .q Γ a → Term .q Γ a` は三つの書き換え規則を適用する。

| 規則 | 書き換え |
|---|---|
| R1（mux への押し込み） | `let h ◁ q = mux(c, t, e) in (h x ◁ q)` $\to$ `mux(c, t x, e x)` |
| R2（β） | `(λx. M) N` $\to$ `M[N/x]` |
| R3（組の β） | `let (x ⊗ y) = (M ⊗ N) in P` $\to$ `P[M/x, N/y]` |

R1 が健全なのは、両辺を制御の各基底状態のブロックに制限すると同じ適用になり、したがって重ね合わせ
に対しても線形写像が一致するからである。その副条件は内在的な構文では構成上成り立つ。二つの枝の適用は
まったく同じ資源 `x` を使い（mux の枝は文脈を共有する）、`q` はそのまま返される。

パスはボトムアップの走査で、候補の簡約基が残る間、最大 8 回繰り返される。一回のパスの中では、生成された
部分木を再訪しない。ただし R1 が作った二つの枝の適用には β を一歩ずつ適用する。書き換えは結果の節点数が
`budget`（既定 4096、`--budget N`）以下のときだけ採用される。そうでなければ元の部分木が残り、通常の
cut としてコンパイルされる。したがって正しさも進行も最適化には依存しない。

代入 `substAt` は**位置的かつ線形**である。置き換える変数は `Split` で位置を特定され、代入される項の
環境線（α、ζ）は自由変数であって決して付け直されない。`mux` の中では、共有文脈の変数は両方の枝で
同じ項により、同じ結果文脈で置き換えられる。

SWITCH では単純化によって高階の cut がすべて消える。本体
`let h ◁ q = mux(c, λy. g (f y), λy. f (g y)) in (h x ◁ q) |> await` は
`mux(c, g (f x), f (g x)) |> await` になり、束縛された脱位相チャネルを展開した後は一階の項になる。
`examples/choose_gate.qif` では:

```text
-- Q-mode body (dilate → simplify), 0 closure(s)
(λ(x0 : Q ⊗ Q). (let (x1 ⊗ x2) = x0 in (mux(x1, (H x2), (X x2)) |> await)))
-- compiled circuit: 70 records, work 1 → 1
```

定理: `Qif.denoteQ_simplify`（どの budget でも純粋な意味論が保たれる）、`Qif.sem_simplify`、
`Qif.simplify_ctx`。

### 4.5 パス 4 コンパイル

#### 値の不変条件

$\Gamma \vdash A$ のコンパイルされた値は

```lean
structure Compiled (Γ : Ctx) (a : Ty) where
  r : Nat        -- packed work input dimension
  s : Nat        -- packed work output dimension
  circ : Circuit (inputs Γ a ++ [r]) (outputs Γ a ++ [s])
```

であり、次を満たすユニタリ $C : \Gamma^+ A^- R \to \Gamma^- A^+ S$ である（tex の式 (1)）。

$$
C(\psi \otimes |0\rangle_R) = V\psi \otimes |0\rangle_S .
$$

$V$ は表示 $\llbracket t\rrbracket_Q$ である。ワークレジスタは各側で一本にまとめられた線であり、$R$ と
$S$ は異なってよい（`inj n N` では $R = N$、$S = n$）。

#### 回路 IR

`Qif/Circuit/Basic.lean` はポート列の間の `Circuit xs ys` を定義する。

| 構成子 | 意味 |
|---|---|
| `id xs` | 恒等 |
| `gate g` | 基本ゲート（`x y z h s sdg t tdg cx cz swap ccx`、qudit シフト `xd`） |
| `bswap xs ys` | 隣り合う二つの線のブロックの交換 |
| `regroup xs ys` | 総次元が同じ線の分け直し（ビッグエンディアン） |
| `c₁ ⨾ c₂`（`comp`） | 直列合成 |
| `par c₁ c₂` | 並列合成 |
| `mux a₀ a₁` | 制御付きの選択。**制御は最後の線** |
| `adjoint c` | 逆回路 |

派生形として `ctrl`、`muxGate`、`closeFirst`、`closeAll` がある。レコード数（`Circuit.records`）は各
`gate` と各 `bswap` を 1 と数え、`id` と `regroup` は 0 と数える。

#### コンパイル戦略

`Qif.compile` は `docs/qif-machine.tex` の左から右への固定の後順に従う（前提は左から右、`mux` は制御、
枝 0、枝 1 の順）。

| 規則 | 回路 |
|---|---|
| `var` | 配線 |
| `unit` | 空 |
| `gate` | そのゲート |
| `inj n N` | $n \cdot N$ 上のユニタリで $R = N$、$S = n$ |
| `cast` | `regroup` |
| `lam`、`exch`、`awaitQ`、`expose`、`assocL`、`assocR`、`interch` | 前提の前後の配線 |
| `pair`、`seq`、`letUnit` | 並列合成、ワーク $r_1 r_2$ |
| `mux` | 制御が先、両枝をワーク次元の `lcm` に詰め、制御を最後にした `Circuit.mux` |
| cut（`app`、`letPair`、`letSeq`） | cut 式 $T$ の正のポートをすべて合成でつなぎ（生産者が先）、次に保留された負の葉 $T^-$ を葉の順に一本ずつ閉じる |

項の閉鎖数は `Term.closures` であり、その cut 全体にわたる $|T^-|$ の和である。

#### 保留線を閉じる マクロと補題 1

合成の後、cut は最初の線 $w$ が保留されたユニタリ $U : (w, \text{data}) \to (w, \text{data}')$ を残す。
その出力を入力に戻さなければならない。`Circuit.closeFirst U` は形 $w$ の借用レジスタ二本 $s, t$ を
使ってこれを閉じる（tex の式 (4)）。

$$
U_{\text{data},s}\ ;\ U^\dagger_{\text{data},t}\ ;\ \mathrm{SWAP}_{s,t}\ ;\ U_{\text{data},t}
$$

これにブロック交換の配線が挟まる。

| 段 | 回路 | その後の配置 |
|---|---|---|
| 0 | 入力 | `data s t` |
| 1 | `bswap data [w,w]` | `s t data` |
| 2 | `id ⊗ bswap [w] data` | `s data t` |
| 3 | `U ⊗ id` | `s data' t` |
| 4 | `id ⊗ bswap data' [w]` | `s t data'` |
| 5 | `id ⊗ U†` | `s t data` |
| 6 | `SWAP ⊗ id` | `s t data`（`s` と `t` の中身が交換される） |
| 7 | `id ⊗ U` | `s t data'` |
| 8 | `bswap [w,w] data'` | `data' s t` |

**補題 1**（`Qif.Circuit.closeFirst_denote`）: $U$ が閉じる入力から閉じる出力へ*信号を送らない*、すなわち
（tex の式 (3)、`Mat.NonSignal`）

$$
\forall a,\ \exists b_a:\quad U^\dagger (a \otimes I)\, U = I \otimes b_a
$$

ならば

$$
\llbracket \mathtt{closeFirst}\ U\rrbracket = \Big(\textstyle\sum_i U_{ii}\Big) \otimes I_s \otimes I_t
$$

が成り立つ。ここで $\sum_i U_{ii}$ は閉じる線についての部分トレース `Mat.ptrace1` であり、ユニタリで
ある（`closeFirst_ptrace1_unitary`）。借用レジスタは変化せずに戻るので、ワークレジスタに合流する。
`closeAll` は保留された葉について `closeFirst` を繰り返す。各段の合法性（`ClosesLegal`）こそが、因果的
基本補題がすべての導出について証明するものである（§6.7）。

#### 抽象機械

`Qif/Machine.lean` は同じ戦略を小ステップの機械として実装する。構成は次のとおりである。

- `⟨eval D, K⟩`: 導出 `D` を評価する。
- `⟨ret v, K⟩`: 回路の値がスタックに戻る。
- `⟨build r v⃗, K⟩`: 規則のインスタンスの子がすべて終わった。
- `⟨link U w⃗, K⟩`: 正のポートがつながれた cut で、閉じるべき保留の葉 `w⃗` が残っている（一歩に一つの
  `closeFirst`）。

コスト（`Machine.cost`）は tex のコストである。葉は 1 歩、子が $k > 0$ 個の規則は $k + 2$ に子のコストを
足したもの、cut はさらに $|T^-| + 1$ を加える。定理 `Machine.step_deterministic`、`Machine.progress`、
`Machine.terminates`、`Machine.run_eq_compile` は §6.8 で述べる。`QifProof/Test/MachineExample.lean` は
`G = T` として `(λf. f x) G` 上の機械の動きを追う。閉鎖は一つで、そのフラット回路は
`T q1; T† q1; T q0` である。

### 4.6 パス 5 フラットな低水準化と OpenQASM

`Qif.lower : Circuit xs ys → Except String FlatCircuit` は構造化された回路を、多重制御の量子ビット
ゲートの列に変える。

- 次元 $2^k$ の線は $k$ 量子ビットで、最上位ビットが先（ビッグエンディアン）。次元 1 の線は量子ビットを
  持たない。それ以外の次元と qudit シフト `xd` はエラー（「lowering failed」）として報告される。
- `id`、`regroup`、`bswap` は**ゲートを出さない**。量子ビットの付け替えだけを行う。
- `comp` は連結し、`par` は二つの半分を互いに素な量子ビット上で低水準化する。
- `adjoint` は逆向きに低水準化し、各ゲートをその随伴に置き換える。
- `mux a₀ a₁`（制御量子ビット `q`）は、`q` に**負の**制御を加えた枝 0 を出し、次に**正の**制御を加えた
  枝 1 を出す。付け替えは無料なので、二つの枝は異なる配置 $o_0 \neq o_1$ で終わりうる。そのとき枝 0 の
  後に `fixup o₀ o₁` が続く。これは同じく `q` で負に制御された SWAP で、枝 0 の結果を配置 $o_1$ に移す。

`FlatCircuit` は `nQubits`、ゲート列、入力線の物理量子ビット（`inputs`、常に `0 … n−1`）、出力線の
物理量子ビット（`outputs`、置換）を記録する。各 `FlatGate` は `QGate`
（`x y z h s sdg t tdg cx cz swap ccx`）、極性付きの制御の列、標的量子ビットからなる。

正しさ: `Qif.lower_denote_eq`（`lower c = .ok f` ならば
$\llbracket f\rrbracket = P_{\rm out}\,\llbracket c\rrbracket\,P_{\rm in}^\dagger$）。

`Qif/Qasm.lean` の OpenQASM 出力器と `Qif/Viz.lean` の図の出力器は、フラット回路の上に載る小さな
信頼された整形出力器である（§5.3〜§5.8）。`Qif/Simulate.lean` の入力状態シミュレータは、検証済みの
シミュレータの上に載る駆動コードである（§5.10）。

### 4.7 代表例の規模

| パイプライン | 閉鎖 | IR レコード | ワーク $R \to S$ | 環境 | フラット回路 |
|---|---:|---:|---|---|---|
| `examples/switch.qif`（dilate → simplify → compile） | 0 | 976 | 1 → 1 | 6 α / 6 ζ | 8 量子ビット、18 ゲート（SWAP 6）、制御 2 以下 |
| `examples/switch.qif --no-simplify`（dilate → compile） | 4 | 13304 | 256 → 256 | 6 α / 6 ζ | 16 量子ビット、198 ゲート（SWAP 84）、制御 1 以下 |
| 手書きの `switchSimp`（`lake exe smoke`） | 0 | 952 | 1 → 1 | 6 α / 6 ζ | 8 量子ビット、18 ゲート（SWAP 6）、制御 2 以下 |
| 手書きの `switchRaw`（`lake exe smoke`） | 3 | 7583 | 64 → 64 | 6 α / 6 ζ | 14 量子ビット、108 ゲート（SWAP 66）、制御 1 以下 |

単純化なしでは、表層プログラムは手書きの項より閉鎖が一つ多い。elaboration された `main` が組の引数と
二つのチャネルを `let` で束縛し、それらが cut になるためである（`Qif.Frontend.Test.switch_closures`:
単純化なしで 4、単純化ありで 0）。各閉鎖は二量子ビットを借用するので、ワークレジスタは
$2^{2 \cdot 4} = 256$ になる。手書きの項のフラット回路の規模は `QifProof/Test/Lower.lean` で検査される。

---

## 5 回路合成とアセンブリと可視化とシミュレーション

### 5.1 `qifc` コマンドラインリファレンス

`lake exe qifc --help` は次の使い方の説明を表示する（本文は英語のまま）。

```text
usage: qifc [--dialect new|qcqc|lics] [--no-simplify] [--budget N]
            [--emit ir|flat|qasm3|qasm2|viz|svg|stats|sim] [--input SPEC] [--width N]
            [--out FILE] (FILE.qif | --example switch)
  --dialect D     surface dialect (default: the file's #dialect directive, else new)
  --no-simplify   skip the β/mux simplification pass
  --budget N      simplification budget (default 4096)
  --emit TARGET   what to print (default qasm3):
      ir      elaborated program and compiled Q-mode body
      flat    flat qubit circuit: assembly-like listing with the role of every qubit
      qasm3   OpenQASM 3.0 (stdgates.inc), with documented wire roles and prog aliases
      qasm2   OpenQASM 2.0 (qelib1.inc), exact decompositions of the controlled gates
      viz     Unicode circuit diagram (one row per qubit, one column per gate)
      svg     standalone SVG circuit diagram (save it with --out FILE.svg)
      stats   size statistics
      sim     exact simulation over Q(zeta8): without --input, cleanliness of the work
              register and the Choi matrix; with --input, the output state on that input
  --input SPEC    (sim) program input state: one character per program-input qubit, in
                  the order of the prog input wires (big-endian): 0 -> |0>, 1 -> |1>,
                  + -> |+>, - -> |->; or #k for basis state k of the whole program-input
                  register (e.g. for qudit inputs).  Environment inputs alpha are |1>, the
                  work register |0>, environment sinks zeta are traced out.
  --width N       (viz) maximum line width in characters (default 100); long circuits are
                  wrapped into panels
  --out FILE      write the output to FILE instead of standard output
  --example NAME  compile a built-in example instead of a file (available: switch)
  --help          show this message
Wire roles: prog = program input/output, alpha = environment input prepared in |1>,
zeta = environment sink (traced out, never measured), work = clean ancilla (|0> in and out).
```

Lake 経由で `lake exe qifc 引数…` として実行する。オプションの順序は任意である。

| オプション | 既定値 | 意味 |
|---|---|---|
| `FILE.qif` | | ソースファイル（入力はちょうど一つ） |
| `--example switch` | | ファイルの代わりに組み込みの `examples/switch.qif` の写しを使う |
| `--dialect new\|qcqc\|lics` | ファイルの `#dialect`、なければ `new` | 表層の方言。指令より優先する（§3.8） |
| `--no-simplify` | 単純化あり | パス 3（β/mux の単純化）を省く |
| `--budget N` | `4096` | 単純化の規模の予算 |
| `--emit ir` | | elaboration されたプログラム、dilation（と単純化）後の Q モード本体、その閉鎖数、回路の規模（§5.7） |
| `--emit flat` | | フラットな量子ビット回路。各量子ビットの役割付きのアセンブリ風の一覧（§5.5） |
| `--emit qasm3` | **既定** | `ctrl @` / `negctrl @` 修飾子、線の役割の説明、`prog` の別名付きの OpenQASM 3.0（§5.3） |
| `--emit qasm2` | | `qelib1.inc` 上の OpenQASM 2.0（厳密な分解付き、§5.4） |
| `--emit viz` | | フラット回路の Unicode テキスト図（§5.8） |
| `--emit svg` | | フラット回路の単体の SVG 図（§5.8） |
| `--emit stats` | | 規模の統計（§5.6） |
| `--emit sim` | | 厳密なシミュレーション: ワークレジスタの清浄性と Choi 行列（§5.9） |
| `--input SPEC` | | `--emit sim` と併用: 一つのプログラム入力に対する出力状態（§5.10） |
| `--width N` | `100` | `--emit viz` と併用: 一行の最大文字数。長い回路はパネルに折り返される |
| `--out FILE` | 標準出力 | 出力を標準出力ではなく `FILE` に書く |
| `--help` | | 上の使い方の説明を表示する |

終了状態: 成功なら `0`。コンパイルエラー（`error: 行:列: 種類: メッセージ`）または低水準化のエラー
（`error: lowering failed: …`）なら `1`。コマンドラインのエラーなら `2` で、このとき使い方の説明が
標準エラー出力に出る。

`--out FILE` を指定しない限り、出力は標準出力に出る。たとえば
`lake exe qifc examples/switch.qif --emit svg --out switch.svg` とすると、コマンドは `wrote switch.svg`
と報告する。

### 5.2 線の配置と役割

コンパイルされたプログラムの各線は四つの役割のいずれかを持つ。本マニュアルではこれを
**`[prog | α | ζ | work]`** と書く。

| 役割 | 出力中のタグ | 意味 |
|---|---|---|
| `prog` | `prog` | プログラムの線。入力側では `main` の引数で、分かる場合はソース上の名前（SWITCH では `c`、`x`。分からなければ `arg`、`arg.0`、`arg.1`、…）、出力側ではその結果（`ret`、`ret.0`、…）、開いた項では文脈変数 `x0, x1, …` |
| `α` | `alpha` | 環境入力。$\|1\rangle$ に準備される（`reset; x`） |
| `ζ` | `zeta` | 環境シンク。最後に破棄（トレースアウト）され、測定も検査もされない |
| `work` | `work` | まとめられたワークレジスタ。$\|0\rangle$ に準備され、検証済みの `compile_spec` により $\|0\rangle$ に戻ることが保証される |

線の**順序**はコンパイルされた成果物に従う。

- 入力: $\Gamma^{\sharp+}$、次に $\alpha_1 \dots \alpha_{n_{\rm In}}$、次に $a^{\sharp-}$、次にワークレジスタ $[r]$。
- 出力: $\Gamma^{\sharp-}$、次に $\zeta_1 \dots \zeta_{n_{\rm Out}}$、次に $a^{\sharp+}$、次にワークレジスタ $[s]$。

`main` は閉じている（$\Gamma = [\,]$）ので、型 $A \multimap B$ のプログラムでは入力は `α | arg | work`、
出力は `ζ | ret | work` となる。物理量子ビットは入力の順に番号付けされる。出力の配置は、回路の後で各
出力線をどの物理量子ビットが運ぶかを示す。多量子ビットの線はビッグエンディアンである。次元 1 の線
（たとえば大きさ 1 のワークレジスタ）は量子ビットを持たず、`(no qubit)` と表示される。

SWITCH では `q[0]`〜`q[5]` が α₀…α₅、`q[6]` が引数 `c`（制御）、`q[7]` が引数 `x`（標的）である。
最後には結果 `ret.0`（標的）が `q[2]`、`ret.1`（制御）が入力 `c` と同じ物理量子ビット `q[6]` にあり、
六つのシンクは `q[0], q[1], q[5], q[3], q[4], q[7]` にある。引数の名前は `Qif/ParamNames.lean` がソース
から取り出し、すべての出力器が使う（`--emit stats` は `parameters  : c, x` と表示する）。

### 5.3 OpenQASM 3 出力の読み方

`lake exe qifc examples/switch.qif`（または `--emit qasm3`）の出力は次のとおりである。

```text
OPENQASM 3.0;
include "stdgates.inc";

// Generated by qifc, the Qif compiler, from its verified flat lowering (Qif.lower_denote_eq).
// source: examples/switch.qif
// program type: (Q ⊗ Q) ⊸ Q ⊗ Q
// pipeline: dilate → simplify → compile → lower
// 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate.
//
// Wire roles (all qubits live in the register q; a multi-qubit wire is big-endian):
//   prog   program wires: prepare the input state on the prog inputs and read the
//          result from the prog outputs (aliases prog_in_* / prog_out_* below).
//   alpha  environment inputs: prepared in |1> (reset, then x).
//   zeta   environment sinks: discarded at the end (traced out); never measured.
//
// Input layout:
//   q[0]        alpha0  alpha: environment input, prepared in |1>
//   q[1]        alpha1  alpha: environment input, prepared in |1>
//   q[2]        alpha2  alpha: environment input, prepared in |1>
//   q[3]        alpha3  alpha: environment input, prepared in |1>
//   q[4]        alpha4  alpha: environment input, prepared in |1>
//   q[5]        alpha5  alpha: environment input, prepared in |1>
//   q[6]        c       prog input
//   q[7]        x       prog input
//   (no qubit)  work    work: clean ancilla, initialized to |0>
// Output layout:
//   q[0]        zeta0  zeta: environment sink, discarded (traced out), never measured
//   q[1]        zeta1  zeta: environment sink, discarded (traced out), never measured
//   q[5]        zeta2  zeta: environment sink, discarded (traced out), never measured
//   q[3]        zeta3  zeta: environment sink, discarded (traced out), never measured
//   q[4]        zeta4  zeta: environment sink, discarded (traced out), never measured
//   q[7]        zeta5  zeta: environment sink, discarded (traced out), never measured
//   q[2]        ret.0  prog output
//   q[6]        ret.1  prog output
//   (no qubit)  work   work: returned to |0> (verified compile_spec)

qubit[8] q;

// Named views of the program wires (aliases of q; the gates below address q).
let prog_in_c = q[6];
let prog_in_x = q[7];
let prog_out_ret_0 = q[2];
let prog_out_ret_1 = q[6];

// alpha: environment inputs, prepared in |1>.
reset q[0];
x q[0];
reset q[1];
x q[1];
reset q[2];
x q[2];
reset q[3];
x q[3];
reset q[4];
x q[4];
reset q[5];
x q[5];

// prog inputs: prepare the program input state here, on prog_in_c = q[6], prog_in_x = q[7].

// Gates (18), in execution order:
negctrl @ h q[6], q[7];
negctrl @ cx q[6], q[7], q[0];
negctrl @ negctrl @ x q[6], q[7], q[1];
negctrl @ negctrl @ swap q[6], q[7], q[2], q[1];
negctrl @ h q[6], q[2];
negctrl @ cx q[6], q[2], q[3];
negctrl @ negctrl @ x q[6], q[2], q[4];
negctrl @ negctrl @ swap q[6], q[2], q[5], q[4];
negctrl @ swap q[6], q[7], q[5];
negctrl @ swap q[6], q[2], q[7];
ctrl @ cx q[6], q[7], q[3];
ctrl @ negctrl @ x q[6], q[7], q[4];
ctrl @ negctrl @ swap q[6], q[7], q[5], q[4];
ctrl @ h q[6], q[5];
ctrl @ cx q[6], q[5], q[0];
ctrl @ negctrl @ x q[6], q[5], q[1];
ctrl @ negctrl @ swap q[6], q[5], q[2], q[1];
ctrl @ h q[6], q[2];

// End of circuit.
// prog output ret.0: prog_out_ret_0 = q[2]
// prog output ret.1: prog_out_ret_1 = q[6]
// zeta sinks q[0], q[1], q[5], q[3], q[4], q[7]: discarded (traced out); never measured or checked.
// To sample the result, measure the prog outputs, e.g. `bit r = measure prog_out_ret_0;`.
```

読み方:

- **修飾子**。`ctrl @ G a, b…` は制御 `a` が $|1\rangle$ のとき標的に `G` を作用させ、
  `negctrl @ G a, b…` は $|0\rangle$ のとき作用させる。修飾子は重ねられる。
  `negctrl @ negctrl @ x q[6], q[7], q[1]` は `q[6]` と `q[7]` がともに $|0\rangle$ のとき `q[1]` を反転する。
  制御が先に並び、その後にゲート自身の被演算子が続く（`cx` ならその制御と標的、`swap` なら交換される
  二つの量子ビット）。
- **二つの枝**。ゲート 1〜10 は制御量子ビット `q[6]` で負に制御されている。これは外側の `mux` の枝 0、
  すなわち `else` 枝 `λy. f (g y)` である。ゲート 11〜18 は `q[6]` で正に制御されている。これは枝 1、
  `then` 枝 `λy. g (f y)` である。
- **脱位相チャネル**。各脱位相チャネルは四つのゲートにコンパイルされる。枝 0 では `g = Dx` が先に動く。
  標的への `h`、測定されたビットを α₀（`q[0]`）にコピーする `cx`、そして二重制御の `x` と二重制御の
  `swap` で α₁、α₂ 上に実現された古典 `if`、最後にもう一度 `h`。続いて `f = Dz` が α₃〜α₅ 上で動く。
  枝 1 では `f = Dz` が先に α₃〜α₅ 上で、`g = Dx` が後で α₀〜α₂ 上で動く。**各チャネルインスタンスは両方の
  枝で同じ環境量子ビットを使う**。これが §1.5 で述べた共有であり、ゲート列の上で目に見える。
- **調整の SWAP**。ゲート 9 と 10（`negctrl @ swap q[6], q[7], q[5]` と `negctrl @ swap q[6], q[2], q[7]`）は
  低水準化の `fixup` である。枝 0 の結果を枝 1 が終わる量子ビット配置へ移し、両方の枝が結果を同じ量子
  ビットに残すようにする。
- **回路の使い方**。プログラムの入力を `q[6]`（`prog_in_c`、制御）と `q[7]`（`prog_in_x`、標的）に
  準備してゲートを実行し、出力を `q[2]`（`prog_out_ret_0`、標的）と `q[6]`（`prog_out_ret_1`、制御）から
  読み、ζ 量子ビットは無視（トレースアウト）する。
  ζ 量子ビットを測定したり事後選択したりしてはならない。それらは測定の環境を保持しており、それで条件付け
  するとチャネルが変わってしまう。

単純化後の SWITCH はワーク量子ビットを必要としない。Q モードで `inj` やケットを使うプログラムはワーク
レジスタを使う。`examples/bell.qif`（`embed { CX (H |0⟩ ⊗ |0⟩) }`）では二つのケットが二つのワーク量子
ビットから来る。それらは $|0\rangle$ に準備され（`reset`）、プログラムの出力になる。ゲートは
`h q[0]; cx q[0], q[1];` である。

### 5.4 OpenQASM 2 出力

`--emit qasm2` は `include "qelib1.inc";` を用いる OpenQASM 2.0 を対象とする。各フラットゲートは
`cx cy cz ch ccx cu1 ry` に**厳密に**（近似なし、大域位相のずれなし）分解され、負の制御は `x` による
共役で扱う。三重制御の X は清浄な補助量子ビット `anc[0]` を一つ使う。これは必要なときだけ宣言され、
$|0\rangle$ に戻される。

| フラットゲートの追加の制御 | 対応するゲート |
|---|---|
| なし | すべてのゲート |
| 1 | `x y z h s sdg t tdg cx cz swap ccx` |
| 2 | `x y z h s sdg t tdg cx cz swap` |
| 3 | `x z` |

それ以外の組み合わせは、`--emit qasm3` を勧めるエラーとして報告される。ヘッダと配置のコメントは
OpenQASM 3 と同じである。SWITCH では最初の枝は次のように始まる。

```text
qreg q[8];
// Clean ancilla for triply controlled X: starts and ends in |0>.
qreg anc[1];
reset anc[0];
…
// Gates (18 flat gates, decomposed into qelib1.inc):
x q[6];
ch q[6], q[7];
ccx q[6], q[7], q[0];
x q[7];
ccx q[6], q[7], q[1];
cx q[1], q[2];
ccx q[6], q[7], anc[0];
ccx q[2], anc[0], q[1];
ccx q[6], q[7], anc[0];
cx q[1], q[2];
x q[7];
…
```

ここで `x q[6]; … x q[6];` は負の制御を共役で扱い、`ch` は制御 Hadamard である。二重制御の swap
`negctrl @ negctrl @ swap q[6], q[7], q[2], q[1]` は `cx q[1], q[2]` と、`anc[0]` を介した三重制御 X と、
`cx q[1], q[2]` になる。

### 5.5 フラット回路の一覧

`--emit flat` は検証済みの `FlatCircuit` をそのまま表示する。

```text
; source: examples/switch.qif
; program type: (Q ⊗ Q) ⊸ Q ⊗ Q
; pipeline: dilate → simplify → compile → lower
flat circuit: 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
inputs  [0, 1, 2, 3, 4, 5, 6, 7]
outputs [0, 1, 5, 3, 4, 7, 2, 6]
; input qubits (wire order; a multi-qubit wire is big-endian):
;   q0  alpha0  alpha, prepared |1>
;   q1  alpha1  alpha, prepared |1>
;   q2  alpha2  alpha, prepared |1>
;   q3  alpha3  alpha, prepared |1>
;   q4  alpha4  alpha, prepared |1>
;   q5  alpha5  alpha, prepared |1>
;   q6  c       prog input
;   q7  x       prog input
; output qubits:
;   q0  zeta0  zeta, traced out (never measured)
;   q1  zeta1  zeta, traced out (never measured)
;   q5  zeta2  zeta, traced out (never measured)
;   q3  zeta3  zeta, traced out (never measured)
;   q4  zeta4  zeta, traced out (never measured)
;   q7  zeta5  zeta, traced out (never measured)
;   q2  ret.0  prog output
;   q6  ret.1  prog output
; gates, in execution order (ctrl = control on |1>, negctrl = control on |0>):
 1  negctrl(q6) h q7
 2  negctrl(q6) cx q7 q0
 3  negctrl(q6) negctrl(q7) x q1
 4  negctrl(q6) negctrl(q7) swap q2 q1
 5  negctrl(q6) h q2
 6  negctrl(q6) cx q2 q3
 7  negctrl(q6) negctrl(q2) x q4
 8  negctrl(q6) negctrl(q2) swap q5 q4
 9  negctrl(q6) swap q7 q5
10  negctrl(q6) swap q2 q7
11  ctrl(q6) cx q7 q3
12  ctrl(q6) negctrl(q7) x q4
13  ctrl(q6) negctrl(q7) swap q5 q4
14  ctrl(q6) h q5
15  ctrl(q6) cx q5 q0
16  ctrl(q6) negctrl(q5) x q1
17  ctrl(q6) negctrl(q5) swap q2 q1
18  ctrl(q6) h q2
```

- `;` で始まる行はコメントで、ソース、型、パイプライン、各入出力量子ビットの役割を示す。
- `inputs [i₀, i₁, …]`: 各入力量子ビットの物理量子ビットを入力線の順に並べたもの（常に恒等）。
- `outputs [o₀, o₁, …]`: 各出力量子ビットの物理量子ビットを出力線の順に並べたもの（ここでは
  `ζ₀…ζ₅`、`ret.0`、`ret.1`）。
- 各ゲート行はゲート番号、`ctrl(qa)`/`negctrl(qb)` の接頭辞、ゲート名、標的量子ビットからなる。

この一覧が `Qif.lower_denote_eq` の対象である。その行列は、構造化回路の行列を配置の置換で共役したもの
である。

### 5.6 統計

`--emit stats` の項目:

| 項目 | 意味 |
|---|---|
| `type` | `main` の型 |
| `parameters` | `main` の引数のソース上の名前（SWITCH では `c, x`） |
| `pipeline` | `dilate → simplify → compile` または `dilate → compile` |
| `closures` | Q モード本体の `Term.closures`。負のポートの閉鎖（`closeFirst` マクロ）の数 |
| `IR records` | 構造化回路のゲートとブロック交換の数 |
| `work` | まとめられたワークの次元 $R \to S$ |
| `environment` | α 入力と ζ シンクの数 |
| `flat` | フラット回路の量子ビット数、ゲート数、SWAP 数、最大の制御数。または `not lowerable (…)` |
| `controls` | ヒストグラム `(制御の数, ゲート数)` |

### 5.7 IR の一覧

`--emit ir` は、elaboration されたプログラム（`-- elaborated program`）、エントリポイント、dilation
（と単純化）後の Q モード本体とその閉鎖数、コンパイルされた回路の規模を表示する。束縛子は `x0, x1, …`
と表示され、名前のない環境変数は `?` と表示される。量子条件分岐は内部の枝の順序（枝 0 = 制御
$|0\rangle$）で `mux(c, arm₀, arm₁)` と表示される。SWITCH では:

```text
-- elaborated program
def Dz : Q ⊸ Q :=
  (λ(x0 : Q). (if (meas x0) then |1⟩ else (embed { X } |1⟩)))
def Dx : Q ⊸ Q :=
  (λ(x0 : Q). ((λ(x1 : Q ⊸ Q). (embed { H } (x1 (embed { H } x0)))) Dz))
def main : (Q ⊗ Q) ⊸ Q ⊗ Q :=
  (λ(x0 : Q ⊗ Q). (let (x1 ⊗ x2) = x0 in ((λ(x3 : Q ⊸ Q). ((λ(x4 : Q ⊸ Q). embed { ((let x5 ◁ x6 = mux(x1, (λ(x5 : Q). (x3 (x4 x5))), (λ(x5 : Q). (x4 (x3 x5)))) in ((x5 x2) ◁ x6)) |> await) }) Dx)) Dz)))
-- entry: main : (Q ⊗ Q) ⊸ Q ⊗ Q
-- Q-mode body (dilate → simplify), 0 closure(s)
(λ(x0 : Q ⊗ Q). (let (x1 ⊗ x2) = x0 in (mux(x1, (let (x3 ⊗ x4) = (mux(… long first-order body …
-- compiled circuit: 976 records, work 1 → 1
```

（Q モード本体は一行の長い式なので、ここでは省略した。）`let` が β 簡約基 `(λx3. …) Dz` になって
いること、`else` 枝 `λy. f (g y)` が `mux` の枝 0 であること、C モードで使われたゲートが
`embed { … }` で包まれていることに注意されたい。

### 5.8 回路の可視化

`--emit viz` はフラット回路を Unicode のテキスト図として描く（`Qif/Viz.lean` の `Viz.text`）。物理量子
ビット一つにつき一行、ゲート一つにつき一列で、時間は左から右へ流れる。各行の左には量子ビット番号と
**入力**での役割（`α0 |1⟩`、`prog c` など）、右には**出力**での役割（`ζ0 (traced)`、`prog ret.0` など）が
付く。低水準化は量子ビットを無料で付け替えるので、一つの行の左右のラベルは異なりうる。記号は次の
とおりである。

| 記号 | 意味 |
|---|---|
| `●` | $\|1\rangle$ で働く制御（正の制御） |
| `○` | $\|0\rangle$ で働く制御（負の制御） |
| `⊕` | 制御付きゲートの X の標的（制御のない X は `[X]` と描く） |
| `[H]` `[Y]` `[Z]` `[S]` `[S†]` `[T]` `[T†]` | 標的上の箱で囲んだ一量子ビットゲート |
| `×` `×` | SWAP の両端 |
| `│` | 一つのゲートの量子ビットをつなぐ |
| `┼` | その縦線が、ゲートが触れない線と交差する箇所 |
| `»` `«` | パネルの区切り（下の `--width` を参照） |

```sh
lake exe qifc examples/switch.qif --emit viz
```

SWITCH の出力:

```text
Qif circuit diagram: 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
source: examples/switch.qif
program type: (Q ⊗ Q) ⊸ Q ⊗ Q
pipeline: dilate → simplify → compile → lower

gates 1–18 of 18
q0  α0 |1⟩ ───────⊕──────────────────────────────────────────⊕───────────── ζ0 (traced)
                  │                                          │
q1  α1 |1⟩ ───────┼──⊕──×────────────────────────────────────┼──⊕──×─────── ζ1 (traced)
                  │  │  │                                    │  │  │
q2  α2 |1⟩ ───────┼──┼──×──[H]──●──○──○─────×────────────────┼──┼──×──[H]── prog ret.0
                  │  │  │   │   │  │  │     │                │  │  │   │
q3  α3 |1⟩ ───────┼──┼──┼───┼───⊕──┼──┼─────┼──⊕─────────────┼──┼──┼───┼─── ζ3 (traced)
                  │  │  │   │   │  │  │     │  │             │  │  │   │
q4  α4 |1⟩ ───────┼──┼──┼───┼───┼──⊕──×─────┼──┼──⊕──×───────┼──┼──┼───┼─── ζ4 (traced)
                  │  │  │   │   │  │  │     │  │  │  │       │  │  │   │
q5  α5 |1⟩ ───────┼──┼──┼───┼───┼──┼──×──×──┼──┼──┼──×──[H]──●──○──○───┼─── ζ2 (traced)
                  │  │  │   │   │  │  │  │  │  │  │  │   │   │  │  │   │
q6  prog c ───○───○──○──○───○───○──○──○──○──○──●──●──●───●───●──●──●───●─── prog ret.1
              │   │  │  │                │  │  │  │  │
q7  prog x ──[H]──●──○──○────────────────×──×──●──○──○───────────────────── ζ5 (traced)

Legend:
  ●  control, active on |1⟩            ○  control, active on |0⟩
  ⊕  X target of a controlled gate (an uncontrolled X is drawn [X])
  [H] [Y] [Z] [S] [S†] [T] [T†]  single-qubit gate     × ×  SWAP of the two marked wires
  │  joins the qubits of one gate     ┼  that line crossing a wire the gate does not touch
  Left labels: role at the input; right labels: role at the output; » « : panel break.
  A multi-qubit wire is big-endian (label[0] is its most significant qubit).
  prog  program wire: prepare the input state on it / read the result from it
  α     environment input, prepared in |1⟩
  ζ     environment sink, discarded at the end (traced out), never measured
```

§5.3 と合わせて読むとよい。`q6` 上の制御 `c` は、枝 0 の十個のゲートでは `○`、枝 1 の八個のゲートでは
`●` を持ち、結果は `q2`（`prog ret.0`、標的）と `q6`（`prog ret.1`、制御）から出ていく。

`examples/choose_gate.qif` の出力（標的上の、負に制御された `H` 一つと正に制御された `X` 一つ）:

```text
Qif circuit diagram: 2 qubits, 2 gates (0 swaps), at most 1 control(s) per gate
source: examples/choose_gate.qif
program type: (Q ⊗ Q) ⊸ Q ⊗ Q
pipeline: dilate → simplify → compile → lower

gates 1–2 of 2
q0  prog c ───○───●── prog ret.1
              │   │
q1  prog x ──[H]──⊕── prog ret.0

Legend:
  ●  control, active on |1⟩            ○  control, active on |0⟩
  ⊕  X target of a controlled gate (an uncontrolled X is drawn [X])
  [H] [Y] [Z] [S] [S†] [T] [T†]  single-qubit gate     × ×  SWAP of the two marked wires
  │  joins the qubits of one gate     ┼  that line crossing a wire the gate does not touch
  Left labels: role at the input; right labels: role at the output; » « : panel break.
  A multi-qubit wire is big-endian (label[0] is its most significant qubit).
  prog  program wire: prepare the input state on it / read the result from it
```

#### パネル `--width N`

`--width N`（`--emit viz` 専用、既定は 100 文字）は一行の幅を制限する。ゲートの列は幅に収まる**パネル**
に詰められ、次のパネルへ続く線は `»` で終わり `«` で再開する。`--width 60` とすると SWITCH はゲート 10 の
後で分割される。これはちょうど二つの枝の境目である。

```text
gates 1–10 of 18 (panel 1/2)
q0  α0 |1⟩ ───────⊕────────────────────────────»
                  │
q1  α1 |1⟩ ───────┼──⊕──×──────────────────────»
                  │  │  │
q2  α2 |1⟩ ───────┼──┼──×──[H]──●──○──○─────×──»
                  │  │  │   │   │  │  │     │
q3  α3 |1⟩ ───────┼──┼──┼───┼───⊕──┼──┼─────┼──»
                  │  │  │   │   │  │  │     │
q4  α4 |1⟩ ───────┼──┼──┼───┼───┼──⊕──×─────┼──»
                  │  │  │   │   │  │  │     │
q5  α5 |1⟩ ───────┼──┼──┼───┼───┼──┼──×──×──┼──»
                  │  │  │   │   │  │  │  │  │
q6  prog c ───○───○──○──○───○───○──○──○──○──○──»
              │   │  │  │                │  │
q7  prog x ──[H]──●──○──○────────────────×──×──»

gates 11–18 of 18 (panel 2/2)
q0         «───────────────⊕───────────── ζ0 (traced)
                           │
q1         «───────────────┼──⊕──×─────── ζ1 (traced)
                           │  │  │
q2         «───────────────┼──┼──×──[H]── prog ret.0
                           │  │  │   │
q3         «─⊕─────────────┼──┼──┼───┼─── ζ3 (traced)
             │             │  │  │   │
q4         «─┼──⊕──×───────┼──┼──┼───┼─── ζ4 (traced)
             │  │  │       │  │  │   │
q5         «─┼──┼──×──[H]──●──○──○───┼─── ζ2 (traced)
             │  │  │   │   │  │  │   │
q6         «─●──●──●───●───●──●──●───●─── prog ret.1
             │  │  │
q7         «─●──○──○───────────────────── ζ5 (traced)
```

（全体図と同じヘッダと凡例はここでは省いた。）

> **端末についての注意**。この図はすべての文字が一桁を占めることを前提としている。東アジアの
> *曖昧幅*文字（`●`、`○`、`⊕`、`α`、`ζ` など）を全角幅で表示する端末やフォントでは、列がずれる。
> 曖昧幅を半角として扱うよう端末を設定するか、SVG 出力を使うこと。

#### SVG

`--emit svg` は同じ図を単体の SVG 文書として出力する（`Qif/Viz.lean` の `Viz.svg`）。灰色の線、役割で
色分けしたラベル（プログラムは青、α は橙、ζ は紫）、塗りつぶしと白抜きの制御点、`⊕` の標的、箱で
囲んだゲート、SWAP の×印、列の上のゲート番号、凡例を含む。ファイルに書き出して任意のウェブブラウザで
開ける。

```sh
lake exe qifc examples/switch.qif --emit svg --out switch.svg
```

SWITCH の図は 167 行の SVG である。最初のゲート（`q6` 上の白抜きの点と `q7` 上の箱を結んで描かれる、
負に制御された `H`）までの冒頭部分は次のとおりである。

```xml
<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" width="1062" height="566" viewBox="0 0 1062 566" font-family="Menlo, Consolas, 'DejaVu Sans Mono', monospace">
<title>Qif circuit diagram</title>
<rect x="0" y="0" width="1062" height="566" fill="#ffffff"/>
<text x="20" y="28" text-anchor="start" dominant-baseline="central" font-size="16" fill="#111827" font-weight="bold">Qif circuit: 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate</text>
<text x="20" y="50" text-anchor="start" dominant-baseline="central" font-size="13" fill="#374151">source: examples/switch.qif</text>
<text x="20" y="70" text-anchor="start" dominant-baseline="central" font-size="13" fill="#374151">program type: (Q ⊗ Q) ⊸ Q ⊗ Q</text>
<text x="20" y="90" text-anchor="start" dominant-baseline="central" font-size="13" fill="#374151">pipeline: dilate → simplify → compile → lower</text>
<text x="152" y="130" text-anchor="middle" dominant-baseline="central" font-size="10" fill="#9ca3af">1</text>
…
<line x1="110" y1="164" x2="942" y2="164" stroke="#9ca3af" stroke-width="1.2"/>
<text x="20" y="164" text-anchor="start" dominant-baseline="central" font-size="13" fill="#6b7280">q0</text>
<text x="98" y="164" text-anchor="end" dominant-baseline="central" font-size="13" fill="#c2410c">α0 |1⟩</text>
<text x="954" y="164" text-anchor="start" dominant-baseline="central" font-size="13" fill="#7e22ce">ζ0 (traced)</text>
…
<line x1="152" y1="404" x2="152" y2="444" stroke="#111827" stroke-width="1.5"/>
<circle cx="152" cy="404" r="5" fill="#ffffff" stroke="#111827" stroke-width="1.5"/>
<rect x="139" y="431" width="26" height="26" rx="4" fill="#eef2ff" stroke="#1f2937" stroke-width="1.2"/>
<text x="152" y="444" text-anchor="middle" dominant-baseline="central" font-size="14" fill="#111827">H</text>
…
</svg>
```

### 5.9 厳密シミュレータ

#### 厳密なスカラー ℚ(ζ₈)

シミュレーションはすべて厳密である。スカラーは円分体 ℚ(ζ₈) の元であり、四つの有理数として格納される。

$$
a + b\,\omega + c\,\omega^2 + d\,\omega^3, \qquad \omega = e^{i\pi/4},\quad \omega^4 = -1 .
$$

ゲート集合が生む振幅はすべてここに入る。$i = \omega^2$、$\sqrt2 = \omega - \omega^3$、
$1/\sqrt2 = \tfrac12(\omega - \omega^3)$ であり、複素共役は
$\overline{a + b\omega + c\omega^2 + d\omega^3} = a - d\omega - c\omega^2 - b\omega^3$ である。表示では
ゼロの項は省かれるので、`1/2ω + -1/2ω³` は $\tfrac12(\omega - \omega^3) = 1/\sqrt2$、
`1/2 + 1/4ω + -1/4ω³` は $\tfrac12 + \tfrac{\sqrt2}{4} \approx 0.854$ である。

#### `--emit sim`

`--emit sim` は疎なシミュレータ（`Qif/Sim.lean`。`Qif.Sim.run_spec` と `Qif.Sim.apply_eq_denote` で
行列意味論に等しいことが証明されている）を、α を $|1\dots1\rangle$、ワークレジスタを $|0\rangle$ に準備
して、系のすべての基底入力について実行し、次を表示する。

1. `work register returned clean: true|false`: すべての出力列でワークレジスタが $|0\rangle$ に戻って
   いるかどうか。
2. チャネル（環境シンクはトレースアウト）の **Choi 行列**。大きさは $d_{\rm In} d_{\rm Out}$ で、成分は
   $J[(i,o),(j,o')] = \Phi(|i\rangle\langle j|)[o,o']$、行は $i \cdot d_{\rm Out} + o$、列は
   $j \cdot d_{\rm Out} + o'$ である。正規化されていないので、トレースを保存するチャネルではトレースが
   $d_{\rm In}$ になる。
3. 型が `(Q ⊗ Q) ⊸ Q ⊗ Q` のプログラムに限り、入力が $|+\rangle|0\rangle$ のとき制御（最初の入力
   量子ビットで、出力では二番目の量子ビット）が $|+\rangle$ に見出される確率。

入力と出力の基底の添字はプログラムの線についてビッグエンディアンである。SWITCH では
$i = 2c + x$、$o = 2\,t + c$（出力は標的、制御の順）。

```text
work register returned clean: true
Choi matrix (16 × 16), exact entries in ℚ(ζ₈):
  1/2 0 0 0 0 0 0 0 0 1/2 0 0 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 1/2 0 0 0 0 0 0 0 0 0 0 1/2 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 1/2 0 0 0 0 0 0 1/2 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 0 0 1/2 0 0 0 0 0 0 0 0 1/2
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  1/2 0 0 0 0 0 0 0 0 1/2 0 0 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 1/2 0 0 0 0 0 0 1/2 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 1/2 0 0 0 0 0 0 0 0 0 0 1/2 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 0 0 1/2 0 0 0 0 0 0 0 0 1/2
P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: 3/4
```

行列の読み方: 対角ブロックは、各基底入力が完全に脱位相されることを示す（対角成分はどれも
$\tfrac12$ で、標的は一様に混合され、制御は変わらない）。たとえば行 0 と列 9 の非対角成分
（$i = 0, o = 0$ と $j = 2, o' = 1$）は、二つの制御の枝の間に残ったコヒーレンスである。このコヒーレンスが
$1/2$ ではなく $P(+) = 3/4$ を与える。同じ行列が、Kraus 演算子 $K_{ij}$ から作った Choi 行列とカーネルで
照合されている（`Qif.Examples.SwitchTest.simp_choi`）。

その他の例:

```text
$ lake exe qifc examples/bell.qif --emit sim
work register returned clean: true
Choi matrix (4 × 4), exact entries in ℚ(ζ₈):
  1/2 0 0 1/2
  0 0 0 0
  0 0 0 0
  1/2 0 0 1/2

$ lake exe qifc examples/dephase.qif --emit sim
work register returned clean: true
Choi matrix (4 × 4), exact entries in ℚ(ζ₈):
  1 0 0 0
  0 0 0 0
  0 0 0 0
  0 0 0 1
```

閉じたプログラム `bell.qif`（$d_{\rm In} = 1$）では「Choi 行列」は出力状態そのもの、すなわち Bell 状態
$\tfrac12(|00\rangle + |11\rangle)(\langle00| + \langle11|)$ である。`dephase.qif` では完全脱位相の Choi
行列である。`choose_gate.qif` では最後の行が
`P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: 1/2 + 1/4ω + -1/4ω³`、
すなわち $\tfrac12 + \tfrac{\sqrt2}{4}$ になる。

### 5.10 与えた入力のシミュレーション `--emit sim --input SPEC`

`--input SPEC` を付けると、シミュレータ（`Qif/Simulate.lean`）は特定のプログラム入力を一つ準備し、
すべての α を $|1\rangle$、ワークレジスタを $|0\rangle$ にして合成されたチャネルを実行し、環境シンク ζ を
トレースアウトして、次を表示する。

- ヘッダ: プログラム入力とその量子ビット、入力状態、環境、ワークレジスタ（およびそれがすべての入力
  基底状態で $|0\rangle$ に戻るかどうか）、プログラム出力とその量子ビット。
- プログラムの出力線上の出力密度行列 $\rho_{\rm out}$。成分は $r, p, c, s \in \mathbb{Q}$ による
  $r + p\sqrt2 + i\,(c + s\sqrt2)$ という形の厳密値で書かれる（これは同じ体 ℚ(ζ₈) = ℚ(√2, i) を、より
  読みやすい基底で書いたものである）。続いてそのトレースとエルミート性の検査。
- プログラム出力の各計算基底の結果 $z$ の確率 $P(z)$（厳密値と小数の両方）と、その総和。
- 各出力量子ビットの Z 基底の周辺分布 $P(0), P(1)$ と X 基底の周辺分布 $P(+), P(-)$。
- 照合: Choi 行列から $\mathrm{Tr}_{\rm in}[(\rho_{\rm in}^{T} \otimes I)\,J]$ として計算し直した同じ
  $\rho_{\rm out}$。さらに型が `(Q ⊗ Q) ⊸ Q ⊗ Q` のプログラムでは、`Examples.plusProb`（カーネルで
  検査される SWITCH テストの評価指標）との一致。

Stinespring 等長写像の列 $V|i\rangle$ は `--emit sim` と同じシミュレータから得られる。入力密度行列
$\rho_{\rm in}$ は有理数の行列であり、
$\rho_{\rm out} = \sum_{i,j} \rho_{\rm in}[i,j]\, \mathrm{Tr}_{\zeta,\rm work}(V|i\rangle\langle j|V^\dagger)$
である。

**SPEC の文法**。`SPEC` はプログラム入力レジスタの状態を表す。

- **プログラム入力量子ビット一つにつき一文字**。順序は `prog` 入力線のビッグエンディアン順である
  （まず $\Gamma^{\sharp+}$ のポート、次に `main` の引数。OpenQASM 出力とフラット回路一覧の
  `prog input` 行の順序と同じ）。

  | 文字 | 状態 |
  |---|---|
  | `0` | $\|0\rangle$ |
  | `1` | $\|1\rangle$ |
  | `+` | $\|+\rangle = (\|0\rangle + \|1\rangle)/\sqrt2$ |
  | `-`（または Unicode のマイナス記号 `−`） | $\|-\rangle = (\|0\rangle - \|1\rangle)/\sqrt2$ |

- **`#k`**: プログラム入力レジスタ全体の、添字 `k`（ビッグエンディアン）の計算基底状態。プログラム入力に
  量子ビットでないクディットが含まれるときは、この形しか使えない。
- **空文字列** `""`: プログラム入力を持たないプログラム（たとえば `bell.qif`）に使う。

環境入力とワークレジスタは常に自動で準備される。`SPEC` が指定するのは `prog` 入力だけである。

#### $|+\rangle|0\rangle$ 上の SWITCH

```sh
lake exe qifc examples/switch.qif --emit sim --input "+0"
```

```text
Exact simulation of the synthesized channel on a concrete input (arithmetic in ℚ(ζ₈) = ℚ(√2, i)).
program inputs  : c (q[6]), x (q[7])
input state     : |+⟩ ⊗ |0⟩  (c = |+⟩, x = |0⟩)
environment     : 6 α input(s) prepared in |1⟩; 6 ζ sink(s) traced out (never measured)
work register   : dimension 1 → 1, starts in |0⟩; returned to |0⟩ on every input basis state: true
program outputs : ret.0 (q[2]), ret.1 (q[6], the same physical qubit as input c)

Output state ρ_out of the program wires (4 × 4, basis |ret.0 ret.1⟩; exact entries r + p√2 + i·(c + s√2) with r, p, c, s ∈ ℚ):
        |00⟩  |01⟩  |10⟩  |11⟩
  |00⟩  1/4   1/4   0     0
  |01⟩  1/4   1/4   0     0
  |10⟩  0     0     1/4   0
  |11⟩  0     0     0     1/4
trace ρ_out = 1 ≈ 1.000000    Hermitian: true

Computational-basis outcome probabilities P(z), z = |ret.0 ret.1⟩:
  P(|00⟩) = 1/4 ≈ 0.250000
  P(|01⟩) = 1/4 ≈ 0.250000
  P(|10⟩) = 1/4 ≈ 0.250000
  P(|11⟩) = 1/4 ≈ 0.250000
  sum of P(z) = 1 ≈ 1.000000

Marginals of each output qubit (Z basis: P(0), P(1); X basis: P(+), P(−)):
  ret.0 (q[2]):
    Z basis: P(0) = 1/2 ≈ 0.500000    P(1) = 1/2 ≈ 0.500000
    X basis: P(+) = 1/2 ≈ 0.500000    P(−) = 1/2 ≈ 0.500000
  ret.1 (q[6], the same physical qubit as input c):
    Z basis: P(0) = 1/2 ≈ 0.500000    P(1) = 1/2 ≈ 0.500000
    X basis: P(+) = 3/4 ≈ 0.750000    P(−) = 1/4 ≈ 0.250000

Cross-checks:
  ρ_out through the Choi matrix, Tr_in[(ρ_inᵀ ⊗ I) J]: identical (exact)
  Examples.plusProb (P(+) of the second output qubit on input |+⟩|0⟩; for the SWITCH this is the control) = 3/4: agrees with P(+) of ret.1 (q[6])
```

読み方。制御の出力は `ret.1` で、`q[6]` 上にある。これは入力 `c` と同じ物理量子ビットである。その
X 基底の周辺分布は $P(+) = 3/4 = 0.75$ で、§1.5 で導いた値に一致する。値 $1/2$ は二つの順序の間に干渉が
ない場合の基準値であり、制御がデコヒーレンスを起こした場合や、§1.5 の誤った環境の扱いをした場合に
得られる値である。標的 `ret.0` は最大混合状態であり、$\rho_{\rm out}$ に残るコヒーレンスは
$|00\rangle$ と $|01\rangle$ の間の $1/4$、すなわち標的が $|0\rangle$ のときの二つの制御の値の間の
コヒーレンスだけである。

#### ゲートのコヒーレントな選択

`examples/choose_gate.qif` に同じ入力を与えると、制御で $P(+) = \tfrac12 + \tfrac{\sqrt2}{4} \approx 0.854$
になる。ここでは環境はなく、入力と出力の量子ビットは一致する。

```text
Exact simulation of the synthesized channel on a concrete input (arithmetic in ℚ(ζ₈) = ℚ(√2, i)).
program inputs  : c (q[0]), x (q[1])
input state     : |+⟩ ⊗ |0⟩  (c = |+⟩, x = |0⟩)
environment     : 0 α input(s) prepared in |1⟩; 0 ζ sink(s) traced out (never measured)
work register   : dimension 1 → 1, starts in |0⟩; returned to |0⟩ on every input basis state: true
program outputs : ret.0 (q[1], the same physical qubit as input x), ret.1 (q[0], the same physical qubit as input c)

Output state ρ_out of the program wires (4 × 4, basis |ret.0 ret.1⟩; exact entries r + p√2 + i·(c + s√2) with r, p, c, s ∈ ℚ):
        |00⟩  |01⟩  |10⟩  |11⟩
  |00⟩  1/4   0     1/4   √2/4
  |01⟩  0     0     0     0
  |10⟩  1/4   0     1/4   √2/4
  |11⟩  √2/4  0     √2/4  1/2
trace ρ_out = 1 ≈ 1.000000    Hermitian: true

Computational-basis outcome probabilities P(z), z = |ret.0 ret.1⟩:
  P(|00⟩) = 1/4 ≈ 0.250000
  P(|01⟩) = 0 ≈ 0.000000
  P(|10⟩) = 1/4 ≈ 0.250000
  P(|11⟩) = 1/2 ≈ 0.500000
  sum of P(z) = 1 ≈ 1.000000

Marginals of each output qubit (Z basis: P(0), P(1); X basis: P(+), P(−)):
  ret.0 (q[1], the same physical qubit as input x):
    Z basis: P(0) = 1/4 ≈ 0.250000    P(1) = 3/4 ≈ 0.750000
    X basis: P(+) = 3/4 ≈ 0.750000    P(−) = 1/4 ≈ 0.250000
  ret.1 (q[0], the same physical qubit as input c):
    Z basis: P(0) = 1/2 ≈ 0.500000    P(1) = 1/2 ≈ 0.500000
    X basis: P(+) = 1/2 + √2/4 ≈ 0.853553    P(−) = 1/2 - √2/4 ≈ 0.146447

Cross-checks:
  ρ_out through the Choi matrix, Tr_in[(ρ_inᵀ ⊗ I) J]: identical (exact)
  Examples.plusProb (P(+) of the second output qubit on input |+⟩|0⟩; for the SWITCH this is the control) = 1/2 + √2/4: agrees with P(+) of ret.1 (q[0])
```

出力は純粋状態 $\tfrac1{\sqrt2}(|{+}\rangle_t|0\rangle_c + |1\rangle_t|1\rangle_c)$ を基底 $|t\,c\rangle$ で
書いたものであり、成分 $\sqrt2/4$ はそのコヒーレンスである。

#### $|+\rangle$ 上の脱位相チャネル

測定を行うチャネルは $|+\rangle$ のコヒーレンスを壊し、最大混合状態を残す。

```sh
lake exe qifc examples/dephase.qif --emit sim --input "+"
```

```text
Exact simulation of the synthesized channel on a concrete input (arithmetic in ℚ(ζ₈) = ℚ(√2, i)).
program inputs  : u (q[3])
input state     : |+⟩  (u = |+⟩)
environment     : 3 α input(s) prepared in |1⟩; 3 ζ sink(s) traced out (never measured)
work register   : dimension 1 → 1, starts in |0⟩; returned to |0⟩ on every input basis state: true
program outputs : ret (q[2])

Output state ρ_out of the program wires (2 × 2, basis |ret⟩; exact entries r + p√2 + i·(c + s√2) with r, p, c, s ∈ ℚ):
       |0⟩  |1⟩
  |0⟩  1/2  0
  |1⟩  0    1/2
trace ρ_out = 1 ≈ 1.000000    Hermitian: true

Computational-basis outcome probabilities P(z), z = |ret⟩:
  P(|0⟩) = 1/2 ≈ 0.500000
  P(|1⟩) = 1/2 ≈ 0.500000
  sum of P(z) = 1 ≈ 1.000000

Marginals of each output qubit (Z basis: P(0), P(1); X basis: P(+), P(−)):
  ret (q[2]):
    Z basis: P(0) = 1/2 ≈ 0.500000    P(1) = 1/2 ≈ 0.500000
    X basis: P(+) = 1/2 ≈ 0.500000    P(−) = 1/2 ≈ 0.500000

Cross-checks:
  ρ_out through the Choi matrix, Tr_in[(ρ_inᵀ ⊗ I) J]: identical (exact)
```

#### 入力を持たないプログラム

`examples/bell.qif` はプログラム入力を持たないので、SPEC は空にする:
`lake exe qifc examples/bell.qif --emit sim --input ""`。ヘッダは `program inputs  : (none)` と
`work register   : dimension 4 → 1, …` を示し（二つの ket はワークレジスタから来る。§5.3 を参照）、
$\rho_{\rm out}$ は Bell 状態で $P(|00\rangle) = P(|11\rangle) = 1/2$ となる。

```text
Output state ρ_out of the program wires (4 × 4, basis |ret.0 ret.1⟩; exact entries r + p√2 + i·(c + s√2) with r, p, c, s ∈ ℚ):
        |00⟩  |01⟩  |10⟩  |11⟩
  |00⟩  1/2   0     0     1/2
  |01⟩  0     0     0     0
  |10⟩  0     0     0     0
  |11⟩  1/2   0     0     1/2
```

### 5.11 使い方の例

| したいこと | コマンド |
|---|---|
| OpenQASM 3 にコンパイルする | `lake exe qifc prog.qif > prog.qasm` |
| OpenQASM 2 のツールチェーン向けに出力する | `lake exe qifc prog.qif --emit qasm2 > prog.qasm` |
| プログラムがどう elaboration されたかを見る | `lake exe qifc prog.qif --emit ir` |
| 高階の cut のコストを測る | `--no-simplify` の有無で `--emit stats` を比べる |
| プログラムが期待どおりのチャネルか確かめる | `--emit sim` で Choi 行列を比べる |
| ある入力に対する確率を求める | `--emit sim --input "+0"` |
| 回路を描く | `--emit viz`（狭い端末では `--width 60`）、または `--emit svg --out c.svg` としてブラウザで開く |
| 任意の出力をファイルに保存する | `--out FILE` |
| LICS 論文のプログラムを移植する | `#dialect lics` を加える（または `--dialect lics` を渡す） |
| 一階の QC-QC プログラムを書く | `#dialect qcqc`。このとき `qif` は `Q ⊗ P` を返す |

---

## 6 形式検証と証明ガイド

### 6.1 `QifProof/` の構成

| ディレクトリ / ファイル | 役割 |
|---|---|
| `QifProof/Algebra/Sum.lean` | リスト上の有限和 `lsum` と、その交換則とデルタ則 |
| `QifProof/Linear/` | ポート列で添字付けた行列（`Mat`、`Basis`、`Perm`、`Block`、`DSum`）。積、Kronecker 積、随伴、ブロック分解、部分トレース、ユニタリと等長写像 |
| `QifProof/Circuit/` | 回路の意味論。ユニタリ性（`Gate.lean`、`Semantics.lean`）、マルチプレクサ（`Mux.lean`）、補題 1（`Close.lean`）、フラットな低水準化（`Lower.lean`） |
| `QifProof/Sim.lean` | 疎なシミュレータが行列意味論を計算すること |
| `QifProof/Machine.lean` | 抽象機械の決定性、進行、停止性と `compile` との一致 |
| `QifProof/Dilate.lean` | dilation とパイプラインの型付け |
| `QifProof/Semantics/` | 割り当て（`Asn.lean`）、純粋な意味論 `sem`/`denoteQ`（`Pure.lean`）、単純化の正しさ（`Simplify.lean`）、CPM 意味論（`CPM.lean`）、dilation の正しさ（`Adequacy.lean`） |
| `QifProof/Compile/` | コンパイルの仕様（`Spec.lean`）と規則ごとの証明（`Route`、`Apply`、`Leaf`、`Mux`、`Cut`）、リンクの合法性を仮定した健全性と一階 cut での健全性（`Sound.lean`）、adequacy（`Adequacy.lean`） |
| `QifProof/Causal/` | 因果的論理関係と基本補題。無条件の主定理（`Headline.lean`） |
| `QifProof/Test/` | カーネルで検査されるテスト |
| `QifProof/Audit.lean` | 公理監査 |

依存の順序は、スカラー → 線形代数 → 回路の意味論 → 項の意味論 → コンパイルの仕様 → 因果的関係 →
主定理 → テストと監査、である。

### 6.2 スカラー `Scalar` と `CliffordT` と ℚ(ζ₈)

証明は、二つの型クラスを持つスカラー型 `K` について一般的である（`Qif/Algebra/Scalar.lean`）。

- `Scalar K` は `Lean.Grind.CommRing K` を拡張し、スター（共役）演算とその法則、有理数の定数 `ofRat`
  を加える。
- `CliffordT K` は `ω_pow4 : ω^4 = -1` と `star_ω : star ω = -ω³` を満たす元 `ω` を加え、そこから
  `iu = ω²`、`sqrt2 = ω - ω³`、`invSqrt2` が導かれる。

具体的なインスタンスは `QOmega`（`Qif/Algebra/QOmega.lean`）である。四つの有理数 `a b c d` からなる構造体
で、`instCommRing`、`instScalar`、`instCliffordT`、共役 `⟨a, b, c, d⟩ ↦ ⟨a, -d, -c, -b⟩`、ノルムの補題
`normSq_nonneg` と `normSq_eq_zero_iff` を持つ。`K` が `Lean.Grind.CommRing` なので、環の恒等式は `grind`
で示される。具体的な小さい行列やコンパイルされた例の等式は、カーネルでの評価（`decide +kernel`）で決定
され、`native_decide` は決して使わない。

### 6.3 線形代数の層

`Mat K xs ys := Basis ys → Basis xs → K` はポート列 `xs` からポート列 `ys` への行列である（行は `ys` で
添字付けられる）。`Basis xs` は線 `xs` の基底状態の集合で、`split`、`append`、ビッグエンディアンの
`flat` を持つ。積 `⬝`、Kronecker 積 `⊗ₖ`、随伴 `†`、ブロック `blk`、最初の線についての部分トレース
`ptrace1`、述語 `Unitary` と `Isometry` がここで定義され、`Mat.Unitary.mul`、`Mat.Unitary.kron`、
`Mat.Unitary.mux`、`Mat.Unitary.adj`、`Mat.Unitary.dsum` などの閉包の補題がある。

### 6.4 回路の意味論と補題 1

- `Qif.Gate.unitary`、`Qif.Gate.mat_adj`: すべてのゲートはユニタリで、随伴ゲートは共役転置を表す。
- `Qif.Circuit.denote_unitary`（T1）: すべての回路はユニタリを表す。
- `Qif.Circuit.denote_adjoint`、`Qif.Circuit.denote_ctrl`。
- `Qif.Circuit.muxGate_apply`、`muxGate_ket`、`muxGate_plus`、`muxGate_denote_qubit`: マルチプレクサは
  位相も含めて正しい。
- `Mat.NonSignal V`: 閉じる線上の任意の $e$ に対し、$V^\dagger (e \otimes I) V = I \otimes b$ となる $b$ が
  存在する（tex の式 (3)）。
- `Qif.Circuit.closeFirst_denote`（**補題 1**）: `NonSignal` のもとで `closeFirst U` は
  `ptrace1 U ⊗ₖ id [w, w]` を表す。証明は `docs/qif-machine.tex` §5 の可換子による特徴付け
  $h(E_{ij})\,U_{kl} = \delta_{jl}\,U_{ki}$ を使う。
- `Qif.Circuit.closeFirst_ptrace1_unitary`、`closeFirst_swapThen`。

### 6.5 項の意味論

- **割り当て**。`Asn a = Basis (a.ports true) × Basis (a.ports false)`: 型の正のポートと負のポートの
  基底状態。`CAsn Γ` は変数ごとに一つずつ。
- **純粋な意味論**。`sem t : CAsn Γ → Asn a → K` は Q モードの導出の理想テンソル
  （`docs/qif-machine.tex` p. 6）であり、`denoteQ t : Mat K (inputs Γ a) (outputs Γ a)` はそれを行列
  $\Gamma^+ a^- \to \Gamma^- a^+$ として読んだものである。
- **CPM 意味論**。`cpm t ρ ρ' β β'` は C モードの導出の二重化された（ケット、ブラ）テンソルである。
  測定、古典 `if`、大域定義は密度行列としての意味を持つ。
- **単純化**。`Qif.Term.sem_substAt`、`sem_beta`、`sem_pairBeta`、`sem_pushMux`（規則ごとに一つの
  補題）、そしてパス全体について `Qif.sem_simplify` と `Qif.denoteQ_simplify`。
- **dilation**。帰納法による `Qif.cpm_dilateM` と `Qif.cpm_eq_dilate`（T13）:
  `cpm t ρ ρ' β β' = (dilate t).tensor ρ ρ' β β'`。環境入力を $|1\rangle$ に準備し（重み `cwt`）、シンクを
  トレースした dilation 後の純粋なテンソルである。

### 6.6 コンパイルの健全性

コンパイルされた値の仕様は、成分ごとに書いた式 (1) である（`QifProof/Compile/Spec.lean`）。

```lean
def Compiled.Spec (v : Compiled Γ a) (T : CAsn Γ → Asn a → K) : Prop :=
  0 < v.r ∧ ∀ (ρ : CAsn Γ) (β : Asn a) (w : Fin v.s) (z : Fin v.r), z.val = 0 →
    (v.circ.denote : Mat K (inputs Γ a ++ [v.r]) (outputs Γ a ++ [v.s]))
      (append (outState Γ a ρ β) (w, ())) (append (inState Γ a ρ β) (z, ())) =
      if w.val = 0 then T ρ β else 0
```

各組み合わせ子には仕様の補題があり（`gateV_spec`、`injV_spec`、`castV_spec`、`muxV_spec`、`appV_spec`、
`letPairV_spec`、`letSeqV_spec`、`closeAll_apply`、`cutOpen_apply`、`ofCut_spec` など）、`compileM_spec`
がそれらを組み立てる。cut には閉鎖の各段が合法であることが必要である。

```lean
-- simplified from QifProof/Compile/Cut.lean and QifProof/Compile/Sound.lean
def ClosesLegal (K) : (ws : Ports) → Circuit (ws ++ xs) (ws ++ ys) → Prop
  | [], _ => True
  | w :: ws, U => Mat.NonSignal U.denote ∧ ClosesLegal K ws (closeFirst U)  -- up to reassociation

def linksLegal (K) : Term m Γ a → m = .q → Prop   -- every closure of every cut is legal
```

これにより `QifProof/Compile/Sound.lean` の**条件付き**の定理が得られる。`compile_spec_of_legal`（T6）、
`compile_denote_of_legal`、`compile_apply_ket0`、`compile_simplify_denote_of_legal` である。また、cut が
すべて一階の導出（`firstOrderCuts`、保留ポートがまったくない）では仮定は自明に成り立つ。
`linksLegal_of_firstOrder`、`compile_spec_firstOrder`（T7）、`compile_apply_ket0_firstOrder` である。
次の節で仮定そのものを取り除く。

### 6.7 因果的論理関係

閉じた線の非信号性は一つの規則の性質ではなく、cut 全体に依存する。Qif はこれをすべての導出について、
**アフィンな因果（Caus）モデル**上の論理関係で証明する。このモデルは厳密なスカラーと有限の添字集合の
上で一から形式化されている。

#### 一般的な代数（`QifProof/Causal/Algebra.lean`）

- `FT`: 有限の添字型（Kronecker のデルタ則を満たす列挙）。
- `DT K A`: 二重化テンソル $A \times A \to K$（ケットの添字、ブラの添字）と対称な対 `pr`。
- `Obj K A`: 状態の集合 `st` とテストの集合 `te` の**タイトな**組。互いに相手の極である（$X$ が状態で
  あることと、すべてのテスト $E$ について $\langle X, E\rangle = 1$ であることが同値で、逆も同様）。標準的な
  元を持つ。`Obj.dual` は状態とテストを入れ替える。
- 結合子:
  - `atomObj`: トレース 1 の状態。テストは $\delta$ だけ。
  - `tensorObj O₁ O₂`: 状態は状態の積の双極。
  - `arrObj O₁ O₂ = (tensorObj O₁ O₂.dual).dual`: $\mathrm{St}(A \multimap B) = (\mathrm{St}\,A \boxtimes \mathrm{Te}\,B)^\circ$。
  - `SeqSet` による `seqObj O₁ O₂`: 二重化テンソル $h$ が $S \triangleleft T$ に属するのは、その第二因子を
    $T$ の任意の元で縮約すると $S$ の同じ一つの元になるときである。タイトさは自己双対性の定理
    `seq_te_iff`: $(\mathrm{St}\,A \triangleleft \mathrm{Te}\,B)^\circ = \mathrm{Te}\,A \triangleleft \mathrm{St}\,B$ であり、
    アフィンモデルで初等的に証明されている。
- `Obj.affine`（状態上で一定の汎関数は、重み付き状態上で重み付きの値をとる）と `Obj.gen`（生成元補題:
  生成集合を状態に写す線形写像は、その双極も状態に写す）。

#### 対象としての型（`Types.lean`）

`TObj a : Obj K (AF a)` は各型をそのポート割り当ての上で解釈する。原子は一階（トレース 1 の状態、
唯一のテスト $\delta$）であり、$\otimes$、$\triangleleft$、$\multimap$ は割り当ての全単射に沿って運んだ
`tensorObj`、`seqObj`、`arrObj` である。`St a` と `Te a` はその状態とテストである。`TObj_isFO`: 一階の
型は一階の対象である。

#### 因果的な回路（`Process.lean`）

形が $\Gamma \vdash a$ のコンパイルされた回路 `c` が**因果的**（`CausC K c`）であるとは、各文脈変数の
状態（`CStates`）と任意のトレース 1 のワーク状態を与え、ワーク出力を破棄すると $a$ の状態が得られる
ことである。

```lean
def CausC (K) (c : Circuit (inputs Γ a ++ [r]) (outputs Γ a ++ [s])) : Prop :=
  ∀ (σ : CStates K Γ) (σR : DT K (FT.fin r)), pr σR dlt = 1 → St a (outC c σ σR)
```

`causC_of_pack`: 二つのレジスタをまとめたワークレジスタでは、積のワーク状態だけを調べれば十分である。

#### 補題 2（`Leaf.lean`）

`leafSt_st`: 正の葉ごとのトレース 1 の状態に、負の葉の $\delta$ をテンソルしたものは型の状態である。
`leafTe_te`: 逆向きのテンソルはテストである。`chanSt_st` と `chanTe_te`: 葉ごとのトレース保存核は状態と
テストを保つ。

#### トレース保存核を通るループ（`Loop.lean`）

- `TPK K d`: 一本の線上のアフィンなトレース保存核（$\sum_o k(o,o,i,i') = \delta_{ii'}$）。`Chans K ws` は
  葉ごとに一つずつ、`PState K xs` は葉ごとのトレース 1 の状態である。
- `LoopTP ws M`: 開いた入力に葉ごとのトレース 1 の状態を与え、開いた出力を破棄し、保留ブロック `ws` を
  任意の葉ごとのトレース保存核で閉じると、全体の重みが 1 になる。
- **補題 A** `loop_nonSignal`: `LoopTP (w :: ws) M` ならば最初の保留線は非信号である。
- **補題 B** `loop_close_loopTP`: その線を `closeFirst` で閉じても、残りのブロックについて `LoopTP` が
  保たれる。
- `closesLegal_of_loopTP`: したがって閉鎖の各段は合法である。

#### 規則の補題と cut

`LeafRules.lean`、`Cast.lean`、`Iso.lean`、`Rules.lean`、`Par.lean` は、各規則が因果的な前提から因果的な
回路を作ることを示す。葉（`causC_varV`、`causC_unitV`、`causC_gateV`、`causC_injV`、`causC_castV`）、
配線の規則（`causC_exchV`、`causC_lamV`、`causC_awaitV`、`causC_exposeV`、`causC_assocLV`、
`causC_assocRV`、`causC_interchV`。同型の補題 `St_await`、`St_expose`、`St_assocL`、`St_assocR`、
`St_interch`、`St_cast` を使う）、並列の規則とマルチプレクサ（`causC_pairV`、`causC_seqV`、
`causC_letUnitV`、`causC_muxV`、`causC_letPairQ`、`causC_letSeqQ`）である。`Cut.lean` は cut を扱う。
因果的な生産者 $P : \Gamma_p \vdash A$ と因果的な消費者 $Q : \Gamma_q \vdash A \multimap Z$ について、

- `loopTP_cut`: 開いた cut を任意の葉ごとの核で閉じたものはトレースを保存する。ループは
  $\langle P' \otimes E, Q\rangle$ であり、$P'$ は核を前合成した生産者（`chanSt_st`）、$E$ は $Z$ の補題 2 の
  テスト、$Q \in \mathrm{St}(A \multimap Z)$ である。
- `causC_ofCut`: 閉鎖が合法ならば、閉じた cut は再び因果的である。

#### 基本補題（`Fundamental.lean`）

```lean
-- signatures abbreviated (implicit arguments omitted)
theorem Qif.Caus.fundamental : (t : Term m Γ a) → (h : m = .q) →
    linksLegal K t h ∧ CausC K (compileM t h).circ

theorem Qif.linksLegal_all (t : Term .q Γ a) : linksLegal K t rfl
```

導出についての同時帰納法による。cut では二つの前提が因果的（帰納法の仮定）なので、ループはトレースを
保存し（`loopTP_cut`）、閉鎖の各段は合法であり（`closesLegal_of_loopTP`）、閉じた cut は再び因果的である
（`causC_ofCut`）。

#### 主定理（`Headline.lean`）

`linksLegal_all` により、すべての仮定が消える。

| 定理 | 主張 |
|---|---|
| `Qif.compile_spec t` | すべての純粋な導出について `(compile t).Spec (sem t)`（T6） |
| `Qif.compile_denote` | 成分ごと: ゼロのワーク入力でワーク出力はゼロ、振幅は `denoteQ t y x` |
| `Qif.compile_apply_ket0'` | ベクトルで: `C (ψ ⊗ |0⟩) = (⟦t⟧ ψ) ⊗ |0⟩` |
| `Qif.compile_simplify_denote` | `compile (simplify budget t)` は `denoteQ t` を実現する |
| `Qif.adequacy M` | `cpm M ρ ρ' β β' = tracedCircuit (compile (dilate M).body) w z ρ ρ' β β'`（T14） |
| `Qif.adequacy_simplify` | 単純化したパイプラインについて同じ主張 |

### 6.8 抽象機械

`QifProof/Machine.lean`:

- `Machine.step_deterministic`: `step` は関数なので、機械は決定的である。
- `Machine.progress`: `step c = none ↔ c.IsFinal`（構成が行き詰まるのは `⟨ret v, []⟩` のときだけ）。
  `progress'` は次の構成を与える。
- `Machine.steps_eval`、`Machine.steps_link`: 導出の評価とリンクはちょうどそのコストだけの歩数を要する。
- `Machine.run_eq_compile`:
  `steps (cost t) (init t) = some (.ret (compile t) .top) ∧ step (.ret (compile t) .top) = none`。
- `Machine.run_init`: 燃料が `cost t` 以上なら、燃料付きの実行器は `compile t` を返す。
- `Machine.terminates`: `⟨eval D, []⟩` から到達可能なすべての構成は `⟨ret (compile D), []⟩` に到達する。

### 6.9 adequacy

`tracedCircuit v w z ρ ρ' β β'`（`QifProof/Compile/Adequacy.lean`）は、コンパイルされた dilation 後の
回路を、トレースし、$|1\rangle$ を準備し、ワークを清浄として読んだものである。環境の割り当て $\sigma$ に
ついて重み `cwt`（α は $|1\rangle$、シンクはトレース）で、回路の振幅と別の振幅の共役との積を足し上げる。
adequacy の定理は

$$
\llbracket M \rrbracket_{\rm CPM}(\rho, \rho', \beta, \beta')
= \mathtt{tracedCircuit}\big(\mathtt{compile}\,(\mathtt{dilate}\,M)\big)(w{=}0, z{=}0, \rho, \rho', \beta, \beta')
$$

をすべての C モードプログラム `M` について主張し（`Qif.adequacy`）、`simplify` を挟んだ形も主張する
（`Qif.adequacy_simplify`）。以前の条件付きの形や一階の形も使える。`adequacy_of_legal`、
`adequacy_simplify_of_legal`、`adequacy_firstOrder`、`adequacy_simplify_firstOrder`、そして
`firstOrderCuts_of_B`（カーネルで実行できる一階 cut の真偽判定器）である。
`Qif.Examples.SwitchAdequacy.switch_adequacy` は、`switchSimp_firstOrder` をカーネルで検査した後、
SWITCH について一階の形を具体化したものである。

### 6.10 低水準化の正しさ

`QifProof/Circuit/Lower.lean`: `lower_run` と `lower_layout` が低水準化を記述し、`lower_denote` が成分ごと
の形を与え、`Qif.lower_denote_eq` が行列の形を与える。

```lean
theorem lower_denote_eq {c : Circuit xs ys} {f : FlatCircuit} (h : lower c = .ok f) :
    (f.denote : Mat K _ _) = Mat.ofFun (FlatCircuit.place f.nQubits f.outputs) ⬝
      ((c.denote : Mat K xs ys) ⬝ (Mat.ofFun (FlatCircuit.place f.nQubits f.inputs))†)
```

`denote_eq_of_sameLowering` を使うと、二つの構造化回路を低水準化の結果で比較できる。
`QifProof/Test/Lower.lean` は SWITCH のフラットな規模を検査する（`switchSimp_lower`: 8 量子ビット、
18 ゲート、SWAP 6、制御 2 以下。`switchRaw_lower`: 14 量子ビット、108 ゲート、SWAP 66、制御 1 以下）。

### 6.11 カーネルで検査されるテスト

テストはすべて `decide +kernel` で証明された定理なので、コンパイルされたコードではなく Lean のカーネル
が検査する。

| ファイル | 検査内容 |
|---|---|
| `QifProof/Test/Switch.lean` | 手書きの SWITCH: `globals_Dx`、`raw_closures`（3）、`simp_closures`（0）、`env_shape`（α 6、ζ 6）、`simp_work`、`simp_clean`、`simp_choi`（Choi = Kraus による参照値）、`simp_traceSum`（= 4）、`simp_plus`（3/4）、`simp_swapped`（1/2）、`raw_eq_simp`、`raw_clean`、`raw_choi`、`raw_traceSum`、`raw_plus`、`raw_swapped` |
| `QifProof/Test/SwitchAdequacy.lean` | `switchSimp_firstOrder`、`switch_adequacy`、`switchSimp_compiled` |
| `QifProof/Test/Regression.lean` | 16 件の回帰テストを両方のパイプラインで、および二つの拒否 |
| `QifProof/Test/Frontend.lean` | 表層の SWITCH（`switch_type`、`switch_closures`、`switch_simp_choi`、`switch_simp_plus`、単純化なしの版）、方言（`dialect_new_arms`、`dialect_lics_arms`、`dialect_lics_new_mirror`、`dialect_lics_new_differ`、`dialect_default_new`、`dialect_directive_lics`、`dialect_override`）、その他の例（`choose_gate_choi`、`qcqc_choose_choi`、`dephase_type`、`bell_type`）、`branch_order_irrelevant`、すべての拒否（`reject_*`）。`examples/` のファイルがテストされる文字列と一致することも検査する |
| `QifProof/Test/Lower.lean` | SWITCH のフラットな規模 |
| `QifProof/Test/MachineExample.lean` | `(λf. f x) G` の機械の動き: `betaT_closures`、`betaT_work`、`betaT_full`、`closeFirst_stages`、`stages_total` |

### 6.12 公理監査

`QifProof/Audit.lean` は証明を読み込み、すべての主定理とテストについて `#guard_msgs` のもとで
`#print axioms` を実行する。

```lean
/-- info: 'Qif.QOmega.instCommRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.QOmega.instCommRing
```

`#guard_msgs` はメッセージを文書コメントと比較するので、監査対象の宣言が `sorryAx`（`sorry`）、独自の
`axiom`、`Lean.ofReduceBool`（`native_decide` が持ち込むもの）のいずれかに依存し始めると、`lake build` は
**失敗する**。許される公理は Lean の標準の三つ、`propext`、`Classical.choice`、`Quot.sound` だけである。

### 6.13 再現のためのチェックリスト

1. elan を導入する。`lean-toolchain` ファイルが Lean 4.36.0 を選ぶ。
2. すべてを最初からビルドし直す。

   ```sh
   lake clean && lake build
   ```

   これですべての証明、すべての `decide +kernel` テスト、監査のすべての `#guard_msgs` が検査し直される。
3. スモークテストを実行し、§2.3 と比べる。

   ```sh
   lake exe smoke
   ```

4. 証明の抜け道がないことを確かめる。

   ```sh
   grep -rn "sorry" Qif QifProof
   grep -rn "native_decide" Qif QifProof
   grep -rn "^axiom" Qif QifProof
   ```

   該当するのはコメントと文書（監査自身の説明）だけのはずである。
5. 任意で、NumPy による独立な検査 `python3 python/qcqc_bridge.py` を実行する（§2.5）。
6. 例をコンパイルして本マニュアルと比べる。`lake exe qifc examples/switch.qif --emit stats`、
   `--emit sim`、`examples/bad/` の拒否。

### 6.14 定理索引

| 定理 | ファイル | 節 |
|---|---|---|
| `Qif.QOmega.instCommRing`、`normSq_nonneg`、`normSq_eq_zero_iff` | `Qif/Algebra/QOmega.lean` | 6.2 |
| `Qif.Circuit.denote_unitary` | `QifProof/Circuit/Semantics.lean` | 6.4 |
| `Qif.Circuit.closeFirst_denote` | `QifProof/Circuit/Close.lean` | 6.4 |
| `Qif.Sim.run_spec`、`Qif.Sim.apply_eq_denote` | `QifProof/Sim.lean` | 5.9 |
| `Qif.dilate_typed`、`Qif.dilate_quantum` | `QifProof/Dilate.lean` | 4.3 |
| `Qif.denoteQ_simplify`、`Qif.sem_simplify` | `QifProof/Semantics/Simplify.lean` | 6.5 |
| `Qif.cpm_eq_dilate` | `QifProof/Semantics/Adequacy.lean` | 6.5 |
| `Qif.compile_spec_of_legal`、`Qif.compile_spec_firstOrder` | `QifProof/Compile/Sound.lean` | 6.6 |
| `Qif.loop_nonSignal`、`Qif.loop_close_loopTP`、`Qif.closesLegal_of_loopTP` | `QifProof/Causal/Loop.lean` | 6.7 |
| `Qif.Caus.leafSt_st`、`Qif.Caus.leafTe_te` | `QifProof/Causal/Leaf.lean` | 6.7 |
| `Qif.Caus.loopTP_cut`、`Qif.Caus.causC_ofCut` | `QifProof/Causal/Cut.lean` | 6.7 |
| `Qif.Caus.fundamental`、`Qif.linksLegal_all` | `QifProof/Causal/Fundamental.lean` | 6.7 |
| `Qif.compile_spec`、`Qif.compile_denote`、`Qif.compile_apply_ket0'`、`Qif.compile_simplify_denote`、`Qif.adequacy`、`Qif.adequacy_simplify` | `QifProof/Causal/Headline.lean` | 6.7、6.9 |
| `Qif.Machine.step_deterministic`、`progress`、`run_eq_compile`、`run_init`、`terminates` | `QifProof/Machine.lean` | 6.8 |
| `Qif.lower_denote_eq` | `QifProof/Circuit/Lower.lean` | 6.10 |
| `Qif.Examples.SwitchTest.simp_plus`、`simp_swapped`、`raw_plus`、`raw_swapped` | `QifProof/Test/Switch.lean` | 1.5、6.11 |
| `Qif.Examples.SwitchAdequacy.switch_adequacy` | `QifProof/Test/SwitchAdequacy.lean` | 6.9 |

---

## 7 付録 用語集とファイル索引

### 7.1 用語集

| 用語 | 意味 |
|---|---|
| **α（環境入力）** | dilation が加える量子ビットの線。$\|1\rangle$ に準備される |
| **ζ（環境シンク）** | dilation が加える型 `Q ⊸ I` の自由変数。物理的にはトレースアウトされる出力線 |
| **Bool を含まない** | `Bool` を含まない型。そのような C モードの値だけが `embed` に入れる |
| **C モード / Q モード** | 古典制御の検査モードと純粋な検査モード |
| **閉鎖** | cut の保留された負の線一本に対するマクロ `closeFirst` の一回の適用 |
| **cut** | 適用、`let (a ⊗ b)`、`let h ◁ q`。生産者と消費者をつなぐ規則 |
| **方言** | `qif` のどちらの枝が `then` かを決める規約（`new`、`lics`、`qcqc`） |
| **dilation** | 測定、Bool、古典 `if`、大域定義を、環境線を持つ純粋な λ_qif に翻訳すること |
| **一階（FO）** | `⊸` を含まない型 |
| **フラット回路** | 番号付きの量子ビット上の多重制御量子ビットゲートの列 |
| **補題 1** | 非信号なユニタリに対する閉鎖マクロの正しさ |
| **補題 2** | 葉ごとの状態とテストが型の状態とテストであること |
| **リンクの合法性** | すべての cut の閉鎖の各段が非信号であること（`linksLegal`） |
| **mux** | 内部の量子条件分岐 `mux(c, arm₀, arm₁)`。回路では制御が最後 |
| **非信号** | 閉じる線について $U^\dagger(a \otimes I)U = I \otimes b_a$ |
| **保留線** | 戻してやる必要のある cut 式の負のポート |
| **ポート** | 型の線。正（値から出る）または負（値に入る） |
| **レコード** | 構造化 IR の `gate` または `bswap` 一つ |
| **ワークレジスタ** | まとめられた補助線。$\|0\rangle$ で入り $\|0\rangle$ で出る |

### 7.2 コンパイラのファイル索引

| ファイル | 内容 |
|---|---|
| `Qif/Frontend/AST.lean` | 表層の AST、方言、エラーの種類と表示 |
| `Qif/Frontend/Lexer.lean` | UTF-8 の復号とトークン |
| `Qif/Frontend/Parser.lean` | §3.3 の文法 |
| `Qif/Frontend/Elab.lean` | 推論と内在的な導出の構成 |
| `Qif/Frontend/Print.lean` | 型と項の整形表示（`--emit ir`） |
| `Qif/Syntax.lean` | `Ty`、`Ctx`、`Split`、`Exchange`、`Term` |
| `Qif/Circuit/Ports.lean` | `Ty.ports`、`ctxPorts`、`inputs`、`outputs` |
| `Qif/Circuit/Gate.lean`、`Basic.lean`、`Route.lean`、`Close.lean` | ゲート、回路 IR、配線、閉鎖マクロ |
| `Qif/Circuit/Lower.lean` | フラットな低水準化 |
| `Qif/Dilate.lean` | パス 2 |
| `Qif/Simplify.lean` | パス 3 |
| `Qif/Compile.lean` | パス 4 |
| `Qif/Compiler.lean` | パス、パイプライン、成果物、プログラム |
| `Qif/Machine.lean` | 抽象機械 |
| `Qif/Sim.lean`、`Qif/Channel.lean` | 厳密シミュレータ、チャネルの抽出 |
| `Qif/Qasm.lean` | OpenQASM 出力器、フラット回路一覧、線の役割 |
| `Qif/Viz.lean` | 回路図: `Viz.text`（`--emit viz`）と `Viz.svg`（`--emit svg`） |
| `Qif/Simulate.lean` | `--emit sim --input`: 入力の解析、ℚ(ζ₈) 上の厳密な $\rho_{\rm out}$、$P(z)$、周辺分布、Choi 行列による照合 |
| `Qif/ParamNames.lean` | ラベルに使う `main` の引数のソース上の名前 |
| `Qif/Examples/Switch.lean`、`Qif/Examples/Regression.lean` | Lean の項としてのテストプログラム |
| `Cli.lean` | `qifc` |
| `Main.lean` | `smoke` |
