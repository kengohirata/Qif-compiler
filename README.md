# Qif Lean — 設計メモ

[LICS 2026 の高階量子制御](https://arxiv.org/abs/2607.15926v1) と QC-QC の arXiv 論文 *A Physically-Realisable Quantum Programming Language with Quantum-Controlled Quantum Channels* の測定・古典制御を組み合わせる。Lean 4 で実行可能なコンパイラを書き、その同じ関数について意味保存を証明する。Python の数値実験は独立した比較用に残す。

## 現在の骨格

Lean 4.36.0、外部パッケージなし。elan と Lake が使える環境で実行する。4.19.0 では macOS 27 で `lake exe smoke` が dyld エラーで停止したため更新した。以後の実装計画は `docs/architecture-plan.md` にある。

~~~sh
lake build
lake exe smoke
~~~

- Qif/Syntax.lean はモード・文脈・結果型で添字付けした構文。変数を文脈の位置で識別し、同型の線の交換も実行時に区別できるよう Exchange を Type に置く。mux の枝は同じ文脈を共有する。awaitQ は左側、expose は末尾の一階性を要求する。
- Qif/Circuit.lean は極性ごとのポート計算と回路 IR（Qif/Circuit/{Gate,Basic,Ports,Route,Close}.lean）をまとめる。IR はゲート（x, y, z, h, s, t, qudit シフト, swap など）、ブロック置換、regroup、直列・並列合成、制御を最後に返す mux、adjoint、閉鎖マクロ closeFirst を持つ。muxGate は残してある。
- Qif/Algebra は厳密なスカラー ℚ(ζ₈)（QOmega）と、証明側で使う Scalar クラスを定義する。
- QifProof は行列意味論と証明。全回路のユニタリ性、adjoint が共役転置になること、muxGate の位相込みの正しさ、非シグナリングな U に対する閉鎖マクロの Lemma 1（F ⊗ I ⊗ I）を示す。QifProof/Audit.lean で公理が標準の三つだけであることをビルド時に検査する。
- Qif/Dilate.lean、Qif/Simplify.lean、Qif/Compile.lean が三つのパス（dilate、simplify、compile）。Qif/Compiler.lean は Passes の具体インスタンス passes と pipeline、Program をまとめる。どのパスも構造的再帰で、カーネルで評価できる。
- Qif/Sim.lean は厳密な疎シミュレータ、Qif/Channel.lean は Stinespring 等長写像、Choi 行列、出力状態を厳密に取り出す。QifProof/Sim.lean でシミュレータと行列意味論の一致（run_spec、apply_eq_denote）を証明した。
- Main.lean（`lake exe smoke`）は SWITCH を二つのパイプラインで実行し、移植した回帰テストの結果を表示する。同じ内容を QifProof/Test/{Switch,Regression}.lean で `decide +kernel` により検査する。

## コンパイルの方針

1. 表面構文を型付き導出に変換する。C で測定を含むチャネルを線形変数に束縛し、Bool を含まない型なら Q の中で使える。Q から C は embed で接続する。内部の mux は 0 枝、1 枝の順で制御を最後に返す。LICS の then は 0、arXiv 論文（QC-QC）の then は 1。QC-QC 互換では一階結果に await と交換を入れる。
2. arXiv 論文の syntactic dilation で Bool を Q に、補助入力を Q の自由変数に、環境出力を Q ⊸ I の自由変数にする。後者は文脈の負ポートなので物理的な出力線になる。global 定義の実体化ごとに環境の ID を発行し、同じ束縛に対しては枝間で共有する。呼出し順で対応させると干渉が変わる。
3. 型を保って関数適用を mux の各枝へ押し込み、β 簡約する。置換先で環境を再採番しない。この最適化を省いても実行できる構成にする。
4. 純粋な導出を左から後順で評価する。Γ ⊢ A の回路境界は Γ⁺ A⁻ → Γ⁻ A⁺。cut は正ポートを先につなぎ、負ポートを葉の順に一本ずつ消す。前回の提案では、非シグナリングなユニタリ U の一本の閉鎖に U(data,s)、U†(data,t)、SWAP(s,t)、U(data,t) を順に使う。各中間状態での合法性を別途証明する。
5. arXiv 論文の補助入力は |1⟩ に準備し、環境出力は最後に部分トレースする。inj 用のゼロ初期化線、元の状態に戻す借用線、捨てる環境を区別する。既知の回路記述が対象で、外部スロットを一回だけ使う QC-QC 実現は別課題。

## 次の小さな実装単位

ゲート列の意味論、muxGate の位相込みの正しさ、閉鎖マクロの Lemma 1 は済んだ（Batch A）。拡張構文、三つのパス、厳密シミュレータとその正しさ、チャネル抽出、SWITCH と回帰テストも済んだ（Batch B、`docs/architecture-plan.md` §15）。パスの意味保存の証明も済んだ（Batch C）。パーサと OpenQASM は後段でよい。

Batch C で証明した主な定理を挙げる。

- Dilation の型保存と全域性。
- 固定戦略の progress、決定性、停止性。
- simplify が ⟦t⟧_Q を保つこと（`denoteQ_simplify`）。
- compile の健全性（T6）。cut の合法性 `linksLegal` を仮定する。一階の cut なら仮定は不要（T7）。
- CPM 意味論と dilation の一致（T13、`cpm_eq_dilate`）。
- 一階入出力での adequacy（T14、`adequacy_*`）。
- SWITCH の無条件の adequacy（QifProof/Test/SwitchAdequacy.lean）。

高階の cut に対する `linksLegal` の除去は残る。これは Caus の基本補題（T9–T11）にあたり、研究課題である。型添字だけでは環境の対応、作業線の復元、非シグナリングは保証されない。実行コードは記号的ゲートを使い、行列と Caus の理論は証明側に分離する。

統合テストには Z 基底と X 基底の脱位相チャネルの SWITCH を使う。制御 |+⟩、標的 |0⟩ で、制御の X 基底測定が + になる確率は 3/4。片枝だけ環境を実行順に交換すると 1/2 になる。Lean 版では、簡約なし（閉包 3 個）と簡約あり（閉包 0 個）の両方で、Choi 行列が理論値に一致すること、3/4 と 1/2 を `decide +kernel` で検査する（QifProof/Test/Switch.lean）。
