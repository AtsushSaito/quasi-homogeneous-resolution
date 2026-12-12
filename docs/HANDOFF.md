# 引き継ぎ書（2026-12-06）

> 追記：長期の形式化の仕組み（ロードマップ、タスクキュー、エージェント、CI）を追加した。規則は `lean/CLAUDE.md` が正で、この文書と食い違う場合はそちらに従う。検証ゲートは `spec.lock`（レビュー済みファイルのハッシュ）と `targets.txt`（定理と命題の対応）を使う形に変わった。

命題M の証明の穴埋めと、Lean による検証の準備について、次に作業する人（または AI セッション）向けの現状と手順。

## 1. 現状

| 項目 | 状態 |
|---|---|
| 命題M「固有双有理」版の紙の証明 | 完成。安定化群・有限慣性・固有性（Proj による）・双有理性を一般の次数付き環で書いた。doc「命題M の証明の穴を埋める」の 1〜5.2 節 |
| 「X∖{v} 上で同型」 | 議論は完成。Bergh の Algorithm E の本文（E3・E4 の中心、不変量の集約順）の目視確認が残る |
| Lean（`lean/`） | **未コンパイル**。Spec.lean（命題 6 個）と Solution.lean（証明の下書き）を書いただけ。作業セッションでは Lean ツールチェーンのインストールが権限で止まった |
| ルート1（明示トーリック解消）の退化ケース | 証明なし。命題M には不要 |

**「Lean で検証済み」と言ってよいのは `sh lean/scripts/verify.sh` が PASS を出したときだけ。** 現時点では何も検証されていない。

## 2. 次にやること（順番どおり）

1. Lean を入れる：elan を入れ、`cd lean && lake update && lake exe cache get && lake build`。
2. Solution.lean のコンパイルエラーを直す。補題名は記憶で書いたので、`orderOf_dvd_iff_pow_eq_one`、`Finset.dvd_gcd_iff`、`mul_eq_right₀`、`inv_eq_one₀`、`ZMod.intCast_surjective` は要確認。**直してよいのは Solution.lean だけ。**
3. 人間が Spec.lean を 1 行ずつ読み、doc の補題と同じ主張かを確認する。確認後に `sha256sum QHKernels/Spec.lean` を verify.sh の `SPEC_SHA256` に書く。
4. `sh lean/scripts/verify.sh` が PASS するまで 2 を繰り返す。
5. lake-manifest.json の Mathlib コミットを lakefile.toml の `rev` に固定する。
6. lean4checker と Comparator を追加し、verify.sh の手順 6 を有効にする。
7. Bergh (arXiv:1409.5713) の Algorithm E を PDF で読み、doc 5.4 節の「未確認の1点」を閉じる。
8. docs/MATH.md の step 4 を Proj の証明に差し替え、`notes-ja/existence-audit.md` の S6「判定：確実」を訂正する。

## 3. チート防止のルール

AI に証明を書かせるときの抜け道と、その塞ぎ方。

| 抜け道 | 塞ぎ方 |
|---|---|
| `sorry`・`admit`・独自の `axiom` | 禁止語の grep、`--wfail` ビルド、`#print axioms` で標準 3 公理（propext、Classical.choice、Quot.sound）以外を拒否 |
| `native_decide` などカーネル外の評価 | 禁止語。公理監査でも `Lean.ofReduceBool` として検出される |
| 主張のすり替え（仮定を足す、結論を弱める、空虚に真にする） | 主張は Spec.lean にだけ書き、ハッシュを固定する。Solution.lean は `theorem k : Spec.K := …` の形でしか証明できない |
| 記法・インスタンス・マクロで意味を変える | Spec.lean は `def … : Prop` だけ。Solution.lean では `notation`、`macro`、`instance`、`set_option` などを禁止 |
| 検証スクリプトや Spec を AI が書き換える | AI セッションに編集させるのは Solution.lean だけ。verify.sh と Spec.lean の変更は人間がレビューする |
| Lean 本体のバグ・環境の改ざん | lean4checker で証明項をカーネルに再生させる。最終確認は Comparator（Lean FRO の公式ツール）で、クリーンな環境から行う |
| 「Lean が通った範囲」を広く言い過ぎる | 4 節の対応表を守る。Lean が保証するのは K1〜K6 だけ |

機械では塞げない点が 1 つある。**Spec.lean の命題が数学的に意図どおりかどうかは、人間が読むしかない。**

## 4. Lean が保証する範囲と、しない範囲

| doc の主張 | Lean | 理由 |
|---|---|---|
| 補題 2.1：μ_a ∩ μ_b = μ_gcd（点の関手として） | K1 | |
| 補題 2.1：安定化群は μ_r、r = gcd{d_i : f_i(u) ≠ 0} | K2、K3 | |
| 4 節：ρ の不変性 (t⁻¹s)·(t·u) = s·u | K4 | |
| 5.3 節で使う算術：−1 が Z/r を生成する | K5 | E の指標が −1 であること、divisorial 指数が 0 になることは K5 に含まれない |
| 1 節で使う次数の移項：r·s^a（deg r = d）の重みが n ⇔ a = d − n | K6 | 同型 B_n ≅ R_{≥max(n,0)} そのものは K6 に含まれない（T005） |
| 補題 2.2（有限慣性）、命題 3.1（Proj、Keel–Mori）、5 節（Bergh） | 対象外 | 代数スタック・良いモジュライ空間・destackification は Mathlib にない |

Bergh の定理を `axiom` として置いて「命題M を Lean で証明した」と言うのは、3 節のルールに反するのでやらない。やるなら「仮定つき定理」（Bergh の結論を明示的な仮定として受け取る形）にして、仮定であることを表題に書く。

## 5. AI と Lean を組み合わせる進め方

最近の形式化プロジェクトで標準になっている流れに合わせる。

1. **ブループリント**：紙の証明を補題単位に分け、依存関係を付ける（`leanblueprint`）。doc の 1〜5 節がその元になる。
2. **主張を先に固定**：Spec.lean を人間がレビューして凍結する。
3. **AI が証明を埋める**：コンパイラのエラーを読んで直すループ。編集対象は Solution.lean だけ。
4. **機械監査**：verify.sh（禁止語、`--wfail`、公理監査）。
5. **独立検証**：lean4checker と Comparator。
6. **範囲の明示**：何が Lean の外かを 4 節の表で公開する。

## 6. ファイル

```
lean/lakefile.toml            Mathlib に依存（rev 未固定）
lean/QHKernels/Spec.lean      命題 K1〜K6（未レビュー）
lean/QHKernels/Solution.lean  証明の下書き（未コンパイル）
lean/scripts/Audit.lean       #print axioms
lean/scripts/verify.sh        検証ゲート
docs/HANDOFF.md               この文書
```

これらはブランチ `lean-kernels-handoff` にある（main には未マージ）。
