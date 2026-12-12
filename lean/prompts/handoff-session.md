# 別セッションへの引き継ぎプロンプト

次のセッション（ローカルの Claude Code など）に、以下をそのまま渡す。

---

リポジトリ AtsushSaito/quasi-homogeneous-resolution の
ブランチ lean-kernels-handoff を引き継いでください。

## 背景
重み付き斉次な孤立特異点の解消（命題M、docs/MATH.md）を、最終的に
Lean 4 + Mathlib で全体まで形式化する長期プロジェクトです。
前のセッションで仕組みだけ作りました。Lean はまだ一度も通っていません。

## 最初に読むもの（この順で）
1. lean/CLAUDE.md   … 規則。他の記述と食い違ったらこれが正
2. lean/ROADMAP.md  … 命題M までの段階 P0〜P7 と、拡張・応用
3. lean/TASKS.md    … タスクキュー
4. lean/JOURNAL.md  … 作業日誌
5. docs/HANDOFF.md  … 経緯と、Lean が保証する範囲
6. docs/notes-ja/proof-gaps-2026-12-06.md … 紙の議論（未レビュー）

## 現状（正確に）
- K1〜K6（代数的な核の補題）：Spec.lean に命題、Solution.lean に証明の下書き。
  一度もコンパイルを通っていない。補題名は記憶で書かれており、誤りがある前提。
- lean/scripts/verify.sh：シェル部分をスタブで空回ししただけ。
  本物の Lean ビルドでは未実行。スクリプト自体にバグがある可能性がある。
- Spec.lean は人間のレビュー前。spec.lock は空。
- CI は未設置（lean/ci/lean.yml を人間が .github/workflows/ に置く必要がある）。
- 定期実行は未設定。
- 現時点で「検証済み」のものは何もない。

## 今回やること（この順で。各段階の終わりで止まって報告）
A. 環境：elan を確認し、cd lean && lake exe cache get && lake build。
   lake update はしない（Mathlib のコミットは固定済み）。
B. T001：Solution.lean のコンパイルエラーを直す。編集してよいのは証明ファイルだけ。
   Mathlib を grep して補題名を確かめ、推測で書かない。
C. sh lean/scripts/verify.sh（下書きモード）を実行する。
   verify.sh 自体が壊れていた場合は、自分で直さず、どこがどう壊れているかと
   修正案を私に示す（人間専用ファイルのため）。
D. T002：K1〜K6 が何を主張しているかを日本語で1つずつ説明し、
   lean-statement-auditor エージェントの判定表を添える。
   ここで止まって、私の Spec レビューを待つ。
E. 私が承認したら、spec.lock に書くべき行（ハッシュとパス）を提示する。
   書き込むのは私。
F. ここまで通ってから、定期実行の設定を提案する
   （lean/prompts/scheduled-run.md を使用。頻度と実行場所は私に確認する）。

## 守るルール（詳細は lean/CLAUDE.md）
- 「検証済み」「証明できた」と言ってよいのは、
  verify.sh --strict が main の CI で通ったときだけ。それ以外は「下書き」。
- 人間専用ファイルは編集しない：spec.lock、scripts/verify.sh、lean/CLAUDE.md、
  .claude/agents/、.github/workflows/、spec.lock に載った Spec ファイル。
- sorry、admit、axiom、native_decide、unsafe、メタプログラミングは禁止。
- 命題を弱める・仮定を足す・別名の定理で代用する、は禁止。
- Bergh や Keel–Mori を公理や隠れた仮定として置かない。
- 命題が偽または証明不能に見えたら、それは発見として報告する（反例か理由を添える）。
  勝手に Spec を直さない。
- 通らなかったものは、通らなかったと報告する。
- main には push しない。作業はブランチ＋プルリクエスト。マージは私がする。

## 報告の形
各段階の終わりに：やったこと、verify.sh の最終行（そのまま）、
通らなかったもの、私に決めてほしいこと。
