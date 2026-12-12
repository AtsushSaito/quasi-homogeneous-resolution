> 作業メモ（2026-12-09、T011）。サブエージェント（Claude）が PDF を読んで作成。頁は PDF の頁。
> 「(a) 原典の記述」「(b) 私の推論」「(c) 未解決」を分けて書く。紙の上の議論で、人間のレビューも Lean による確認も受けていない。

# T011：命題 M′ と Włodarczyk Def 4.2.1 / Thm 4.2.2 の比較（2026-12-09）

**結論：** M′ はそのままでは Thm 4.2.2 の特別な場合ではない。M′ の前半（重み付き blow-up の上で強変換が特異点を持たないこと）は、追加の条件 4 つのもとで Thm 4.2.2 の特別な場合になる。M′ の後半（G_m で割ったスタックに Bergh を当てて、滑らかな代数空間からの固有双有理射を得ること）は Thm 4.2.2 に含まれていない。

用語：
- **M′**：f = f_d + h（f_d は重み w で次数 d の斉次式、h の各単項式の次数は d より大きい）で、V(f_d) が原点の外で k 上滑らか（(A4)）なら、原点の近傍 W ⊂ V(f) と、滑らかな代数空間からの固有双有理射 W~ → W がある、という主張（proof-gaps 5 節）。
- **cobordant blow-up B_+**：Włodarczyk の用語。拡張 Rees 代数の Spec B = Spec O_X[t⁻¹, t^{w_1}x_1, …, t^{w_k}x_k] から頂点 V(t^{w_i}x_i) を除いた、G_m 作用つきのスキーム。商 [B_+/G_m] が重み付き blow-up のスタックになる。
- **重み付き法錐 C_J(Y)**：Y ⊂ X の、中心 J に関する初項イデアル in(I_Y) が定めるスキーム。超曲面 V(f) なら V(f_d)。

具体例：f = x² + y³ + z⁷ + x y z（標数は任意）、重み (21,14,6)、d = 42。xyz の次数は 41 なのでこの f は M′ の形ではない。xyz を x y z² （次数 47）に替えると f_d = x² + y³ + z⁷ で M′ の形になり、Włodarczyk の言葉では J = (x^{1/21}, y^{1/14}, z^{1/6})、C_J(Y) = V(x² + y³ + z⁷) である。

## 1. 読んだもの

Włodarczyk, *Functorial resolution by torus actions*, arXiv:2203.03090 **v4**（50 頁。arXiv の一覧では v1–v4、v4 が最新）。読んだ頁：p.3、p.6–7、p.10、p.38–45。v1–v3 は未読（番号が違う可能性がある）。

## 2. (a) 原典に書いてあること

**Def 4.2.1（p.41）**
「Let Y ⊂ X be an integral closed subscheme defined by I_Y. A regular subscheme Z ⊂ Y is called an almost homogeneous singularity of Y if: (1) Sing(Y) = Z. (2) There exists a center J on X such that V(J) = Z and the weighted normal cone C_J(Y) ⊂ N_J(X) satisfies Sing(C_J(Y)) = V(in(J)) = Z.」
直前に「Let X be a regular scheme」。Sing は Spec の特異点集合（正則でない点の集合）。

**Thm 4.2.2（p.41）**
「Let X be a regular scheme and Y ⊂ X an integral closed subscheme with almost homogeneous singularity Z ⊂ Y for a center J. … If either: X is universally catenary, or every component of C_J(Y) ∖ Z has codimension equal to codim_X(Y), then the cobordant blow-up B_+ → X at J resolves Y: the strict transform Y′ ⊂ B_+ is regular of codimension equal to codim_X(Y).」

**証明の骨子（p.42）**：Y′ ∩ V(t⁻¹) = V(in_J(I_Y)) は頂点の外で正則。「Since t⁻¹ is a non-zero divisor on O_B/I_{Y′}, and Y′ ∩ V(t⁻¹) has codimension d + 1 in B, the regularity of Y′ at such p follows.」t⁻¹ ≠ 0 の部分は Y ∖ Z が正則であること（条件 (1)）から。

**中心の定義（p.7、2.1.10）**：「A regular weighted center on a regular scheme X is a Q-ideal locally of the form (u_1^{a_1}, …, u_k^{a_k}), where a_i ∈ Q_{>0} and u_i are part of a system of parameters.」

**商について**
- p.10（Remark 2.3.6）：「Over a field k of characteristic zero, the stack-theoretic quotient of a cobordant blow-up [B_+/G_m] → X defines a stack-theoretic weighted blow-up」。標数 0 に限って述べている。
- p.3：別論文 [Wlo23b] の出力について「a smooth scheme with a torus action whose geometric quotient has abelian quotient singularities. These can be resolved canonically by toroidal methods [Wlo20] or by the destackification algorithm of Bergh and Rydh [BR19].」
- Thm 4.2.2 自体は B_+ の上の強変換だけを述べ、商にも destackification にも触れない。

**Example 4.4.3（p.44–45）**：Brieskorn 型 Σ α_i x_i^{c_i}。「In positive characteristic, if the singular locus of V(f) is contained in V(x_1, …, x_k), then by Theorem 4.2.2 the single cobordant blow-up (after removing the vertex) suffices to resolve the singularity … However, over non-perfect fields, the general case remains a challenging and unresolved problem.」

**Example 4.2.3（p.42）**：Z 上（混標数）の例。重みと座標の選び方で条件 (2) が成り立ったり崩れたりする。

## 3. (b) M′ を Def 4.2.1 に当てはめる

X = A^n_k、Y = V(f)、Z = 原点、J = (x_1^{1/w_1}, …, x_n^{1/w_n}) と取る。N_J(X) = A^n、C_J(Y) = V(f_d)（Lemma 4.1.10。単項イデアルなので in(I_Y) = (f_d)）。A^n_k は universally catenary なので、Thm 4.2.2 の追加仮定は満たされる。

| Def 4.2.1 / Thm 4.2.2 の条件 | M′ の側 | 一致するか |
|---|---|---|
| X は正則 | X = A^n_k | する |
| Y は整（integral） | M′ は f の既約性を仮定していない | **しない。** n = 2、f = xy（重み (1,1)）は (A4) を満たすが整でない。n ≥ 3 なら gr = k[x]/(f_d) が正規整域になるので、原点の近くでは整（推論） |
| (1) Sing(Y) = Z | M′ は仮定しない。原点の近傍 W に縮めた後に、Sing ⊂ {原点} を導く | **向きが違う。** Włodarczyk は仮定、M′ は結論の一部 |
| (1)・(2) の等号（Z で実際に特異） | M′ は f や f_d が原点で正則な場合（f_d が 1 次の項を持つ場合）も含む | 自明な場合だけの差 |
| (2) Sing(C_J(Y)) = Z | (A4)：V(f_d) ∖ 原点が **k 上滑らか** | k が完全体なら同じ。非完全体では「滑らか」のほうが強い |
| 結論：Y′ ⊂ B_+ が正則 | M′ の証明の途中：V(F) ⊂ (A^n∖0) × A¹ が W の上で k 上滑らか | 完全体なら同じ内容 |

ここで V(F) は M′ の記号で、F(u,s) = s^{−d} f(s^w u)。Włodarczyk の Y′ と同じもの（t⁻¹ = s）。

**追加の条件 4 つ：** (i) k は完全体、(ii) Y は原点の近くで整、(iii) X を原点の近傍に縮めて Sing(Y) = {原点} にする、(iv) f_d は原点で特異。この 4 つのもとで、M′ の前半は Thm 4.2.2 の Z = 1 点・超曲面・X = A^n_k の場合である。

**M′ が持っていて Thm 4.2.2 にないもの**
1. 条件 (1) を仮定せずに導く部分（固有性を使って、特異点集合の像が原点を含まない閉集合であることを言う）。
2. G_m での商が、安定化群 μ_r の tame スタックで、慣性が有限であること。p が r を割る場合を含む。
3. Bergh の destackification を当てて、滑らかな代数空間 W~ と固有双有理射 W~ → W を得ること。
4. 非完全体 k で「k 上滑らか」を仮定と結論の両方に置くこと。

**Thm 4.2.2 が持っていて M′ にないもの**
1. X は任意の正則スキーム（体の上でなくてよい。Example 4.2.3 は Z 上）。
2. 中心 Z は正の次元でもよい（正則な部分スキーム）。
3. Y は超曲面でなくてよい（余次元は任意）。
4. 結論は「正則」。非完全体でも意味がある。

## 4. M″（フィルトレーション版）との関係

M″（proof-gaps 11.1 節）の設定は、F_1 = m を仮定すれば、Włodarczyk の設定に収まる（推論）。

理由：x のアフィン近傍の閉埋め込み Spec A′ ⊂ A^N（座標 z_i、x ↦ 0）を取る。Rees 代数の生成元 g_j ∈ F_{w_j} を A′ に持ち上げ、A^{N+m} に埋め込み直す（新しい座標 u_j ↦ g_j）。重みを wt z_i = 1、wt u_j = w_j とする。z_i ∈ m = F_1 なので、この重みが A に誘導するフィルトレーションは F に等しい。Def 4.1.9 により C_J(Y) = Spec gr_F A。

したがって M″ の仮定「Spec gr_F A ∖ 頂点 が滑らか」は、Def 4.2.1 の (2) の、Z = 1 点・k 上有限型・「滑らか」版に当たる。M″ の (1)–(2)（U が滑らか）は Thm 4.2.2 の結論に当たる。違いは 3 節の表と同じ（整であること、条件 (1) の向き、滑らかと正則、商と Bergh）。

なお Włodarczyk の設定では、重みが正の整数なので F_1 = m が自動的に成り立つ。M″ の文面は F_1 = m を仮定していない（m2prime-review-2026-12-09.md の指摘 1）。

## 5. 言えること・言えないこと

**言えること**
- 「重み付き法錐が頂点の外で特異点を持たなければ、重み付き blow-up 1 回で強変換の特異点が消える」という中身は、Włodarczyk Thm 4.2.2（v4、p.41）に、より一般の形で書かれている。M′・M″ のこの部分は新しくない。
- Thm 4.2.2 は商スタックにも代数空間にも触れない。Example 4.4.3 も「cobordant blow-up が解消する」と言うだけである。
- M′・M″ が付け加えるのは、商が任意標数で tame であること、Bergh を当てること、条件 (1) を導くこと、の 3 点。

**言えないこと**
- 「M′ は Thm 4.2.2 の系である」とは書けない。後半が含まれていないため。
- Włodarczyk が正標数で [B_+/G_m] を tame スタックとして扱い destackification を当てることを、この論文のどこかで述べているかどうか。p.3 と p.10 以外の箇所（§3、§4.5–4.6、p.46 以降）は通読していない。
- v1–v3 での番号と文面。REFERENCES.md は「v4 の番号」と書いており、今回もそれを確認しただけである。
- 非完全体で、Thm 4.2.2 の「正則」から Bergh の要求する「k 上滑らか」へ行けるか。一般には行けない（MATH.md 5 節の「regular 版は未解決」と同じ問題）。
- 追加条件 (ii) の「n ≥ 3 なら原点の近くで整」は私の推論で、未レビュー。
