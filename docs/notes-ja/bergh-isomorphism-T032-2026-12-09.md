> 作業メモ（2026-12-09、T032 = T009 の締め）。サブエージェント（Claude）が PDF を読んで作成。頁は PDF の頁。
> 「(a) 原典の記述」「(b) 私の推論」「(c) 未解決」を分けて書く。紙の上の議論で、人間のレビューも Lean による確認も受けていない。

# T032：「X~ → X は X∖{v} の上で同型」の一歩（2026-12-09）

**結論：** この一歩は、引用と短い推論で書ける。残る穴は「人間がまだ読んでいない」ことと、下の「言えないこと」に挙げた 3 点だけである。

- Bergh の Prop 6.11 は**不変量の比べ方（順序）を決めていない**。E1 にも順序は書かれていない。ただし、順序がどうであっても結論は変わらない（下の推論 B）。
- 命題 M のスタック Y = [((X∖{v}) × A¹)/G_m] は、Abramovich–Quek–Schober（以下 AQS）Thm 5.1 の仮定を、文言ごとに満たす。「対角射が有限」は Quek–Rydh Prop 1.6.1(i) にそのまま書いてある。合わないのは「滑らかな超曲面 C_0 を 1 つ持つ」という定理の形だけで、C_0 = E（例外因子）と取れば合う。

用語：
- **中心**：blow-up や root stack（因子に沿って d 乗根を取る操作）を行う場所。
- **A(ξ)**：点 ξ の安定化群の指標群（Cartier 双対）。安定化群が自明なら A(ξ) = 0。
- **conormal 不変量**：Bergh Def 6.5 の、各点に値を与える関数。Algorithm C・D・E は「不変量が最大になる場所」を中心にする。
- **distinguished 因子**：Bergh Def 2.6 の印つき因子。root を取ってよい因子。

具体例：R = k[x,y,z]/(x² + y³ + z⁷)、重み (21,14,6)、標数 7。Y の点 (u, s) は s ≠ 0 なら安定化群が自明、s = 0 かつ x = y = 0 なら μ_6、s = 0 かつ x = z = 0 なら μ_14 = μ_2 × μ_7（非被約）。中心になりうるのは s = 0 の上（= v の上）の点だけ、というのがこのメモの主張である。

## 1. 読んだもの

| 文献 | 版 | 読んだ頁 |
|---|---|---|
| Bergh, Functorial destackification… arXiv:1409.5713 | **v1**（arXiv には v1 しかない。2014-09-19） | p.2–8、p.14–16、p.20–36 |
| AQS, Torus actions, weighted blow-ups… arXiv:2507.01232 | **v3** | p.2–3、p.13–14、p.20–21 |
| Quek–Rydh, Weighted blow-ups | 著者サイトの草稿（2022-03-29 付、46 頁、「DRAFT version with 2 missing sections」） | p.4–5、p.7–8、p.21–24、p.32–35 |

未読：Bergh の雑誌版（Compositio 153 (2017)）。Rosenblad の preprint（AQS が [Ro] として引用）。AQS の v1・v2。Keel–Mori、Alper、AOV の原文。

注意：タスク文にあった「Quek–Rydh arXiv:2106.01376」は別の論文（天文学）だった。Quek–Rydh は arXiv になく、AQS p.21 と Włodarczyk p.50 も著者サイトを出典にしている。

## 2. (a) 原典に書いてあること

**Bergh v1**
1. Thm 1.2（p.3）：standard pair（Def 2.1、p.5：tame・S 上滑らか・有限表示のスタックと、順序つき SNC 因子）で安定化群が対角化可能なら destackification が存在し、「functorial with respect to arbitrary base change S′ → S and with respect to gerbes and smooth, stabiliser preserving maps X′ → X」。**同型の条項はない。**
2. 関手性の意味（p.7–8）：引き戻した列から空の blow-up を除いたものが、X′ に対する列と一致すること。「such may occur after pulling back blow-up sequences along morphisms which are not surjective」（p.6）。「monomorphisms between stacks are stabiliser preserving」（p.7）。
3. §2.6（p.8）：「We do not want our algorithms to modify the locus lying over the smooth locus of the coarse space of the original stack.」設計の意図として書かれている。定理の形ではない。
4. Prop 6.11（p.24）：「Let (X, E)/S be a standard pair with diagonalisable stabilisers, and ι : U → W a smooth conormal invariant. Let m be a maximal value for ι. Then the locus where ι obtains m has a unique structure of smooth substack of X having normal crossings with E.」**1 つの不変量 ι についての主張で、複数の不変量の比べ方は出てこない。** 値の集合 W は半順序集合（Def 6.5、p.21）。
5. Prop 7.9（p.29）：independency index・divisorial index・divisorial index along a divisor は smooth。toroidal index と divisorial type は「not smooth, but they are locally constant on the locus where the independency index obtains its maximum」。
6. Algorithm C（p.30）：C1「Let Z_i be the locus in X_i where the divisorial index … is maximal. If Z_i = X_i, then the algorithm terminates.」
7. Algorithm E（p.33）：E1「Consider the aggregate conormal invariant, composed by the independency index, the toroidal index and the divisorial type. Let Z_i be the locus … where the realisation of this invariant obtains its maximum. If Z_i = X_i the algorithm terminates.」**3 つをどの順で比べるかは書かれていない。**
8. E3–E4 は Algorithm A の結果を移す。Algorithm A（p.14）の出力は「a sequence of admissible stacky modifications」。admissible は「the centre is contained in the support of D」（Def 2.6、p.8）。root を取るのは distinguished な光線だけ（A3、p.15）。
9. Algorithm D（p.31）：「each of the centres Z_i in the blow up sequence is contained in exactly one of the components of D_i」。
10. p.34：「Since all blow-ups during a single iteration have centres lying above Z_0, …」。
11. p.36：E の後に因子の成分を分け直す操作が要るが「produces a sequence of trivial blow-ups, but we omit the details」。

**AQS v3 Thm 5.1（p.14）**
「Let C_0 ⊂ S_0 be a smooth hypersurface in a smooth, tame Artin stack with finite diagonal and abelian inertia, having coarse moduli spaces … Let U ⊂ S_0 be the open locus where inertia is trivial, which we assume dense. There is a modification S_1 → S_0, so that … S_1 → S_0 is an isomorphism along U, and the coarse moduli spaces … are also smooth, and are projective over …」。
直前の文（p.14）：「a smooth hypersurface in a smooth ambient stack with trivial generic stabilizers. In particular they are of finite type over a field.」
見出しは「Theorem 5.1 (Bergh [B, Theorem 1.1], see also Rosenblad [Ro])」。証明はない。[B] は雑誌版を指す。

**Quek–Rydh 草稿**
- Def 3.2.1（p.24）：Rees 代数 I• に沿う重み付き blow-up は Bl_{I•} X = Proj_X(I•) = [(Spec I• ∖ V(I_+))/G_m]（Proj の定義は p.5）。
- Remark 3.2.4（p.24）：拡張 Rees 代数を使っても同じスタックになる。
- Prop 1.6.1（p.7）：「(i) Proj_X(R) has finite diagonal relative to X. … (ii) If R is finitely generated, then Proj_X(R) is proper over X. (iii) The coarse space … is the usual Proj_X(R).」
- p.5：「By Lemma 1.1.2, Proj_X(R) is a tame algebraic stack」。安定化群は μ_d（Lemma 1.1.2、p.4）。

## 3. (b) 私の推論

### 推論 A：Y は Quek–Rydh の重み付き blow-up である
R の次数によるフィルトレーション I_n = R_{≥n} を取る。拡張 Rees 代数は ⊕_{n∈Z} I_n s^{−n} で、これは B = R[s]（wt s = −1）の次数 n 部分 R_{≥max(n,0)} と一致する（proof-gaps の記号の節）。V(B_+) = {v} × A¹ なので、Y = [(Spec B ∖ V(B_+))/G_m] = Bl_{I•} X（Remark 3.2.4）。R は有限生成なので I• は有限生成で、Def 3.1.1 の Rees 代数の条件を満たす。

### AQS Thm 5.1 の仮定との照合

| Thm 5.1 の文言 | Y で成り立つ理由 | 種別 |
|---|---|---|
| smooth | (A4) より (X∖{v}) × A¹ が k 上滑らか。G_m は滑らか | (b)、初等的 |
| tame Artin stack | QR p.5 の文。または有限慣性＋安定化群 μ_r | (a)＋推論 A |
| finite diagonal | QR Prop 1.6.1(i)：X 上相対的に有限。X はアフィンなので k 上でも有限 | (a)＋推論 A |
| abelian inertia | 慣性は G_m × U の部分群スキーム | (b)、初等的 |
| U（慣性が自明な開集合）が稠密 | {s ≠ 0} ⊂ U。s は B の非零因子なので {s ≠ 0} は稠密 | (b) |
| finite type over a field（定理の外の文） | R は有限生成 k-代数 | (b) |
| trivial generic stabilizers（定理の外の文） | 上と同じ | (b) |
| smooth hypersurface C_0 ⊂ S_0 | 命題 M には超曲面がない。C_0 = E = V(s) と取れば滑らかな因子 | (b)。**形の不一致** |

「finite diagonal」は直接にも確かめられる。正次数の斉次元 b, b′（次数 e, e′）について、作用の射に対応する環の射 B_b ⊗ B_{b′} → B_{bb′}[t, t⁻¹]、b_1 ⊗ b_2 ↦ b_1 · t^{deg b_2} b_2 が有限であればよい。t^e は b⁻¹ ⊗ b の像、t^{−e} は b ⊗ b⁻¹ の像なので t は整。b′⁻¹ = t^{e′} ·（1 ⊗ b′⁻¹ の像）も整。QR の証明（p.8）と同じ計算である。

### 推論 B：中心は安定化群が自明な点を通らない（順序によらない）

A(ξ) = 0 の点 ξ では、定義から次が言える。
- divisorial index（Def 7.6）= 0。a_i がすべて 0 なので、A_div に入らない a_i はない。
- independency index（Def 7.1）= 0。どの ⟨a_i⟩ も自明なので、すべての成分が independent。
- toroidal index（Def 7.2）= 0。relevant な residual 成分（a_i ≠ 0 のもの）がない。
- divisorial type（Def 7.4）は (B, b) = (0, 0)。これは T(E) の半順序の最小元で、整列順序は半順序と両立する（p.27）ので、整列順序でも最小。

つまり ξ では、E1 の 3 つの成分がそれぞれ取りうる最小の値になる。**3 つを辞書式にどの順で比べても、成分ごとに比べても、ξ での値は全体の最小元である。** ξ が最大値の場所 Z_i に入るなら、最大値 = 最小値となり不変量は定数、Z_i = X_i で、アルゴリズムはそこで止まる。C1 も同じ。したがって C2・E2 の中心は ξ を通らない。

残りの中心は次のとおり。
- E4 の中心は distinguished 因子の台に含まれる（上の 8）。
- Algorithm D の中心は distinguished 因子の成分に含まれる（上の 9）。
- root は distinguished 因子に沿ってだけ取る。
- distinguished 因子は、その反復の E2 以降にできた例外因子なので、Z_i の上にある。

帰納法：「X_i → X_0 は、安定化群が自明な開集合 V の上で同型」を仮定する。V の上の点は X_i でも A = 0 なので、次の中心は V の上を通らない。よって X_{i+1} → X_0 も V の上で同型。

Prop 7.9 の「independency index が最大の場所の上で局所定数」という文は、independency index を最初に比べる辞書式順序を示唆する。ただしこれは示唆であって、E1 には書かれていない。推論 B はこの点を使わない。

### 推論 C：関手性からの別経路

開埋め込み j: Y° = {s ≠ 0} → Y は滑らかな単射なので stabiliser preserving（上の 2）。関手性により、Y の列を Y° に引き戻して空の blow-up を除いたものは、(Y°, ∅) に対する列に等しい。Y° は代数空間で因子がないので、C1 で divisorial index ≡ 0、E1 で不変量が定数となり、どちらも最初の判定で止まる。よって (Y°, ∅) の列は空で、Y の列の中心はすべて Y° と交わらない。
B と C は別の根拠（B は中心の位置の記述、C は Thm 1.2 の関手性）から同じ結論に至る。

## 4. 書ける一歩

> **ステップ（X∖{v} の上で同型）。** Y = Bl_{I•} X（I_n = R_{≥n}）とし、ρ: Y → X を構造射とする。ρ⁻¹(X∖{v}) = Y° = {s ≠ 0} ≅ X∖{v}（proof-gaps 3 節）。
> Bergh Thm 1.2 を (Y, {E}) に当てて得た列 Y_m → … → Y_0 = Y の中心は、どれも Y° と交わらない（推論 B または C）。よって Y_m ×_Y Y° ≅ Y°。
> 粗空間は開埋め込みによる基底変換と交換するので、X~ = (Y_m)^cs の中で X∖{v} の逆像は (Y°)^cs = Y° ≅ X∖{v}。つまり X~ → X は X∖{v} の上で同型である。
> 引用で済ませる場合：AQS 2507.01232v3 Thm 5.1 を S_0 = Y、C_0 = E に当てると「S_1 → S_0 is an isomorphism along U」、U ⊃ Y°。仮定は 3 節の表のとおり。

引用する番号：Bergh v1 Thm 1.2（p.3）、§2.5（p.8）、Def 7.1・7.2・7.4・7.6（p.26–28）、Alg C（p.30）、Alg D（p.31）、Alg E（p.33）、Alg A（p.14–15）、Def 2.6（p.8）。AQS v3 Thm 5.1（p.14）。QR 草稿 Def 3.2.1、Remark 3.2.4、Prop 1.6.1（p.7、p.24）。

## 5. 言えること・言えないこと

**言えること**
- Bergh v1 の Thm 1.2・Prop 6.11・Algorithm E には、同型の条項も、E1 の不変量の順序も書かれていない（原典で確認）。
- 順序をどう読んでも、C2・E2 の中心は A(ξ) = 0 の点を通らない（推論 B。定義 7.1–7.6 だけを使う）。
- Y は AQS Thm 5.1 の仮定を満たす。ただし定理は「超曲面つき」の形で書かれている。
- 「finite diagonal」は QR Prop 1.6.1(i) に書いてあり、直接の計算でも確かめられる。

**言えないこと（残る穴）**
1. Bergh は E の後の「成分を分け直す」操作の詳細を省いている（p.36）。原典は「trivial blow-ups」と言うだけで、推論 B はこの部分を原典の言葉どおりに受け取っている。
2. E3–E4 の中心が distinguished 因子に含まれることは、Algorithm A の出力が「admissible」だという原典の一文に頼っている。A2 で選ぶ形式和の台が distinguished な光線を必ず含むかどうかは、A1–A2 の文面からは私には読み切れなかった。推論 C はこの点に頼らない。
3. AQS Thm 5.1 には証明がなく、「[B, Theorem 1.1]」を引く。arXiv v1 の Thm 1.1 は divisorialification で、主定理は Thm 1.2 である。雑誌版で番号が違う可能性があるが、雑誌版は未読。Rosenblad の preprint も未読。
4. 「粗空間が開埋め込みと交換する」「有限慣性の tame スタックの粗空間」は Keel–Mori・AOV の標準的な事実として使った。原文は未読。
5. このメモ全体が未レビューである。T009 を「閉じた」と書くかどうかは人間が決めること。
