> 作業メモ（2026-12-09、T014・T016）。サブエージェント（Claude）が PDF を読んで作成した紙の上の議論で、人間のレビューも Lean による確認も受けていない。
> 頁は、arXiv 版は PDF の頁、雑誌論文は雑誌の頁。「推論」と書いた部分は原典の記述ではない。
> 読めなかった文献は「未読」と明記した。未読の文献の内容は二次情報としてだけ書いている。

# T014 / T016 有理性の判定（2026-12-09）

## 結論

**(A4) のもとで、Bergh の解消 π: X~ → X の高次順像は R の次数付き局所コホモロジーで書けます（紙の議論）。**
D = dim R ≥ 2、m = R_+、R は正規とします。

- (O) i ≥ 1 で R^iπ_*O_{X~} ≅ [H^{i+1}_m(R)]_{≥0}（次数 0 以上の部分）。
- (ω) 1 ≤ i ≤ D−2 で R^iπ_*ω_{X~} ≅ ([H^{D−i}_m(R)]_{<0}) の双対。R^{D−1}π_*ω_{X~} = 0。π_*ω_{X~} = [ω_R]_{>0}。（こちらの議論は grauert-riemenschneider-2026-12-09.md）

ここから次が出ます。

1. **「R^iπ_*O = 0（i > 0）」⇔ H^j_m(R) の次数 ≥ 0 の部分が 2 ≤ j ≤ D で消える ⇔ H^i(Proj R, O(n)) = 0（i > 0、n ≥ 0）。** proof-gaps 6 節の予想は、この「O だけの定義」については、標数によらずそのまま出ます。
2. **しかし、これは正標数では「有理特異点」の標準的な定義より弱い条件です。** 正標数で使われる定義（Kempf／KKMS の rational resolution、Chatzistamatiou–Rülling、Baudin–Kawakami–Rösler）は、R^iπ_*ω = 0 または Cohen–Macaulay 性も要求します。この定義では
   **X が有理 ⇔ R が Cohen–Macaulay かつ a(R) < 0**
   となります。a(R) は a-不変量（H^D_m(R) が 0 でない最大の次数）です。これは Flenner・渡辺の標数 0 の判定と同じ形です。
3. **超曲面 R = k[x_1..x_n]/(f)（n ≥ 3）では R は Cohen–Macaulay で a(R) = d − Σw_i なので、どの定義でも「有理 ⇔ d < Σ w_i」になり、標数によりません。** 幾何種数は p_g = dim R^{D−1}π_*O = Σ_{j=0}^{d−Σw} dim R_j です。
4. **文献（T016）：** 渡辺 1981 の Thm 3.3 は同じ式 R^pΦ_*O_Y ≅ ⊕_{n≥0} H^p(X, O_X(nD)) を標数 0 で述べており、その節の冒頭で「正標数では有理特異点の定義がまだ確立していないので char(k) = 0 を仮定する」と明記しています。正標数で「Cohen–Macaulay かつ a(R) < 0 ⇔ 有理」を解消つきで述べた文献は、今回の探索では見つかりませんでした（探索は狭い。Flenner 1981 と渡辺 1983 は未読）。

具体例：E_8 型 f = x² + y³ + z⁵、重み (15,10,6)、d = 30、Σw = 31。a(R) = −1 < 0 なので標数 2・3・5 でも有理（(A4) が成り立つ限り）。一方 F-有理ではありません（Takagi–Watanabe p.6、後述）。
単純楕円型 f = x³ + y³ + z³、重み (1,1,1)、d = 3 = Σw。a(R) = 0 で、R^1π_*O ≅ [H²_m(R)]_0 ≅ R_0 の双対 = k（1 次元）。p_g = 1 と合います。

## 用語

- **a-不変量 a(R)**：a(R) = max{n : [H^D_m(R)]_n ≠ 0} = −min{n : (K_R)_n ≠ 0}（Goto–Watanabe (3.1.4)、p.194）。K_R = ω_R は次数付き標準加群。超曲面では a(R) = d − Σ w_i（Goto–Watanabe Remark (3.1.6)、p.194 の式 a(R/(f)) = a(R) + deg f と a(k[x]) = −Σw_i から。後者は原典で場所を確認していない）。
- **X′**：重み付き blow-up の粗空間。X′ = Y^cs = Proj_R ⊕_{n≥0} R_{≥n}（proof-gaps 2 節）。ρ′: X′ → X。E ⊂ X′ は例外因子（零切断）。
- **P、𝒫**：P = Proj R（粗空間）。𝒫 = [(X∖{v})/G_m]（スタック）。c: 𝒫 → P。
- **O_P(n)**：次数付き加群 R(n) に対応する P 上の層。O_P(n) = c_*O_𝒫(n)。階数 1 の反射的層だが、一般には可逆でない。

## 1. 「有理特異点」の定義（正標数）

| 定義 | 内容 | 出典（読んだ場所） |
|---|---|---|
| (K) rational resolution | X 正規、解消 g で R^ig_*O = 0 かつ R^ig_*ω = 0（i > 0） | CR2011 p.2 が KKMS I §3 p.50 を引用。Kovács (1703.02080) p.2–3 も同じ |
| (B) | X が Cohen–Macaulay、かつ O_X → Rπ_*O_Y が同型 | Baudin–Kawakami–Rösler (2506.21381) Def 2.1、p.3 |
| (P) pseudo-rational | 正規・Cohen–Macaulay、かつ正規な Y からのすべての固有双有理射で π_*ω_Y = ω_X | Takagi–Watanabe p.8 の記述（Lipman–Teissier の原典は未読） |
| (O) | R^iπ_*O = 0（i > 0）だけ | 渡辺 1981 p.209（標数 0 に限って採用） |

原典の記述：
- CR2011（arXiv:0911.3599v2）Theorem 1、p.2：k が完全体で、X・Y が k 上滑らかな整スキームで S 上固有双有理同値なら R^if_*O_X ≅ R^ig_*O_Y、R^if_*ω_X ≅ R^ig_*ω_Y。p.2：「Theorem 1 implies that if an integral normal scheme over a perfect field has a rational resolution, then any resolution of X is a rational resolution.」
- Kovács (1703.02080) Lemma 2.2、p.3：(K) ⇒ Cohen–Macaulay（Grothendieck 双対）。BKR p.3：(B) ⇒ GR 消滅（Grothendieck 双対）。したがって **(K) ⇔ (B)**。
- **Kovács「Rational singularities」(arXiv:1703.02269) は撤回されています**（v14、2024-10-23。コメント：「There's likely an error in the proof of the main theorem.」）。解消を使わない定義の根拠としては使えません。

この議論が与えるのは、Bergh の解消 π についての (O)・(ω) の計算です。k が完全体なら、CR2011 Theorem 1 により、滑らかなスキームによるどの解消でも同じ値になります（X~ がスキームであることは 2 節 (a′)）。
(P) の「すべての Y」については未確認です（解消 π についての条件 π_*ω_{X~} = ω_X は ⇔ a(R) < 0。grauert-riemenschneider ノート 3 節）。

## 2. 議論の各ステップと出典

記号：g: Y_m → Y は Bergh の滑らかな stacky blow-up 列（Bergh Def 2.2、p.6）。c: Y → X′、c_m: Y_m → X~ は粗空間への射。h: X~ → X′。π = ρ′∘h。

**(a) 滑らかな中心での blow-up と root stack は Rπ_*O を変えない。** 原典に記載。
Bergh–Lunts–Schnürer（arXiv:1601.04465v2）Example 4.6、p.15：「examples of concentrated morphisms f : X → Y of algebraic stacks such that … the natural morphism O_Y → Rf_*O_X is an isomorphism」として
「(a) blow-ups of smooth algebraic stacks over a field in a smooth locus」と「(e) the morphism π in the root diagram (3.2)」（π は r 乗 root stack の射、Thm 4.7、p.15）を挙げています。r に条件はありません（p | r でもよい）。
Bergh の stacky blow-up は「usual blow-ups with smooth centres and root stacks」（Bergh p.1）なので、合成して Rg_*O_{Y_m} = O_Y（推論：合成するだけ）。

**(a′) X~ はスキームで、X′ 上射影的。** 原典に記載。Bergh–Rydh（arXiv:1905.00872v1）Remark (1.3)、p.4：「It follows that Y_cs → X_cs is projective … each morphism X_{i+1,cs} → X_{i,cs} is a blow-up.」X′ は X 上射影的なスキーム（proof-gaps 2 節）なので X~ もスキームです。

**(b) tame スタックの粗空間への押し出し。** 原典に記載。
AOV（arXiv:math/0703310v1）Def 3.1、p.18：「The stack M is tame if the functor ρ_* : QCoh M → QCoh M is exact.」
BLS Lemma 4.5、p.14：「Let X be a tame algebraic stack with finite inertia, and let π : X → X_cs denote the canonical morphism to its coarse space. Then the natural morphism O_{X_cs} → Rπ_*O_X is an isomorphism.」

**(a)+(b) ⇒ Rh_*O_{X~} = O_{X′}。** 推論。h∘c_m = c∘g なので
Rh_*O_{X~} = Rh_*Rc_{m*}O_{Y_m} = Rc_*Rg_*O_{Y_m} = Rc_*O_Y = O_{X′}。
よって Rπ_*O_{X~} = Rρ′_*O_{X′}。ここで X∖{v} 上で π が同型であること（proof-gaps 4 節の未確認点）は使っていません。

注意：CR2011 Thm 4.3.1（p.55、tame quotient の版）はここでは使えません。CR の「tame quotient」は「次数が k で可逆な有限射で滑らかなスキームに覆われる」（Def 4.2.6、p.54）であり、p | r の μ_r 商は次数が p の倍数です。

**(c) X′ は P 上アフィンで、コホモロジーは次数で分かれる。** 推論（チャート計算）＋渡辺 1981 に同じ記述。
斉次元 f（次数 e > 0）について、X′ のチャートは Spec (R_f)_{≥0}、(R_f)_{≥0} = ⊕_{n≥0} Γ(D_+(f), O_P(n))。よって q: X′ → P はアフィンで q_*O_{X′} = ⊕_{n≥0} O_P(n)、
H^i(X′, O_{X′}) = ⊕_{n≥0} H^i(P, O_P(n))。
渡辺 1981（Nagoya Math. J. 83）p.204：C^+ = Spec_X(⊕_{n≥0} O_X(nD)T^n) について「C^+ is isomorphic to Proj(R^♮)」。Lemma (2.1)、p.206：R(n)~ ≅ O_X(nD)。Prop (2.2)、p.207：H^p_m(R) ≅ ⊕_{n∈Z} H^{p−1}(X, O_X(nD))（p ≥ 2）。これらは任意の体 k で述べられています（R は正規）。

**(d) まとめ。** i ≥ 1 で R^iπ_*O_{X~} = H^i(X′, O) = ⊕_{n≥0} H^i(P, O_P(n)) = [H^{i+1}_m(R)]_{≥0}。i = 0 では π_*O = ⊕_{n≥0} H^0(P, O_P(n)) = R（R 正規、D ≥ 2）。

**(e) 超曲面。** R = k[x]/(f)、n ≥ 3、(A4)。R は Cohen–Macaulay、孤立特異点で D ≥ 2 なので正規。H^j_m(R) = 0（j < D）、a(R) = d − Σw_i。
よって R^iπ_*O = 0（1 ≤ i ≤ D−2）、R^{D−1}π_*O ≅ ⊕_{n=0}^{a} (R_{a−n}) の双対。これが 0 ⇔ d < Σw_i。

## 3. スタックと粗空間：切り捨ての扱い

- H^i(P, O_P(n)) = H^i(𝒫, O_𝒫(n))。c_* が完全で c_*O_𝒫(n) = O_P(n) だからです（(b)）。**O については、R(n)~ を使う限りずれは起きません。**
- Demazure–渡辺の書き方では、R = ⊕ H^0(P, O_P(nD))（D は豊富な Q-因子）で O_P(n) = O_P(⌊nD⌋)（渡辺 1981 Lemma 2.1）。
- 間違いになる読み方：O_P(n) を「O_P(1) の n 回テンソル」と読むこと。O_P(n) ⊗ O_P(m) → O_P(n+m) は一般に同型でなく、O_P(1) は可逆とは限りません。
- 例：E_8（重み 15,10,6）。P = P¹、D = (1/2)P_1 + (1/3)P_2 + (1/5)P_3 − P_0、deg D = 1/30。O_P(1) = O(⌊D⌋) = O_{P¹}(−1) で、R_1 = 0 と合います。O_P(30) = O_{P¹}(1) ですが、O_P(1)^{⊗30} = O_{P¹}(−30) です。
- ω の側の切り捨ては O より危険です（grauert-riemenschneider ノート 4 節）。

## 4. 文献（T016）

### 読んだもの
- **K. Watanabe, Some remarks concerning Demazure's construction of normal graded rings, Nagoya Math. J. 83 (1981), 203–211**（Cambridge Core の PDF、全文）。
  - Thm (2.8)、p.208：K_R = ⊕_{n∈Z} H^0(X, O_X(K_X + D′ + nD))、D′ = Σ (q_V − 1)/q_V · V。体 k は任意。
  - §3 冒頭、p.209：「In this section, we assume char(k) = 0 since the definition of rational singularities is not founded yet in positive characteristics.」有理の定義は R^pΦ_*(O_Y) = 0 のみ。
  - Thm (3.3)、p.210：条件 (3.1)（X が有理特異点のみ、D − ⌊D⌋ の台が正規交叉など）のもとで R^pΦ_*(O_Y) ≅ ⊕_{n≥0} H^p(X, O_X(nD))。「In particular, R is a rational singularity if and only if R is a Macaulay ring and the invariant a(R) is negative.」
  - 証明（p.210）で標数 0 を使う箇所は、(i) R^pΦ_*O が解消によらないこと、(ii) C^+ が有理特異点のみを持つこと（KKMS、トロイダル）、(iii)「In particular」の部分（Cohen–Macaulay 性）です（(iii) は私の読み。原典は理由を書いていません）。
  - Conjecture (3.7)、p.211：「If R is a Macaulay graded ring with isolated singularity and if a(R) < 0, then is R a rational singularity?」
- **Goto–Watanabe, On graded rings I, J. Math. Soc. Japan 30 (1978)**（J-STAGE の PDF。該当箇所のみ）：(3.1.1) p.193–194、(3.1.3) p.194（K_{R^{(d)}} = (K_R)^{(d)}）、(3.1.4) p.194（a(R) の定義）、(3.1.6) p.194。標数の仮定はありません。
- **Takagi–Watanabe, F-singularities（arXiv:1409.3473v2、サーベイ）**：
  - Remark 2.11、p.6：正標数で R が Cohen–Macaulay・孤立特異点・a(R) < 0 なら「R is a pure subring of some F-rational graded ring」（出典は Watanabe 1997、Hara–Watanabe–Yoshida 2002。どちらも未読）。同じ場所に、x²+y³+z⁵ は a(R) = −1 で、p ≤ 5 では F-有理でないとあります。
  - Cor 2.19、p.9（Smith 1997、未読）：「Excellent F-rational rings are pseudo-rational.」
  - Prop 3.15、p.13（Hochster–Huneke 1994、未読）：次数付き環 R（R_0 は標数 p の体）が F-有理 ⇔ (1) Cohen–Macaulay (2) F-injective (3) m 以外の素イデアルで F-有理 (4) a(R) < 0。直前に「This should be compared with a criterion for rational singularities given in [21], [120]」（[21] = Flenner 1981、[120] = Watanabe 1983）とあります。
  - Thm 3.23、p.17（Hara 1998、Mehta–Srinivas。未読）：標数 0 で、有理特異点 ⇔ F-rational type。
  - Prop 3.7、p.10（Fedder の判定法）と p.11：超曲面では F-pure ⇔ f^{p−1} ∉ (x_1^p, …, x_n^p)。p.13 の図：quasi-Gorenstein なら F-injective ⇒ F-pure。
- **Chatzistamatiou–Rülling 2011、Kovács 1703.02080、Baudin–Kawakami–Rösler 2506.21381**：1 節のとおり。BKR p.1：「Notably, all known counterexamples fail to be Cohen–Macaulay」（GR 消滅の反例について）。

### 未読（入手できなかった）
- **H. Flenner, Rationale quasihomogene Singularitäten, Arch. Math. 36 (1981), 35–44**：Springer の PDF は取得できず。内容は未読。標数の仮定も確認できていません。
- **K. Watanabe, Rational singularities with k*-action, Commutative Algebra (Trento 1981), Lecture Notes in Pure Appl. Math. 84, Dekker 1983, 339–351**：入手できず。未読。
- Hara 1998（Amer. J. Math. 120）、Smith 1997、Hochster–Huneke 1994、Fedder–Watanabe 1989、Watanabe 1997、Hara–Watanabe–Yoshida 2002、Lipman–Teissier 1981、KKMS：未読。上の記述は Takagi–Watanabe と CR2011 経由の二次情報です。
- Kovács 1703.02269：v13 の PDF は取得したが、撤回済みなので内容は使っていません。

### T016 の問いへの答え
- 「a-不変量による判定は、解消があれば正標数でも既に示されているか」：**そう述べた文献は見つかっていません。** 渡辺 1981 は明示的に標数 0 に限っています。Flenner と渡辺 1983 は未読なので、そこに正標数の記述があるかは分かりません。
- 渡辺 1981 Thm 3.3 の証明の骨格（Φ を C^+ 経由に分解し、C^+ 上で次数ごとに計算する）は 2 節の議論と同じです。2 節は、標数 0 の入力 (i)(ii) を CR2011 と BLS/AOV で、(iii) を双対の議論（GR ノート）で置き換えたものに当たります。新しい考えは入っていません（推論）。
- F-有理性との関係（推論。Takagi–Watanabe Prop 3.15 と上の結論 2 を組み合わせただけ）：(A4) のもとでは条件 (3) は自動なので、**F-有理 ⇔ 有理（(K) の意味）かつ F-injective**。超曲面では **F-有理 ⇔ d < Σw_i かつ f^{p−1} ∉ (x_1^p, …, x_n^p)**。

## 5. 計算で試せる予測（T015・T019 向け）

1. (A4) を満たす曲面の行すべてで、解消グラフが有理（Artin の判定）⇔ d < Σw_i。より強く p_g = Σ_{j=0}^{d−Σw} dim_k R_j。
2. (A4) かつ d < Σw_i の行で、F-有理 ⇔ f^{p−1} ∉ (x_1^p, …, x_n^p)。E_8（重み 15,10,6）は p = 2, 3, 5 で F-有理でなく、p ≥ 7 で F-有理（手計算：p = 7 では f⁶ に z⁶x⁶y⁵ の項が係数 60 ≢ 0 で残る）。
3. a(R) < 0 だけでは足りない例（Cohen–Macaulay でない）：楕円曲線の錐 k[x,y,z]/(3 次式) と k[s,t] の Segre 積 R（E × P¹ の O(1,1) による錐、D = 3）。Künneth から H²_m(R) は次数 0 に k が 1 つだけ、a(R) = −2。予測：R^1π_*O ≅ k（有理でない）、GR 消滅は成り立つ。

## 言えること／言えないこと

**言えること（紙の議論。出典つきのステップと、合成・チャート計算の推論からなる）**
- (A4)、D ≥ 2、R 正規のもとで、Bergh の解消について R^iπ_*O_{X~} ≅ [H^{i+1}_m(R)]_{≥0}（i ≥ 1）。標数、p | r に条件はない。
- 超曲面では「R^iπ_*O = 0（i > 0）⇔ d < Σw_i」。Cohen–Macaulay なので (K)・(B) の意味の有理性とも一致する（GR ノートと合わせて）。
- k が完全体なら、値は滑らかなスキームによる解消の取り方によらない（CR2011 Theorem 1）。

**言えないこと**
- 「(O) だけで有理」とは、正標数では言えない。R が Cohen–Macaulay でなければ (O) が成り立っても (K)・(B) の意味では有理でない（そのような (A4) の実例は未構成。GR ノート 5 節）。
- k が完全体でないときの解消からの独立性（CR2011 4.4.1 が未解決問題として挙げている、p.59）。
- pseudo-rational（すべての正規な Y についての条件）との一致。
- Flenner 1981・渡辺 1983 の内容と標数の仮定（未読）。
- Grothendieck 双対・局所双対の出典番号（GR ノートで使用）は記憶によるもので、原典で場所を確認していない。
- R が正規でない場合（(A4) でも起こりうる。π_*O は正規化になる）。
