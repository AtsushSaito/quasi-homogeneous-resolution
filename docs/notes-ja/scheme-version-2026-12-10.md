> 作業メモ（2026-12-10、T043）。サブエージェント（Claude）が PDF を読んで書いた紙の上の議論で、人間のレビューも Lean による確認も受けていない。
> 各ステップに種別を付ける：**(a)** = 原典の文面（英語のまま引用、頁つき）、**(b)** = 私の議論（全文を書く）、**(c)** = 未解決・未確認。
> 頁は arXiv 版 PDF の頁。他のファイルは編集していない。

# 命題 M のスキーム版：X~ は滑らかな k-スキームで、X 上射影的・双有理、X∖{v} の上で同型（2026-12-10）

## 0. 結論

**スキーム版は、Bergh–Rydh の Theorem B を引用すれば、紙の上で最後まで書ける。失敗したステップも、追加の仮定が要るステップも見つからなかった。**
ただし次の 3 点は「引用して終わり」にはならなかった。これがこのメモの発見である。

1. **Remark (1.3)（射影性）は証明のない注意書きで、そのままでは根拠にならない。** 引用先 [Kre09] は入手できず未読。検索で見た要旨では Deligne–Mumford スタック（標数 0）の話で、p が r を割るときの Y（Deligne–Mumford でない）に当てはまるかは分からない。そこで射影性は Remark (1.3) を使わず、私の補題（下の補題 P：「tame スタックの blow-up の粗空間は、粗空間の blow-up である」）で埋めた。補題 P は Remark (1.3) の最後の一文「each morphism X_{i+1,cs} → X_{i,cs} is a blow-up」と同じ内容である。
2. **「X∖{v} の上で同型」は Theorem B の文面には無い。** Remark (6.7)・(6.8) が言うのは前半（divisorialification）だけである。全体については、Theorem B の関手性の条項と「Spec k に対する列は空」という観察から導いた（下のステップ 4。Algorithm E の不変量の中身は使わない）。
3. **「standard pair」の定義は Definition (3.1) ではなく Definition (3.5) である。** 序文（p.3）は「(see Definition 3.1)」と書くが、(3.1) は simple normal crossings divisor の定義。

用語（初出のものだけ）：
- **粗空間**（coarse space）：スタック 𝒴 から代数空間への射のうち普遍的なもの 𝒴 → 𝒴_cs。点の集合は変えず、安定化群の情報だけを捨てる。
- **tame**：慣性（各点の安定化群を束ねたもの）が有限で、安定化群が linearly reductive（表現の不変部分を取る操作が完全）であること。μ_r は p | r でも tame。
- **stacky blow-up**：滑らかな中心での普通の blow-up か、因子に沿う root stack（因子の r 乗根を形式的に付け加える操作）。
- **standard pair**：基底の上で滑らかなスタックと、順序つきの単純正規交叉因子の組（定義は 1 節に引用）。

具体例：R = k[x,y,z]/(x² + y³ + z⁷)、重み (21,14,6)、k = F_7(t)（完全体でない）。Y の点 (u,s) の安定化群は、s ≠ 0 で自明、s = 0 かつ x = z = 0 で μ_14 = μ_2 × μ_7（非被約）。この場合も下の定理 S の仮定はすべて満たされ、X~ は F_7(t) 上滑らかな準射影的スキームになる、というのが主張である。

### 定理 S（このメモで書ける形。未レビュー）

> k を任意の体（標数も、完全かどうかも問わない）とする。R を有限生成 N-次数付き k-代数で、整域、R_0 = k、dim R ≥ 1 とする。X = Spec R、v = V(R_+) とし、**X∖{v} が k 上滑らか**（A4）と仮定する。このとき k-スキーム X~ と射 π: X~ → X で次を満たすものがある。
> 1. X~ は k 上滑らかで、整、k 上準射影的。
> 2. π は射影的かつ双有理。
> 3. π は X∖{v} の上で同型。
> 4. （付記、(b)）π⁻¹(v) の台は、k 上相対的な単純正規交叉因子の台である。
>
> 重みが p で割れるか、次数が p で割れるか、well-formed かどうかは問わない。

依存しているもの（どれも私は証明を確かめていない）：
| 何に | 状態 |
|---|---|
| Bergh–Rydh Theorem B（arXiv:1905.00872v1、プレプリント） | 文面を引用。証明（4・5 節、付録、[Ber17] の Algorithm E）は追っていない |
| Y の粗空間が X′ = Proj ⊕ R_{≥n} t^n であること | proof-gaps 命題 2.1（未レビュー）と Quek–Rydh 草稿 Prop 1.6.1(iii) |
| 有限群スキームによる商の古典的事実（下の (Q)） | 出典を記憶で挙げただけ。原典未読 |
| AOV Theorem 3.2（tame スタックの局所構造） | arXiv 版 v1 の文面を引用。雑誌版と未照合 |

## 1. 読んだもの

| 文献 | 版 | 読んだ範囲 |
|---|---|---|
| Bergh–Rydh, Functorial destackification and weak factorization of orbifolds, arXiv:1905.00872 | **v1**（2019-05-02、37 頁）。2026-12-10 に arXiv の abs ページで確認：**v1 しかない** | p.1–13（序文、2 節、3 節、Thm 4.1）、Def 5.8、Thm 5.13 の文面、p.21–25（6 節・7 節の全部） |
| Bergh, Functorial destackification of tame stacks with abelian stabilisers, arXiv:1409.5713 | v1（2014-09-19） | p.5–8（Def 2.1〜2.6、2.5 節）、p.33–36（Algorithm E、Prop 8.3、証明の締め） |
| Abramovich–Olsson–Vistoli, Tame stacks in positive characteristic, arXiv:math/0703310 | v1（2007-03-11） | p.2 の規約、Def 2.4、Prop 2.7・2.10 の文面、p.18–20（Def 3.1、Thm 3.2、Cor 3.3 と証明、Prop 3.6 の文面） |

記号は proof-gaps-2026-12-06.md と同じ：U = (X∖{v}) × A¹、G_m の作用 t·(u,s) = (t·u, t⁻¹s)、Y = [U/G_m]、E = V(s)、Y° = {s ≠ 0}、ρ: Y → X、X′ = Proj_R ⊕_{n≥0} R_{≥n} t^n。f_1,…,f_m は R の斉次生成元、deg f_i = d_i > 0。

## 2. ステップ 1：(Y, {E}) は Spec k 上の standard pair で、有限慣性・tame

**(a) 定義。** Bergh–Rydh p.9、Definition (3.1)：
> "Let π : X → S be a smooth morphism of algebraic stacks. (i) A family {D^i ↪ X}_{i∈I} of closed immersions is called a labeled simple normal crossings divisor on X over S provided that ∩_{j∈J} D^j is smooth of codimension |J| over S for every finite subset J ⊆ I. (ii) If, in addition, the indexing set I is endowed with a well-ordering, we say that {D^i ↪ X}_{i∈I} is an ordered simple normal crossings divisor on X over S."

p.9、Remark (3.3)："Note that we allow the divisors D^i to be empty or to have multiple connected components."

p.10、Definition (3.5)：
> "Let S be an algebraic stack. A standard pair (X, D) is a pair where X is an algebraic stack that is smooth and of finite presentation over S and D is an ordered simple normal crossings divisor on X relative S indexed by a finite set."

p.3："Our algebraic stacks will usually have finite inertia. … Furthermore, the stabilizers will usually be tame in the sense that they are finite linearly reductive group schemes." 同じ頁："we do not assume that our standard pairs are tame stacks as in [Ber17, Definition 2.1]"（tame は standard pair の定義に含まれず、Theorem B の仮定として別に置かれる）。

**(b) 照合（一語ずつ）。** S = Spec k、I = {1}、D^1 = E。
| 定義の文言 | Y での理由 |
|---|---|
| algebraic stack | U はスキーム、G_m は滑らかな群スキーム。商スタック [U/G_m] は代数的スタック |
| smooth … over S | (A4) より X∖{v} は k 上滑らか、よって U = (X∖{v}) × A¹ も滑らか。U → Y は滑らかな全射なので Y → Spec k は滑らか |
| of finite presentation over S | U は k 上有限型なので Y は準コンパクトで局所有限表示。対角射を U × U に引き戻すと G_m × U → U × U、(t,x) ↦ (x, t·x) で、これは有限型分離 k-スキームの間の射だから準コンパクトかつ分離的。よって Y は準分離的 |
| closed immersion D^1 ↪ X | E = [V(s)/G_m]、V(s) ⊂ U は G_m-安定な閉部分スキーム |
| J = ∅：∩ = X が smooth of codimension 0 | 上のとおり |
| J = {1}：D^1 が smooth of codimension 1 over S | V(s) = (X∖{v}) × {0} は (A4) より k 上滑らか。s は R[s] の非零因子なので余次元 1 |
| well-ordering、finite set | I = {1} |

D = ∅（I = ∅）と取っても standard pair である。このメモでは付記 4 のために D = {E} を使う。

**有限慣性。** (b) Y の慣性を U に引き戻すと、安定化群スキーム Stab = {(t,x) : t·x = x} ⊂ G_m × U（U は分離的なので閉）。U_i = {f_i ≠ 0} × A¹ は U を覆う（u ≠ v ならどれかの f_i(u) ≠ 0）。U_i の上では t·x = x から t^{d_i} f_i = f_i、f_i は可逆なので t^{d_i} = 1。よって Stab|_{U_i} は μ_{d_i} × U_i の閉部分スキームで、U_i 上有限。U → Y は滑らかな被覆なので I_Y → Y は有限。

**有限対角。** (a) Quek–Rydh 草稿 Prop 1.6.1(i)「Proj_X(R) has finite diagonal relative to X」（T032 メモに引用済み）。X はアフィンなので k 上でも有限。(b) 直接の計算も T032 メモ 3 節にある。

**tame な安定化群。** (b) 体 K ⊃ k 上の点の安定化群は μ_{d_i,K} の閉部分群スキーム。μ_{d_i} = D(Z/d_i)（対角化可能群）の閉部分群スキームは D(Z/d_i の商) = μ_r（proof-gaps 補題 1.1 は r = gcd{d_i : f_i(u) ≠ 0} と具体的に与える）。μ_r の表現は Z/r-次数付きベクトル空間で、不変部分は次数 0 の成分だから、不変部分を取る関手は完全。つまり μ_r は有限 linearly reductive。(a) 一般の形では AOV p.9、Proposition 2.10："Every locally well-split group scheme is linearly reductive."（対角化可能群は well-split、Def 2.9）。

以上で、Theorem B の仮定「S quasi-compact algebraic space」「(X, D) standard pair over S」「finite inertia」「tame stabilizers」はすべて満たされる。

## 3. ステップ 2：Theorem B が与えるもの

**(a)** Bergh–Rydh p.3、Theorem B：
> "Let S be a quasi-compact algebraic space and let (X, D) be a standard pair over S. Assume that X has finite inertia and tame stabilizers. Then there exists a smooth stacky blow-up sequence Π : (Y, E) = (X_n, D_n) → ··· → (X_0, D_0) = (X, D) such that the coarse space (Y_cs, E_cs) is a standard pair over S. Moreover, the stack Y admits a rigidification Y → Y_rig such that the canonical morphism Y_rig → Y_cs is an iterated root stack in E_cs. The construction is functorial with respect to arbitrary base change S′ → S and with respect to smooth morphisms X′ → X which are either stabilizer preserving or tame gerbes."

**(b) 読み方。** 記号の衝突を避けるため、以下では Theorem B の列を Y_n → … → Y_0 = Y、因子を D_n と書く。「(Y_n,cs, D_n,cs) is a standard pair over S」に Definition (3.5) を当てると、**Y_n,cs は S = Spec k 上 smooth かつ of finite presentation**。粗空間は代数空間なので、X~ := Y_n,cs は k 上滑らかな有限型の代数空間である。因子 D_n,cs は k 上相対的な単純正規交叉因子（各交わりが k 上滑らか）。
ここまでは代数空間版と同じ。「滑らか」は「k 上滑らか」の意味で、基底 S = Spec k に相対的な主張だから、k が完全である必要はない（5 節）。

Theorem B の証明は p.24（Theorem 7.1 の証明の第 1 段落、S = T がスキームの場合）：
> "First we apply the construction in Theorem 6.6 and obtain an ordinary blow-up sequence (X′, D′) → (X, D) with divisorial source. By Proposition 6.4 the rigidification (X′_rig, D′_rig) is divisorial with diagonalizable stabilizers. Hence we may apply Algorithm E from [Ber17] to (X′_rig, D′_rig) to achieve destackification, i.e., a stacky blow-up sequence with the desired properties."

(c) X′_rig の上の列を X′ の上の列に移す手順は、この証明には書かれていない。私は Theorem B を文面どおり引用するだけで、証明は確かめていない。

## 4. ステップ 3：X~ はスキームで、X 上射影的

### 4.1 Remark (1.3) が言っていること

**(a)** p.4、Remark (1.3) の全文：
> "(Projectivity) — A stacky blow-up is projective [Kre09] in the sense that it is a relative global quotient stack with a projective relative coarse space. To be precise, if Π : (Y, E) = (X_n, D_n) → ··· → (X_0, D_0) = (X, D) is a stacky blow-up sequence and E_1, E_2, …, E_n ⊆ Y are the exceptional divisors of Π, then the induced morphism Y → BG_m^n × X is representable and there are positive integers N_1 ≫ N_2 ≫ ··· ≫ N_n such that the line bundle O(N_1E_1 + N_2E_2 + ··· + N_nE_n) descends to a relatively ample line bundle on the relative coarse space Y_cs/X. It follows that Y_cs → X_cs is projective (if S is quasi-separated). In fact one can show that each morphism X_{i+1,cs} → X_{i,cs} is a blow-up."

**確かなこと。** この注意書きには証明も、証明への参照もない（[Kre09] は「projective」という語の意味の出典）。主張は 4 つ：(i) Y → BG_m^n × X が表現可能、(ii) O(ΣN_iE_i) が相対粗空間 Y_cs/X の相対的に豊富な直線束に降下する、(iii) よって Y_cs → X_cs は射影的（S が準分離的なら。S = Spec k は準分離的）、(iv) 各段の粗空間の射は blow-up。どれも「述べてある」だけである。
**(c)** [Kre09]（Kresch, On the geometry of Deligne–Mumford stacks, 2009）は著者サイトから取得できず未読。検索結果に出た要旨（二次情報）では、標数 0 の Deligne–Mumford スタックについて「(quasi-)projective」を論じる。p | r のとき Y は Deligne–Mumford でないので、[Kre09] の枠組みがそのまま当てはまるかは分からない。
したがって rationality-2026-12-09.md 2 節 (a′) の「原典に記載」は、「原典に証明なしで記載」と読むべきである。

### 4.2 補題 P（(b)、私の議論。Remark (1.3) の (iv) に当たる）

**設定。** 𝒴 は体 k 上有限型の代数的スタックで、対角射が有限、tame とする。π: 𝒴 → M を粗空間、M は**スキーム**と仮定する。Z ⊂ 𝒴 を閉部分スタック、I をそのイデアル層、A = ⊕_{d≥0} I^d、𝒴′ = Bl_Z 𝒴 = Proj_𝒴 A とする。

**補題 P。**
1. π_*A = ⊕_d π_*(I^d) は有限型の準連接次数付き O_M-代数で、次数 0 の部分は O_M、各 π_*(I^d) は O_M のイデアル。
2. 𝒴′ は有限対角・tame で、その粗空間はスキーム M′ := Proj_M(π_*A) である。
3. ある e ≥ 1 について M′ = Bl_J M、J = π_*(I^e) ⊂ O_M（連接イデアル）。特に M′ → M は射影的で、M∖π(Z) の上で同型。

**使う引用。**
- (a) AOV p.18、Theorem 3.2："The following conditions are equivalent. (a) 𝓜 is tame. (b) If k is an algebraically closed field with a morphism Spec k → S and ξ is an object of 𝓜(Spec k), then the automorphism group scheme Aut_k(ξ) → Spec k is linearly reductive. (c) There exists an fppf cover M′ → M, a linearly reductive group scheme G → M′ acting an a finite and finitely presented scheme U → M′, together with an isomorphism 𝓜 ×_M M′ ≃ [U/G] of algebraic stacks over M′. (d) Same as (c), but M′ → M is assumed to be étale and surjective." ここで群スキームは有限：p.2 "In this section 2 all group schemes will be flat, finite and finitely presented over an arbitrary scheme"、linearly reductive の定義（Def 2.4）はその 2 節にある。
- (a) AOV p.18（Cor 3.3 の証明）："Formation of moduli spaces commutes with flat base change; furthermore, if 𝓜 is an algebraic stack locally of finite presentation with finite diagonal, 𝓜 → M is a morphism into an algebraic space, and {M_i → M} is an fppf cover, then M is the moduli space of 𝓜 if and only if for each i the algebraic space M_i is the moduli space of M_i ×_M 𝓜."
- **(Q)**（古典的事実、**原典未読**）：アフィンスキーム Spec C_0 上の有限局所自由群スキーム G がアフィンスキーム Spec B に作用するとき、[Spec B/G] → Spec B^G は粗空間である。記憶している出典：SGA 3 Exp. V Thm 4.1、Keel–Mori、Conrad、Rydh [Ryd13]。番号は確かめていない。

**証明。**
*(0) 局所化。* Theorem 3.2 (a)⇒(d) により、アフィンスキームの直和からのエタール全射 M_1 → M があって、各成分 Spec C_0 の上で 𝒴 ×_M Spec C_0 ≅ [Spec C/G]、G = Spec H は C_0 上有限局所自由で linearly reductive、C は C_0 上有限、C^G = C_0（最後の等式は AOV p.18 "Then the group scheme G acts on the A-algebra B, and A = B^G"）。M は k 上有限型なので C_0 はネーター環。Z は G-安定なイデアル I ⊂ C に対応し、A = ⊕ I^d は余作用 ρ: A → A ⊗_{C_0} H が次数を保つ次数付き C-代数。blow-up、π_*、Proj、粗空間の形成はどれも M 上の平坦な基底変換と交換するので、(π_*A)|_{Spec C_0} = A^G、𝒴′ ×_M Spec C_0 = [Proj A/G]。

*(1) 整性。* B を C_0-代数、ρ: B → B ⊗ H を余作用、ι(b) = b ⊗ 1 とする。V = Spec B、σ, p: G × V → V を作用と射影とする（ρ = σ^*、ι = p^*）。p は有限局所自由（階数 n は Spec C_0 上局所定数。定数の部分ごとに考える）。b ∈ B に対し、ι で B-加群と見た B ⊗ H の上の「ρ(b) を掛ける写像」の特性多項式を χ_b(T) = T^n + c_1T^{n−1} + … + c_n ∈ B[T] とする。
 - Cayley–Hamilton より B ⊗ H の中で χ_b(ρ(b)) = 0（係数は ι で送る）。余単位 ε による B-代数の射 e = id ⊗ ε: B ⊗ H → B は e∘ι = id、e∘ρ = id を満たすので、e を当てて **χ_b(b) = 0**。
 - 係数は不変：特性多項式は基底変換と交換する。p を σ で基底変換すると G × G × V → G × V、(g,h,x) ↦ (h,x) で、関数は (g,h,x) ↦ b(gh·x)。p を p で基底変換すると同じ射で、関数は (g,h,x) ↦ b(g·x)。G × V 上の自己同型 τ(g,h,x) = (gh,h,x) は後者の関数を前者に移す。特性多項式は底の上の代数の自己同型で変わらないので σ^*χ_b = p^*χ_b、つまり ρ(c_i) = ι(c_i)、**c_i ∈ B^G**。
 よって B は B^G 上整。

*(2) 不変元で Proj を覆える。* (1) を B = A に使う。ρ と ι は次数を保つので A^G は次数付き部分環。a ∈ A_d（d > 0）について χ_a(a) = 0 の次数 nd の成分を取ると a^n + Σ_i (c_i)_{id} a^{n−i} = 0、ここで (c_i)_{id} ∈ A^G は次数 id > 0 の斉次元。よって a^n ∈ A^G_+ · A。したがって V(A^G_+ A) = V(A_+)、**Proj A = ∪ D_+(f)（f は A^G の正次数の斉次元）**。

*(3) 有限生成。* C は C_0 上有限、I は有限生成なので A は有限生成 C_0-代数。A は A^G 上整（(1)）かつ有限生成だから A^G 上有限。C_0 はネーターなので、Artin–Tate の補題（Atiyah–Macdonald Prop 7.8）より A^G は有限生成 C_0-代数。これで主張 1（有限型はエタール局所的に確かめられる。π_*(I^d) ⊂ π_*O_𝒴 = O_M は π_* の左完全性と粗空間の性質）。

*(4) 粗空間の同定。* 次数付き代数の射 π^*π_*A → A が有理写像 𝒴′ = Proj_𝒴 A ⇢ Proj_𝒴(π^*π_*A) = 𝒴 ×_M M′ → M′ を与える。定義されない場所は局所的に V(A^G_+ A)∖V(A_+) に当たり、(2) より空。よって射 q: 𝒴′ → M′ がある。Spec C_0 の上で M′ = Proj A^G、f ∈ A^G_e（e > 0）について q⁻¹(D_+(f)) = [Spec A_(f)/G]、D_+(f) = Spec (A^G)_(f) = Spec (A_(f))^G（不変部分は、不変元 f による局所化とも、次数 0 部分を取る操作とも交換する：A^G = ker(ρ − ι) で、どちらの操作も完全）。(Q) より [Spec A_(f)/G] → Spec (A_(f))^G は粗空間。
𝒴′ → 𝒴 は表現可能で分離的だから、𝒴′ の対角射は「閉埋め込み 𝒴′ → 𝒴′ ×_𝒴 𝒴′」と「Δ_𝒴 の基底変換」の合成で有限。そこで上の AOV p.18 の fppf 局所判定（被覆は M′ ×_M M_1 の開集合 D_+(f) たち）により、**M′ は 𝒴′ の粗空間**。
tame であること：[Spec A_(f)/G] は、G が linearly reductive、Spec A_(f) が Spec (A_(f))^G 上有限（整かつ有限型）なので Theorem 3.2 の (c) の形をしており、(c)⇒(a)。これで主張 2。M がスキームなら Proj_M(π_*A) はスキームである（スキーム上の準連接次数付き代数の Proj）。

*(5) blow-up であること。* M はネーターで準コンパクトなので、ある e について Veronese 部分代数 ⊕_n π_*(I^{en}) は次数 1 の部分 J = π_*(I^e) で生成される（アフィン開集合ごとの e の公倍数を取る。e で成り立てば e の倍数でも成り立つ）。このとき π_*(I^{en}) = J^n、M′ = Proj ⊕ J^n = Bl_J M。Z の外では I = O なので J = O で同型。□

**根スタックの段。** (a) Bergh–Rydh p.11："Note that the morphism X̃ → X is a coarsening"（root stack X̃ → X について）。p.8："A morphism f : X → Y is called a coarsening morphism if f is a universal homeomorphism with finite diagonal such that f_*O_X = O_Y. … Rigidifications X → X′ with finite inertia and coarse space maps X → X_cs/S are examples of coarsenings [Ryd13, Theorem 6.12]." p.9："In particular, X → S is a coarsening morphism if and only if X_cs/S = S."
(b) coarsening の合成は coarsening（普遍同相と f_*O = O は合成で保たれる。合成 g∘f の対角射は Δ_f と Δ_g の基底変換の合成で有限）。よって根スタック 𝒴′ → 𝒴 と粗空間 𝒴 → M の合成は代数空間 M への coarsening で、p.9 の文から 𝒴′_cs/M = M。𝒴′_cs → M は代数空間の射で表現可能だから、相対粗空間の普遍性により 𝒴′_cs = M。**根スタックは粗空間を変えない。** 𝒴′ の対角射は有限（coarsening の定義と Δ_𝒴 の有限性）。
(a) 根スタックの後も tame であること：Bergh v1 p.6 "The transform of a stack–divisor pair satisfying the standard assumptions along a smooth stacky blow-up again satisfies the standard assumptions."（Bergh の standard pair は Def 2.1 (1) で tame を含む。Bergh の基底はスキーム S で、安定化群が対角化可能という仮定はこの文には付いていない。）

### 4.3 組み立て

**(i) Y の粗空間は X′。** (c 寄り) proof-gaps 命題 2.1（未レビュー）。Quek–Rydh 草稿 Prop 1.6.1(iii)「The coarse space … is the usual Proj_X(R)」と推論 A（T032 メモ）でも同じ。

**(ii) X′ → X は射影的。** (b) ⊕_{n≥0} R_{≥n} t^n は R-代数として f_i t^j（1 ≤ i ≤ m、0 ≤ j ≤ d_i）で生成される。理由：R_{≥n} は k 上、次数 Σ a_i d_i ≥ n の単項式 f^a = Π f_i^{a_i} で張られる。f^a t^n（n ≤ Σ a_i d_i）は、Σ a_i 個の因子 f_i のそれぞれに 0 ≤ j ≤ d_i を割り振って和を n にできるので、f_i t^j たちの積である。よって X′ は有限生成次数付き R-代数（次数 0 は R）の Proj で、Veronese を取れば X′ = Bl_{R_{≥e}} X（R_{≥e}^n = R_{≥ne} となる e）。R_{≥e} の根基は R_+ なので、**X′ → X は v に台を持つイデアルでの blow-up**：射影的、X∖{v} の上で同型、X′ は整。X はアフィンなので X′ は k 上準射影的なスキーム。

**(iii) 帰納法。** 主張：各 i について Y_i は k 上有限型・有限対角・tame で、M_i := Y_i,cs はネーターなスキーム、M_{i+1} → M_i は連接イデアルでの blow-up か同型。
i = 0 は 2 節と (i)(ii)。Y_{i+1} → Y_i が滑らかな中心 Z_i での blow-up なら補題 P（M_{i+1} = Bl_J M_i）。root stack なら M_{i+1} = M_i（4.2 の後半）。
よって **X~ = M_n はスキーム**で、X~ → X′ → X はネータースキームの連接イデアルでの blow-up の有限回の合成。X はアフィンだから、射影的な射の合成として X~ → X は射影的（EGA II 5.5.5 (ii)。**記憶による引用、未読**）。したがって X~ は k 上準射影的。

**注意（「射影的 ⇒ スキーム」について）。** ここでは「代数空間 X~ がスキーム X′ 上射影的だからスキーム」という推論は使っていない。各段でスキーム Proj_{M_i}(π_*A) を作り、それが粗空間であることを示している（粗空間は一意）。

## 5. ステップ 4：X∖{v} の上で同型、双有理

**主張。** 列 Π の各中心は Y° の上で空。よって Y_n ×_Y Y° → Y° は同型。

**(a) 関手性の定義。** Bergh–Rydh p.11："Two such sequences are considered the same if they only differ by insertion or deletion of stacky blow-ups with empty centers." p.12："We say that the construction is functorial with respect to a smooth morphism X′ → X if the blow-up sequence obtained by applying the construction to (X′, D′) equals the base change of Π along X′ → X." p.7："We say that X → Y is stabilizer preserving or inert over S if I_X/S → f^*I_Y/S is an isomorphism." 基底変換した組は p.10："we may base change along a smooth morphism X′ → X and obtain a standard pair (X′, D′) over S with D′ = {D^i_{X′} ↪ X′}_{i∈I}"。

**(b) 議論（Theorem B の関手性だけを使う）。**
1. P_0 := (Spec k, {∅})（I = {1}、D^1 = ∅）は Spec k 上の standard pair（空集合は任意の余次元で滑らか。Remark (3.3) が空の成分を許す）。有限慣性・tame は自明。
2. g: Y° → Spec k は滑らか（Y° ≅ X∖{v}、proof-gaps 3 節、(A4)）。Y° は代数空間なので I_{Y°/k} は自明、Spec k も同じ。よって g は stabilizer preserving。g による P_0 の基底変換は (Y°, {∅})。
3. j: Y° → Y は開埋め込みなので滑らか。I_{Y°} = I_Y ×_Y Y° なので stabilizer preserving（Bergh v1 p.7 も "monomorphisms between stacks are stabiliser preserving"）。j による (Y, {E}) の基底変換は (Y°, {E ∩ Y°}) = (Y°, {∅})。添字集合も同じ。
4. 関手性（Theorem B）を 2 回使う：(Y°, {∅}) に対する列 = j^*Π(Y, {E}) = g^*Π(P_0)（空の中心の出し入れを除いて）。
5. **Π(P_0) の中心はすべて空。** Theorem 7.1 の証明（3 節に引用）によれば、列は「Theorem 6.6 の列」の後に「[Ber17] の Algorithm E の列」を続けたもの。
   - 前半：(a) p.23、Theorem (6.6) "Assume that X has relative dimension ≤ d over S … Then there exists a smooth ordinary blow-up sequence Π : (X_n, D_n) → ··· → (X_0, D_0) = (X, D) with n ≤ d"。Spec k は Spec k 上相対次元 0 なので n = 0。
   - 後半：(a) Bergh v1 p.6、Definition 2.2 "We require each Z_i to have positive codimension in X_i at each of its points." Spec k の閉部分スタックで各点の余次元が正のものは空。root stack の中心は因子の成分（p.6 "We will only consider root stacks with roots taken of components of E"）で、成分は最初の ∅ と、空の中心の例外因子だけなので、すべて空。同じ頁："the algorithms used in the constructions mentioned in the main theorems will never produce blow-up sequences containing empty blow-ups"。別の読み方でも同じ：Algorithm E の E1（p.33）"Let Z_i be the locus in X_i where the realisation of this invariant obtains its maximum. If Z_i = X_i the algorithm terminates." 1 点の空間では Z_0 = X_0。
6. 4 と 5 から、j^*Π(Y, {E}) の中心はすべて空。つまり各 blow-up の中心 Z_i は Y° の逆像と交わらず、Y_n ×_Y Y° = Y°。□

**独立な第 2 の経路（前半は引用、後半は T032）。**
- 前半（divisorialification）：(a) p.23、Remark (6.7) "Assume that V ⊂ X is an open substack that has flat inertia relative to S. Then the divisorial index vanishes at V, so Π is an isomorphism over V." Remark (6.8) "In the particular case when S is an algebraic space and V ⊂ X is an open dense substack that is an algebraic space, then Π is an isomorphism over V by the previous remark." V = Y° に当てはまる。
- 後半（Algorithm E）：bergh-isomorphism-T032-2026-12-09.md の推論 B（安定化群が自明な点では不変量がすべて最小値なので中心にならない）。未レビュー。
Bergh–Rydh は Theorem B・Theorem 7.1 の全体については「V の上で同型」を述べていない。Bergh v1 p.8 は "if we take the morphism X′ → X to be a smooth atlas, we expect the destackification of X′ to be trivial" と書く（期待として。定理ではない）。

**粗空間に移す。** (a) p.7 "the formation of coarse spaces respects flat base change"。(b) ρ⁻¹(X∖{v}) = Y° で、X′ の中の Y° の像は開集合 X′∖(v の逆像) ≅ X∖{v}（4.3 (ii)）。この開集合の X~ での逆像は Y_n ×_Y Y° = Y° の粗空間で、Y° は代数空間だから Y° 自身。よって **π: X~ → X は X∖{v} の上で同型**。

**双有理・整。** (b) Y は既約（R[s] は整域）。blow-up の中心は Y° の逆像（空でない開集合）と交わらないので真の閉部分スタックで、既約かつ被約なスタックのそのような blow-up は既約（局所的に Rees 代数が整域）。root stack は普遍同相（coarsening の定義）なので既約性を保つ。粗空間への射は同相。よって X~ は既約、k 上滑らかなので被約、つまり整。X∖{v} の逆像は空でない開集合だから稠密で、π は双有理。

**付記 4（(b)）。** blow-up の中心はすべて E の逆像の上にあり、root stack は新しい因子を作らない。よって D_n の台は「E の強変換 ∪ 例外因子」= E の逆像の台。粗空間では D_n,cs の台 = π⁻¹(v) の台で、Theorem B より D_n,cs は k 上相対的な単純正規交叉因子。

## 6. ステップ 5：完全でない体、「滑らか」と「正則」

- (b) 定理 S の仮定は「X∖{v} が **k 上滑らか**」で、結論も「X~ が k 上滑らか」。Theorem B は任意の基底 S の上の相対的な主張（p.2 "it holds in positive characteristic and in the relative setting"）なので、S = Spec k で k が完全でなくても、議論のどこも変わらない。k 上滑らかなら正則で、体の拡大の後も滑らか。
- (a)+(b) 体の拡大との両立：Theorem B は "functorial with respect to arbitrary base change S′ → S"。tame スタックの粗空間は任意の基底変換と交換する（AOV p.18、Cor 3.3 (a)："If M′ → M is a morphism of algebraic spaces, then the moduli space of M′ ×_M 𝓜 is M′."）。よって k′/k について X~ ×_k k′ は、R ⊗_k k′ に同じ構成をしたものになる（R ⊗ k′ が整域でなくても構成はできる。定理 S の「整・双有理」は R ⊗ k′ が整域のときだけ）。
- **(c) 言えないこと。** 仮定を「X∖{v} が正則」に弱めた版（k が完全でなく、X∖{v} が正則だが k 上滑らかでない場合）。このとき Y は k 上滑らかでなく、(Y, {E}) は Definition (3.5) の standard pair にならないので、Theorem B は使えない。docs/MATH.md 5 節の未解決点のまま。k が完全なら正則 = 滑らかなので問題は起きない。
- 参考：(a) Bergh–Rydh 自身、完全でない体を扱うときは完全閉包に移っている（p.6、Theorem G の証明 "For general k, we first find an alteration of X ×_k Spec k^perf red with the desired properties."）。Theorem E（tame な商特異点の解消、p.5）は "Let k be a perfect field" と仮定する。定理 S は Theorem E を使わず Theorem B を直接使うので、この仮定は要らない。

## 7. 言えること・言えないこと

**言えること**
- (Y, {E}) は Definition (3.1)・(3.5) の文言を一語ずつ満たす（2 節）。arXiv には v1 しかない。
- Theorem B の結論「(Y_cs, E_cs) is a standard pair over S」は、Definition (3.5) により「粗空間が S 上 smooth かつ of finite presentation」を含む。
- 補題 P と 4.3 により、X~ はスキームで X 上射影的（紙の議論）。Remark (1.3) は使っていない。
- 「X∖{v} の上で同型」は、Theorem B の関手性と Theorem 6.6 の「n ≤ d」、Bergh Def 2.2 の「positive codimension」から従う（紙の議論）。Algorithm E の不変量の順序の問題（T032）には触れずに済む。
- 完全体の仮定は要らない。p | r でも要らない仮定はない。

**言えないこと（残る穴）**
1. Theorem B の証明そのもの。4 節（チャート）、5 節（codimension of stackiness）、付録 A・B、Prop 6.4・6.5 の証明、[Ber17] の Algorithm A〜E の正しさは追っていない。Bergh–Rydh は arXiv のプレプリント（v1）で、査読済みの掲載版があるかは確かめていない。
2. Theorem 7.1 の証明は、X′_rig の上の Algorithm E の列を X′ に移す手順を書いていない（3 節）。
3. Remark (1.3) には証明がない。[Kre09] は未読。補題 P は私の議論で、未レビュー。
4. 補題 P は古典的事実 (Q)（有限群スキームの商が粗空間）と Artin–Tate の補題、4.3 は EGA II 5.5.5 (ii) を、原典を見ずに使っている。
5. AOV は arXiv v1 を読んだ。雑誌版（Ann. Inst. Fourier 58 (2008)）と番号・文面を照合していない。Bergh–Rydh が引くのは [Ber17]（Compositio 雑誌版）で、私が読んだのは arXiv v1。Def 2.2 の「positive codimension」の条項が雑誌版にもあるかは未確認（Bergh–Rydh が引く番号 Def 2.1、Thm 1.2、Def 7.6、Algorithm C・E は v1 の番号と合っている）。
6. Y の粗空間が X′ であること（proof-gaps 命題 2.1）は未レビューの紙の議論。
7. 「正則」版（完全でない k）は未解決（6 節）。
8. π が「X の 1 つのイデアルでの blow-up」であること、X~ の極小性、G_m-同変性は主張していない。
9. dim R = 0（R = k）は除いた。このとき X = Spec k は既に滑らかで、X~ = X と取ればよい（構成 X′ = Proj k は空になるので、証明は当てはまらない）。
10. このメモ全体が未レビューである。

## 8. 未読の一覧

- Kresch, On the geometry of Deligne–Mumford stacks（[Kre09]）。取得できなかった。
- Kresch, Destackification with restricted root operations（[Kre18]、Remark (1.1)）。
- Bergh の雑誌版（Compositio 153 (2017)）。Bergh v1 の p.9–32（3〜7 節の本体、Algorithm A〜D）、付録 A。
- Bergh–Rydh の p.13–21（5 節の本体）、p.25–35（8 節、付録 A・B）。Theorem 4.1 は文面と証明を読んだが確かめてはいない。
- Rydh [Ryd13]（Existence and properties of geometric quotients）、[Ryd15]、Keel–Mori [KM97]、Conrad、SGA 3 Exp. V、EGA II、Atiyah–Macdonald（記憶で引用）。
- AOV の 2 節の証明、Prop 3.6 の証明、付録。AOV の雑誌版。
- Quek–Rydh 草稿（今回は読み直していない。T032 メモの引用に頼った）。Cadman [Cad07]（root stack）。
- Harper [Har17]、Bergh [Ber18]（Theorem 7.1 の証明の後半が引くが、S = T がスキームの場合には不要）。

## 9. 根拠の場所

- Bergh–Rydh v1：Theorem B p.3、Remark (1.3) p.4、2.1・2.2 節 p.7、2.5 節 p.8–9、Def (3.1)・Remark (3.3) p.9、Def (3.5)・3.1 節 p.10、3.5・3.6 節 p.11–12、Prop (6.5) p.22、Theorem (6.6)・Remark (6.7)・(6.8) p.23、Theorem (7.1) と証明 p.24。
- Bergh v1：Def 2.1 p.5、2.2 節・Def 2.2・Def 2.3 p.6、Def 2.4 p.7、2.5 節 p.8、Algorithm E p.33、Prop 8.3 p.35、証明の締め p.36。
- AOV v1：p.2、Def 2.4 p.6、Prop 2.7 p.8、Def 2.9・Prop 2.10 p.9、Def 3.1・Thm 3.2・Cor 3.3 p.18–19、Prop 3.6 p.20。
- PDF とテキストの作業コピー（再起動で消える）：/private/tmp/claude-501/s/504680147326/scratchpad/br/br.pdf、/private/tmp/claude-501/s/504680147326/scratchpad/bergh/bergh.pdf、/private/tmp/claude-501/s/504680147326/scratchpad/aov/aov.pdf。
