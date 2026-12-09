# 命題M の証明の穴埋めと拡張（2026-12-06）

> 作業メモ。AI アシスタント（Claude）が書いた紙の上の議論で、第三者のレビューも Lean による検証も受けていない。
> 全文は Claude 上の文書「命題M の証明の穴を埋める（敵対的チェック付き）」
> <https://claude.ai/artifact/KS18dqXor5JbXZWU6QcN9N> にあり、これはその要約版である。
> Bergh と Bergh–Rydh の文面は要約型の取得ツール経由で確認しただけなので、PDF での目視確認が必要（TASKS.md の T009）。

## 0. 状態の一覧

| 項目 | 状態 |
|---|---|
| 安定化群が μ_r、慣性が有限（一般の R） | 埋まった（1 節） |
| Y → X の固有性（旧 step 4） | 埋まった。トーリック判定法は不要になった（2 節） |
| 双有理性 | 埋まった（3 節） |
| X∖{v} 上で同型 | 議論はある。Bergh の Algorithm E の目視確認が残る（4 節） |
| 半擬斉次への拡張 M′ | 紙の証明のみ（5 節） |
| 有理性の判定、GR 消滅 | スケッチのみ（6・7 節） |
| 退化した f でのルート1 | 証明なし。命題M には不要 |

## 記号

k は任意の体。R は有限生成 N-次数付き k-整域、R_0 = k、X = Spec R、v = V(R_+)、dim X ≥ 1。
f_1,…,f_m は R の斉次生成元、deg f_i = d_i > 0。(A4)：X∖{v} は k 上滑らか。
U = (X∖{v}) × A¹、G_m の作用は t·(u,s) = (t·u, t⁻¹s)。Y = [U/G_m]、E = V(s)、Y° = {s ≠ 0}、ρ: Y → X は (u,s) ↦ s·u。

外延 Rees 代数 B = R[s]、wt(r s^a) = deg r − a。すると B_n ≅ R_{≥max(n,0)}、B_0 ≅ R、V(B_+) = {v} × A¹、
U = Spec B ∖ V(B_+)。

## 1. 安定化群と有限慣性

**補題 1.1。** 体 K ⊃ k 上の点 (u,s) の安定化群スキームは、s ≠ 0 なら自明、s = 0 なら μ_r、r = gcd{d_i : f_i(u) ≠ 0}。

証明。t は f_i の値を t^{d_i} 倍、s を t⁻¹ 倍する。u ≠ v なので f_i(u) ≠ 0 となる i がある。
Z[t] で (t^a − 1, t^b − 1) = (t^{gcd(a,b)} − 1) なので μ_a ∩ μ_b = μ_gcd。□

**補題 1.2。** U_i = {f_i ≠ 0} × A¹ は G_m-安定な開被覆で、U_i 上の慣性は μ_{d_i} × U_i の閉部分スキーム。よって慣性は有限。□

**系。** Y は k 上滑らか、有限表示、tame、幾何的安定化群は対角化可能。well-formed（重みの gcd = 1）は使っていない。

## 2. 固有性

**命題 2.1。** Y^cs ≅ Proj_R B_{≥0} = Proj_R ⊕_{n≥0} R_{≥n}。ρ は Y → Y^cs → X と分解し、固有である。

証明。(1) 正次数の斉次元 b について [D(b)/G_m] の良いモジュライ空間は Spec (B_b)_0（G_m は linearly reductive）。
(2) D(b) は U を、Spec (B_b)_0 = D_+(b) は Proj B_{≥0} を覆い、貼り合う。
(3) 有限慣性の tame スタックでは Keel–Mori の粗空間が良いモジュライ空間でもあり（AOV）、普遍性から Y^cs ≅ Proj B_{≥0}。
(4) B_{≥0} ≅ (B[z])^{G_m}（wt z = −1）は R 上有限生成なので、Proj は X 上射影的。
(5) Y → Y^cs は固有。合成も固有。□

出典番号（Alper、AOV、Keel–Mori、EGA II）は未確認。

## 3. X∖{v} 上の同型と双有理性

ρ⁻¹(X∖{v}) = Y°。(u,s) ↦ (s·u, s) は (X∖{v}) × G_m の自己同型で、作用を第2成分だけの作用に移す。
よって Y° ≅ X∖{v}、これは ρ である。Y は既約なので Y° は稠密、ρ は双有理。
Bergh Def 2.2 は各中心に正の余次元を要求するので、destackification の各ステップも双有理。

## 4. Destackification と X∖{v} 上の同型

Bergh Thm 1.2（arXiv:1409.5713）の仮定：基底 Spec k、Y は tame・滑らか・有限表示、境界は空または E、安定化群は対角化可能。すべて 1 節から従う。
結論：Y_m^cs は k 上滑らか。X~ = Y_m^cs → X は固有双有理。**ここまでで命題M の「固有双有理」版は証明される。**

**(Y, {E}) は最初から divisorial。** E の指標は −1 mod r で Z/r 全体を生成するので、Def 7.6 の divisorial 指数は 0。

**X∖{v} 上で同型であること。** 開埋め込み Y° → Y は滑らかで安定化群を保つ。関手性から、Y° 上への引き戻しは (Y°, ∅) の標準的な列に一致する。
Y° は自明安定化群・境界なしなので、Algorithm E の不変量は定数で、E1 の停止規則（最大軌跡が全体に一致したら停止）により列は空。
Bergh–Rydh（arXiv:1905.00872）Remark 6.7・6.8 が divisorial 化について同じことを明言している。

**未確認。** Algorithm E の E3・E4 の中心と不変量の集約順は読んでいない。Thm 1.2 自体にはこの主張は書かれていない。

**リポジトリ側の欠陥。** `existence-audit.md` の S6 は「滑らかな空間の解消列は空列」から中心が X∖{v} を避けると結論し「判定：確実」としているが、
その一文は Cor 1.3 にも Thm 1.2 にもない。また Cor 1.3 の「任意の滑らかな射に関する関手性」は、同論文 2.5 節の記述と緊張がある。Thm 1.2 を Y に直接当てるほうが安全。

## 5. 半擬斉次への拡張（命題 M′）

**設定。** f = f_d + h ∈ k[x_1,…,x_n]。f_d は w-斉次で次数 d、h の各単項式の w-次数は d より大きい。f_d は (A4) を満たす。X = V(f)。

**命題 M′。** 原点の開近傍 W ⊂ X と、滑らかな代数空間からの固有双有理射 W~ → W が存在する。X∖{0} が滑らかなら W = X。標数に条件はない。

証明。𝔹 = [((A^n∖0) × A¹)/G_m] は R = k[x] の場合の Y で、β: 𝔹 → A^n は固有。
f(s^w u) = s^d F(u,s)、F(u,s) = f_d(u) + Σ_{e>d} s^{e−d} h_e(u)。Y~ = [V(F)/G_m] は強変換（V(F) ∩ {s=0} の次元が 1 小さいため）。
s = 0 上の点では ∂F/∂u_i = ∂f_d/∂u_i(u) で、(A4) からどれかが 0 でない。よって Y~ は E に沿って滑らか。
非滑らかな点の集合 S は閉で E と交わらず、β(S) は原点を含まない閉集合。W = X∖β(S)。
Y~_W は tame・対角化可能・滑らかで、W 上固有、W∖{0} 上同型。Bergh を当てる。□

注意：(A4) は f ではなく主部 f_d に課す（x² + y³ に重み (1,1) では主部 x² が孤立特異点でなく失敗する）。
Włodarczyk（arXiv:2203.03090）Thm 4.2.2 と同じ型と思われるが、対応は未確認（T011）。

## 6. 有理性の判定（スケッチ、未検証）

**予想。** (A4) のもとで、X が有理特異点 ⇔ H^i(Proj R, O(n)) = 0（i > 0、n ≥ 0）。超曲面なら ⇔ d < Σ w_i。標数によらない。

筋：(a) 滑らかな中心での blow-up と根スタックは Rπ_*O を変えない。(b) tame スタックの粗空間への押し出しは完全で π_*O = O。
(c) よって Rπ_*O_{X~} は重み付き blow-up Proj ⊕ R_{≥n} で計算できる。(d) これは Proj R 上アフィンなので H^i = ⊕_{n≥0} H^i(Proj R, O(n))。
(e) 超曲面では R が Cohen–Macaulay なので中間は消え、最高次は a-不変量 d − Σ w_i で決まる。

標数 0 では Flenner、渡辺敬一の結果と同じ条件。正標数で既知かどうかは未確認（T016）。
F-有理性とは異なる：E_8（z² + x³ + y⁵）は標数 2, 3, 5 でも有理二重点だが F-有理ではない。
弱点：Proj R をスタックと見るか粗空間と見るかで O(n) の意味がずれる（切り捨て）。

## 7. Grauert–Riemenschneider 消滅（スケッチ、未検証）

**予想。** R^iπ_*ω_{X~} = 0（i > 0）⇔ H^i(Proj R, ω(n)) = 0（i > 0、n ≥ 1）、つまり Proj R 上の小平型消滅。
R が Cohen–Macaulay（超曲面、完全交叉）なら自動的に成り立ち、「有理」の 2 つの定義は一致する。

筋は 6 節と同じで、ω について行う。最初に確かめるべき点：p が r を割るとき、滑らかな U への μ_r 作用について
ω_{U/μ_r} = (π_*ω_U)^{μ_r} が成り立つか（T017）。
正標数での GR の古典的反例が小平消滅の反例の上の錐であることと整合する。

## 関連タスク

lean/TASKS.md の T009（Algorithm E の確認）、T010〜T013（拡張）、T014〜T019（有理性と GR）。

## 8. 非孤立特異点への拡張（見立て、未検証）

頂点の外にも特異点があると、重み付き blow-up 後のスタック Y は滑らかでない。残る特異点は Proj R（次元が 1 低い）の特異点に直線を掛けた形で、
問題は「Proj R を μ_r 作用込みで解消する」ことに帰着する。これは次元が 1 下がった一般の解消問題で、正標数では難所がそのまま戻る。

扱えそうな場合：
- 特異点集合が固定点集合 V(R_+) に収まる場合（R_0 が体でない版、T013）。
- 特異点集合が滑らかで、横断方向がどこでも同じ擬斉次孤立特異点である場合（滑らかな中心に沿う重み付き blow-up）。
- Proj R の特異点が孤立で、それ自身が擬斉次である場合（次元についての帰納法）。
- 孤立特異点どうしの積（解消の積）。
- Newton 非退化の場合（孤立性は不要。Aroca–Gómez-Morales–Mourtada Thm 1.3、完全体上。ルート1が主役になる。T023）。

一般の枠組みは「滑らかな中心に沿う重み付き blow-up を不変量が下がるように繰り返す」方法（標数 0 では Abramovich–Temkin–Włodarczyk）で、
命題M はその「中心が 1 点で 1 回で終わる」場合に当たる。正標数でこの不変量がうまく働くクラスを特定することが、非孤立への拡張の実質的な問いになる。

## 9. 正標数で座標変換でも消えない退化（見立て、未検証）

Newton 非退化性は座標に依存する。許す変換を 3 段階に分ける：(1) 与えられた座標、(2) 重みを保つ座標変換（有限次元の群。F_p 上では有限なので全数探索できる）、
(3) 重みを変える変換・非斉次な変換（探索では扱いにくい）。主張は (2) の範囲に限るのが堅実。

重みがすべて等しい場合は、一般の線形変換で非退化にできるはず（座標部分空間による切り口が一般の線形切断になり、Bertini）。小さい有限体では一般の変換が存在しないことがある。

正標数に特有の原因：
- p 乗がまとまる：x^{ap} + y^{bp} = (x^a + y^b)^p。a, b ≥ 2 なら x^a + y^b を座標にする変換は存在しない。
- p 乗完成ができない：z^p + z·g + h で中間項を消せない（標数 2 の平方完成の失敗）。
- p が指数を割る項はヤコビ判定に寄与しない。p が d や重みを割る場合に起きやすい。

探索は T020〜T022。目標は「ルート1が失敗し、ルート2だけが通る」実例（existence-audit.md の 5 節 4 項）。

## 10. 位置づけ

命題M は Bergh の定理と重み付き blow-up を組み合わせた系で、新しい定理ではない（README のとおり）。
中身があるのは、p が重み・次数を割る場合でも安定化群が G_m の部分群 μ_r になり tame で済むという観察、Bergh のアルゴリズムの実装、検証済みの例、
そして何が確認済みで何が未確認かの記録である。研究として自明でない方向は、ステップ A2 の選び方と停止性、退化ケースでのトーリック経路の成否（9 節）、
有理性・GR の判定（6・7 節）、非孤立への拡張（8 節）。

## 11. フィルトレーション版（命題 M″）と文献（2026-12-06 追記）

### 11.1 命題 M″（紙の議論、未レビュー）

M と M′ は次の形に統一できる。超曲面も、G_m 作用も仮定しない。

**設定。** X は体 k 上有限型のスキーム、x ∈ X は k-有理点、A = O_{X,x}、m はその極大イデアル。
A のイデアルの減少列 A = F_0 ⊇ F_1 ⊇ F_2 ⊇ … で、F_i F_j ⊆ F_{i+j}、各 F_n（n ≥ 1）は m-準素、Rees 代数 ⊕_{n≥0} F_n が A 上有限生成なものを取る。
G = gr_F A = ⊕ F_n/F_{n+1} は G_0 = k の有限生成 N-次数付き k-代数である。

**命題 M″。** Spec G から頂点を除いたものが k 上滑らかなら、x の開近傍 W ⊂ X と、滑らかな代数空間からの固有双有理射 W~ → W で W∖{x} 上同型なもの
（最後の点は 4 節と同じ未確認点つき）が存在する。標数に条件はない。

証明の筋。拡張 Rees 代数 B = ⊕_{n∈Z} F_n s^{−n} ⊂ A[s, s^{−1}]（n ≤ 0 では F_n = A）を取る。s は B の非零因子で、B/sB = G、B[s^{−1}] = A[s, s^{−1}]。
B_+ を正次数の元が生成するイデアル、U = Spec B ∖ V(B_+)、Y = [U/G_m] とする。
(1) U → A¹_s は平坦で、s = 0 のファイバーは Spec G ∖ {頂点}、仮定より k 上滑らか。よって U は s = 0 の各点で k 上滑らか。
(2) U の非滑らかな点の集合は閉かつ G_m-安定で s = 0 と交わらない。Y → Spec A は固有（2 節：Y^cs = Proj ⊕ F_n、Quek–Rydh の意味の重み付き blow-up）なので、
その像は x を含まない閉集合。A は局所環なので像は空、つまり U は滑らか（X 上では x の近傍 W に広げる）。
(3) s ≠ 0 では作用は自由。s = 0 では G の斉次生成元について補題 1.1・1.2 がそのまま使え、安定化群は μ_r、慣性は有限。
(4) F_n が m-準素なので、x の外では F_n = O で Y → X は同型。Bergh Thm 1.2 を当てる。□

M は「次数付き環 R の次数によるフィルトレーション」、M′ は「k[x]/(f) の重みフィルトレーション」（このとき G = k[x]/(f_d)）の場合である。
注意：G が整域・被約であることは仮定していないが、頂点の外で滑らかなので頂点の外では被約。A が x の外で特異なら (2) により仮定は満たされない
（つまり仮定から孤立特異点であることが従う）。

Włodarczyk の「almost homogeneous」の定理と同じ内容である可能性が高い（T011 で確認）。

### 11.2 文献（要旨と抜粋を読んだだけ。本文での確認は T024・T025）

- **Teissier**, Overweight deformations of affine toric varieties and local uniformization, arXiv:1401.5204。
  等標数の完備ネーター局所整域（剰余体は代数閉体）と、gr_ν R が有限生成な零次元付値について、埋め込み局所一意化をトーリック双有理射で与える。
  R を、gr_ν R（トーリック）の「overweight deformation」（二項式＋重みの高い項、標準基底条件つき）として捉える。
  M″ との違い：フィルトレーションは付値によるもので gr はトーリック（非孤立でもよい）、変数を増やす再埋め込みが必要、結論は付値ごとの局所一意化。
- **de Felipe, González Pérez, Mourtada**, Resolving singularities of curves with one toric morphism, Math. Ann. 387 (2023)。
  被約な曲線特異点について、再埋め込みの後にトーリック変換 1 回で埋め込み解消できる（Teissier の問いへの肯定解）。標数の仮定は未確認。
- **Abramovich, Quek, Schober**, Weighted blow-up desingularization of plane curves, arXiv:2507.01232（および arXiv:2412.16426）。
  任意の体（非完全体を含む、標数の制限なし）上の正則 2 次元スキーム内の超曲面について、tame Artin スタックの重み付き blow-up を繰り返し、
  Hironaka の特性多面体から決めた中心で位数が真に下がることを示す。p が効くと安定化群が被約でなくなり Deligne–Mumford でなくなる例（標数 3）がある。
  **スキームとしての解消は Bergh の destackification を当てて得ている。** これは命題M と同じ戦略（重み付き blow-up → tame Artin スタック → Bergh）で、
  「1 回で済まない場合に繰り返す」ことを正標数で実行した例である。
- **Quek, Rydh**, Weighted blow-ups：重み付き blow-up を Rees 代数（フィルトレーション）と拡張 Rees 代数で定式化し、重み付き法錐への変形を与える。11.1 の B はこれ。
- **Abramovich, Temkin, Włodarczyk**, Functorial embedded resolution via weighted blowings up, Algebra Number Theory 18 (2024)：標数 0。

### 11.3 位置づけ

M″ の主張は既知の枠組み（Włodarczyk、Quek–Rydh、Abramovich–Quek–Schober）の中にあり、新しい定理ではないと考えられる。
意味のある問いは「正標数・高次元で、有限回の重み付き blow-up のたびに gr が孤立型（または次の段で扱える型）になるクラスは何か」。
曲線では Abramovich–Quek–Schober が解決済み。次元 ≥ 3 は開いている。

### 11.2 の訂正（2026-12-09、T025）

> 作業メモ。AI アシスタント（Claude）が arXiv 版 PDF を読んで書いた。人間のレビュー前。11.2 の本文は書き換えず、ここに訂正を足す。
> 読んだ版：Teissier arXiv:1401.5204**v4**（2016-02-09、66 頁）、de Felipe–González Pérez–Mourtada arXiv:2110.11276**v2**（2022-10-24、40 頁）。頁は arXiv 版の頁。
> 読んだ範囲：Teissier は 1 節、3 節の Def 3.1〜Remarks 3.9 と Prop 3.20・3.21 の文面、5 節、7 節の Remark 7.19〜Thm 7.27 の文面、11 節。
> dFGPM は Introduction、Def 1.8、Cor 1.17・1.19、Thm 1.22・2.27・3.34・3.40 の文面。**どちらも証明の本体は未読**（Teissier の 3 節 b) の証明・4 節・6 節・7.1〜7.3 節・8〜10 節、dFGPM の 2・3 節の本体）。
> 区別：(a) = 原典に書いてある、(b) = 私の推論、(c) = 未解決・未確認。

**結論。** 11.2 の Teissier と dFGPM の 2 項目に、はっきりした誤りは見つからなかった。不正確な点が 5 つ、書き落としが 4 つある。
いちばん効くのは次の 2 点である。(1) dFGPM の「標数の仮定は未確認」は「任意標数の代数閉体」と書いてある。(2) Teissier の結果は付値の値群（階数 r = dim R）で添字づけたフィルトレーションの話で、M″ の N-フィルトレーションと重なるのは 1 次元（曲線の枝）だけである（これは私の推論）。

#### Teissier（arXiv:1401.5204v4）

| # | 11.2 の記述 | 原典 | 判定 |
|---|---|---|---|
| T-1 | 「零次元付値について」 | 要旨（p.1）は "zero-dimensional valuations"。定理の文面は "a rational valuation"（Thm 5.3, p.27）。 | 不正確ではない。剰余体が代数閉なので零次元 ⇔ 有理（(b)、k_ν が k 上代数的なら k_ν = k）。定理を引くなら「有理付値」と書く。 |
| T-2 | 「埋め込み局所一意化をトーリック双有理射で与える」 | Thm 5.3（p.27）："the strict transform X′ of X by the birational toric map Z(Σ) → A^N(k) is non singular and transversal to the toric boundary **at the point picked by ν**"。 | 不正確。滑らかさは付値が選ぶ 1 点でだけ言っている。さらにトーリック射は Spec gr_ν R の "embedded pseudo-resolutions"（Prop 3.3 b), p.7）で、pseudo とは "not required to induce an isomorphism outside of the singular locus"（p.7）。 |
| T-3 | 「gr_ν R が有限生成な…付値について」 | 要旨（p.1）："These valuations are necessarily Abhyankar (for zero-dimensional valuations this means that the value group is Z^r with r = dim R)"。Cor 3.4（p.8）も同じ。 | 書き落とし。対象は Abhyankar 付値に限られる。 |
| T-4 | 「二項式＋重みの高い項、標準基底条件つき」 | Def 3.1（p.7）：S = k[[u_1,…,u_N]]、**素な**二項式イデアル (u^{m^ℓ} − λ_ℓ u^{n^ℓ})、ベクトル m^ℓ − n^ℓ が重み γ_i = w(u_i) の間の関係の格子を生成、F_ℓ = 二項式 + Σ_{w(p) > w(m^ℓ)} c_p u^p、"they form a standard basis for the ideal which they generate: their initial forms generate the ideal of initial forms of elements of that ideal"。 | 正しい。補足：重み w は整数値ではなく、"a totally ordered group Φ of finite rational rank" の正部分に値をとる（3 節冒頭, p.7）。 |
| T-5 | 「フィルトレーションは付値によるもので gr はトーリック（非孤立でもよい）」 | gr_ν R = ⊕_{φ∈Φ≥0} P_φ/P_φ^+ で、有理付値なら "isomorphic to the semigroup algebra over k of the value semigroup Γ"（p.3）。 | 正しい。ただし添字集合が N ではなく Γ ⊂ Φ である点を書いていない（下の「M″ との関係」）。 |
| T-6 | 「変数を増やす再埋め込みが必要」 | Thm 5.3（p.27）の埋め込みは「初期形式が gr_ν R を生成する元 ξ_1,…,ξ_N」による k[[u_1,…,u_N]] → R。Remarks 5.2 (2)（p.27）：そのような ξ_i は "a system of generators for the maximal ideal of R"。 | 不正確。「必要」という定理はない。書いてあるのは「この特定の生成系で埋め込めば足りる」ことで、N は埋め込み次元以上になる（増えるかどうかは場合による、(b)）。"re-embedding" という語は方針の説明（p.2, p.61–62）と Remark 7.19（p.42）に出る。 |
| T-7 | 「結論は付値ごとの局所一意化」 | 前半は上の Thm 5.3。後半：Thm 7.21（p.42）「有理付値の半群が quasi finitely generated ⇔ Abhyankar」、Cor 7.25（p.43）："Any Abhyankar valuation … of an excellent equicharacteristic local domain with an algebraically closed residue field can be uniformized by a birational ν-modification"。 | 正しいが、後半を書き落としている。後半では再埋め込みの前に**双有理な ν-modification**（blow-up の局所化、p.4 脚注 2）で環を取り替える。p.29："We know of no example where the semigroup of R itself is not finitely generated."（取り替えが本当に要るかは原典でも (c)）。 |
| T-8 | （記述なし） | Remarks 3.9 (2)（p.9）："The notion of overweight deformation extends to any system of equations that are homogeneous with respect to the given weight. Whenever the ideal they generate is prime, the procedure above produces a valuation … This valuation is not rational in general. In this text we concentrate on the extension of a resolution of singularities and therefore make an appropriate assumption on the homogeneous ideal." | 書き落とし。M′（半擬斉次 = 擬斉次式 + 重みの高い項）は、この「一般の斉次式の overweight deformation」に当たる（(b)）。原典はこの一般形について解消・一意化の主張をしていない（(a)：上の引用の最後の文）。 |
| T-9 | （記述なし） | 11 節（p.62）：残りの計画は、すべての付値に広げ、Zariski–Riemann 空間の準コンパクト性で有限個にし、"to glue up the corresponding re-embeddings into a single one"。 | 書き落とし。局所一意化から解消への貼り合わせは原典でも計画であり、(c)。Tevelev の定理（Thm 11.1, p.61–62）は標数 0・射影多様体・埋め込み解消を仮定した上での話。 |

**M″ との関係（私の推論 (b)、未レビュー）。**
- Teissier のフィルトレーション P_φ は値群 Φ ≅ Z^r（r = dim R、全順序つき）で添字づけられる。dim R ≥ 2 では r ≥ 2 なので、M″ の設定（N で添字づけた m-準素イデアルの列で Rees 代数が有限生成）には入らない。重なるのは dim R = 1 だけである。
- dim R = 1（枝）では gr_ν R = k[t^Γ]（単項曲線）で、頂点の外はトーラス G_m なので滑らか。M″ の仮定「Spec G ∖ {頂点} が滑らか」は形式的には満たされる。ただし M″ は有限型スキームの点で述べてあり、Teissier は完備局所環なので、そのままは当てはまらない。Rees 代数 ⊕ P_n の有限生成性も確かめていない（(c)）。曲線の解消は正規化で済むので、この重なりから新しいことは出ない。
- 逆に M / M′ / M″ の gr（擬斉次孤立特異点の環）は、変数が 3 つ以上なら一般に二項式イデアルで定義されない。よって Teissier の Thm 5.3 は M の場合を含まない。11.2 の「M″ との違い」の 3 点（付値によるフィルトレーション、再埋め込み、付値ごと）は方向として正しいが、「同じ枠組みの別の場合」ではなく「1 次元でしか交わらない別の枠組み」と書くのが正確である。
- 標数：Teissier は "equicharacteristic" で標数に制限を置かない（要旨）。後半では有限射 k[[x′]] ⊂ R̂′ を "tame, in the usual sense that its index is not divisible by the characteristic of the residue field" になるよう選び直す（p.4）。M で p が重みを割る場合に相当する困難を、Teissier は座標（射影）の取り替えで避けている、と読める（(b)）。

#### de Felipe–González Pérez–Mourtada（arXiv:2110.11276v2）

| # | 11.2 の記述 | 原典 | 判定 |
|---|---|---|---|
| D-1 | 「標数の仮定は未確認」 | p.3："Along this article, we assume that we are working over an algebraically closed field k of arbitrary characteristic." | **訂正：任意標数の代数閉体。** 標数の制限はない。代数閉でない体は扱っていない。（toric-limits-2026-12-06.md (iii) には既に正しく書いてある。） |
| D-2 | 「被約な曲線特異点について」 | p.4（Notation）："A curve C is an affine scheme Spec O, where O is a complete noetherian local ring of dimension one over k with residue field k." | 不正確。対象は完備局所環（形式的な芽）。有限型の曲線そのものではない。 |
| D-3 | 「再埋め込みの後にトーリック変換 1 回で埋め込み解消できる」 | 意味が 2 つある。(i) 任意の埋め込み次元：Def 1.8（p.7）の "toric embedded resolution of C" は「C の強変換が滑らかで、例外集合の軌道分割に横断的」。存在は Cor 1.19（p.10）と Thm 1.22（p.12）。(ii) 平面曲線：極大接触曲線 L_0,…,L_m の定義関数 x_0,…,x_m で k^{m+1} に埋め込む（Thm 2.27, p.21）。さらに曲面 S ごと解消し "induces an embedded resolution of C ⊂ S"（Thm 3.40, p.36）、細分が最小なら最小埋め込み解消（Thm 3.42, p.37）。 | 不正確。(i) は曲線自身が滑らかになるという意味、(ii) は対 (S, C) の埋め込み解消。元の最小の外の空間ごとの解消（"triple (x, X, A^n)"、p.2）を示しているのは平面曲線の場合である。非平面曲線についてこの意味の定理は、読んだ範囲には無い（(c)）。 |
| D-4 | 「Teissier の問いへの肯定解」 | 要旨（p.1）："an explicit positive answer, **in the case of reduced curve singularities**, to a question of B. Teissier"。問い自体（p.2）は任意次元の "reduced and equidimensional algebraic or formal space X over an algebraically closed field"。 | 不正確ではないが、問い全体は未解決のまま（(c)）。 |
| D-5 | 「Math. Ann. 387 (2023)」 | arXiv 版に掲載情報は無い。Crossref のメタデータでは Mathematische Annalen 387, 1853–1902, DOI 10.1007/s00208-022-02504-7。 | 書誌は二次情報で確認。**雑誌版の本文は未読**で、arXiv v2 との差は確認していない。 |

**補足（dFGPM と M″）。**
- (a) 平面曲線の場合の鍵は「再埋め込みのイデアル I が Newton 非退化」（p.4："The key step is to prove that the ideal I is Newton non degenerate (see Proposition 3.39)"。Prop 3.39 自体の文面は未読）で、そこに Thm 3.34（p.34、出典表示は "[AGS13, Tev07]"）を当てる。
- (b) したがって dFGPM は「再埋め込みで Newton 非退化にしてルート1（明示的トーリック解消）を通す」型の結果で、重み付き blow-up・スタック・Bergh は使わない。M″（1 回の重み付き blow-up + Bergh）とは手法が重ならない。
- (c) 「孤立擬斉次特異点を、再埋め込みで Newton 非退化にできるか」（9 節の退化の問題への別の逃げ道）は、どちらの論文でも読んだ範囲には書かれていない。

**11.2 の読み替え（まとめ）。**
- Teissier：「等標数の完備ネーター局所整域（剰余体は代数閉体）と、gr_ν R が有限生成な**有理付値**（必然的に Abhyankar）について、初期形式が gr_ν R を生成する元で埋め込むと、外の空間のトーリック双有理射で、**付値が選ぶ点において**強変換が滑らかかつ境界に横断的になる（Thm 5.3）。優秀な等標数局所整域の Abhyankar 付値一般については、ν-modification の後に局所一意化できる（Cor 7.25）。解消への貼り合わせは未解決。」
- dFGPM：「**任意標数の代数閉体**上の被約な形式的曲線特異点は、再埋め込みの後にトーリック変換 1 回で解消できる（Thm 1.22）。平面曲線では極大接触曲線による埋め込みで、曲面ごとの埋め込み解消になる（Thm 2.27, 3.40）。」
