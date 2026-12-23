#import "/hakurei.typ": *
#import "/config/math.typ": *
#import "/config/diagrams.typ": *

#let sh = "sh"
#let sing = "sing"

= 取值于 $Dcat(ZZ)$ 的层

#text(size: 0.9em, fill: palette.muted)[
  译自 Dustin Clausen 的 #link("https://www.ihes.fr/~dustin/files/AlgebraicDeRham/Lec3.pdf")[Lecture 3: Interlude on sheaves with values in $Dcat(ZZ)$] (2021/5/6).
]

这一讲我们来完成前两讲中关于抽象理论的讨论. 为了避免在证明中每次都要选取内射解消, 我们希望直接在取值于 $Dcat(ZZ)$ 的层所构成的 $oo$-范畴中工作. 取值于 $Dcat(ZZ)$ 的层与取值于 $Ab$ 的层的定义完全相同, 只要一开始就选对了后者的定义, 即用筛来定义层.

== 筛与层条件

#definition[
  设 $X$ 为拓扑空间. 所谓 $X$ 上的一个#term("筛", "sieve"), 即 $X$ 的一个开集族 $cal(U)$, 使得对任意 $V in cal(U)$, $V$ 的任意开子集 $V'$ 也属于 $cal(U)$. 若
  $ U = union.big_(V in cal(U)) V, $
  则称筛 $cal(U)$ 覆盖 $U$.
] <def-sieve>

给定 $U$ 的一个开覆盖 $lr({U_i})_(i in I)$, 取所有包含于某个 $U_i$ 的开集 $V$, 就得到一个覆盖 $U$ 的筛 $cal(U)$, 称为该开覆盖生成的筛. 显然, 任意筛均可由此得到. 我们不妨把开覆盖中的各个开集想象成筛孔. 正如筛面粉一样, 能从某个筛孔漏下去的开集就属于这个筛.

以下总是将筛视作关于包含关系的偏序集.

#block(width: 100%, breakable: false)[
  #definition[
    设 $X$ 为拓扑空间. 所谓 $X$ 上一个取值于 $Dcat(ZZ)$ 的#term("预层", "presheaf") $F$, 即下述函子 $oo$-范畴中的一个对象
    $ Pcat(X; Dcat(ZZ)) := Fun(Open(X)^opp, Dcat(ZZ)). $
    若对任意 $U in Open(X)$ 以及覆盖 $U$ 的任意筛 $cal(U)$, 典范映射
    $ F(U) xto(tilde) lim_(V in cal(U)^opp) F(V) $
    均为同构, 则称 $F$ 为一个#term("层", "sheaf").
  ] <def-derived-sheaf>
]

直观地说, 层条件就是指, 给定 $U$ 上的一个截面, 等价于在覆盖筛 $cal(U)$ 的每个成员上给定一个截面, 且这些截面彼此相容. 设 $cal(U)$ 由开覆盖 $lr({U_i})_(i in I)$ 生成. 若 $F$ 取值于通常的范畴, 例如 $Ab$, 则不难看出, $lim_(V in cal(U)^opp) F(V)$ 恰好是 $product_(i in I) F(U_i)$ 中在两两交集上相等的那些局部截面族所构成的子集. 在 $oo$-范畴的情形下, 相应的说法是什么呢?

为了回答这个问题, 我们不妨先引入两类预层, 它们在别处也很有用. 对于开集 $U$ 及其覆盖筛 $cal(U)$, 定义 $h_U, h_(cal(U)) in Pcat(X; Ani)$ 如下
$ h_U (V) := cases(ast comma quad & V subset U, emptyset comma quad & V subset.not U), quad
  h_(cal(U)) (V) := cases(ast comma quad & V in cal(U), emptyset comma quad & V in.not cal(U)). $
换言之, $h_U$ 就是 $U$ 在 Yoneda 嵌入下的像. 由 Yoneda 引理, 对任意 $F in Pcat(X; Ani)$ 都有 $Map(h_U, F) simeq F(U)$. 此外, 还有自然的包含映射 $h_(cal(U)) arrow.r.hook h_U$. 和任意预层一样, $h_(cal(U))$ 可以用 $h_V$ 以许多不同的方式来展示.

#lemma[
  在 $Pcat(X; Ani)$ 中有下述同构.
  + $h_(cal(U)) simeq colim_(V in cal(U)) h_V$.
  + 若 $cal(U)$ 由 $U$ 的开覆盖 $lr({U_i})_(i in I)$ 生成, 则
    $ h_(cal(U)) simeq colim_([n] in Delta^opp) union.sq.big_(f colon [n] -> I) h_(U_f), $
    其中 $U_f := U_(f(0)) inter dots.c inter U_(f(n))$.
  + 在 $(2)$ 的假设下, 记 $cal(U)' subset cal(U)$ 为所有形如 $inter.big_(i in J) U_i$ 的开集所构成的子偏序集, 其中 $J$ 遍历 $I$ 的所有非空有限子集. 则
    $ h_(cal(U)) simeq colim_(V in cal(U)') h_V. $
] <lem-sieve-presentations>

#proof[
  三个断言的证明思路是一样的. 由于函子范畴中的余极限可以逐个对象计算, 故只需在任意 $W in Open(X)$ 上取值, 再验证 $Ani$ 中的相应断言即可. 若 $W in.not cal(U)$, 则各项均为 $emptyset$, 而由 $emptyset$ 构成的任意图表的余极限仍为 $emptyset$. 以下设 $W in cal(U)$, 从而 $h_(cal(U)) (W) = ast$. 我们将用到如下事实. 若指标范畴可缩, 则以它为指标的常值图表 $ast$ 的余极限仍为 $ast$.

  对于 $(1)$, 只需说明 $cal(U)$ 中包含 $W$ 的开集所构成的偏序集可缩. 这是因为它有始对象 $W$.#footnote[(译注) 原文作终对象. 按包含关系排序时, $W$ 是这些开集中的最小元.]

  对于 $(3)$, 同样只需说明 $cal(U)'$ 中包含 $W$ 的开集所构成的偏序集可缩. 该偏序集非空, 且对非空有限交封闭. 任意这样的偏序集都是可缩的. 事实上, 它是其有限子偏序集的滤过余极限, 而对任意非空有限子偏序集, 只要添上其中所有开集的交, 就得到一个有最小元的有限子偏序集, 故相应的包含映射零伦.

  最后考虑 $(2)$. 记 $J := lr({i in I mid(|) W subset U_i})$. 在 $W$ 上取值后, 所得单纯集的第 $n$ 项为所有映射 $[n] -> J$ 所构成的集合. 这恰好是一个范畴的神经, 其对象集为 $J$, 任意两个对象之间均有唯一的态射. 由于 $J$ 非空, 该范畴等价于 $ast$. 故上述单纯集在单纯同伦意义下可缩, 从而它在 $Ani$ 中的余极限为 $ast$.
]

由 @lem-sieve-presentations 的 $(1)$, 对于取值于 $Ani$ 的预层 $F$, 层条件等价于对任意 $U$ 及其任意覆盖筛 $cal(U)$, 均有
$ Map(h_U, F) xto(tilde) Map(h_(cal(U)), F). $
若选定生成 $cal(U)$ 的一个开覆盖, 则由其余两个断言, 还可以将这一条件写得更具体一些. 例如, 若 $cal(U)$ 由 $lr({V, V'})$ 生成, 则由 $(3)$ 即知, 相应的层条件就是
$ F(U) xto(tilde) F(V) times_(F(V inter V')) F(V'). $
事实上, 一般的层条件几乎可以完全归结为这个简单的情形.

#proposition[
  设 $F$ 为取值于 $Ani$ 的预层. (由 Yoneda 引理, 也可以取值于 $Dcat(ZZ)$ 或任意其他 $oo$-范畴.) 则 $F$ 为层当且仅当下述条件成立.
  + $F(emptyset) simeq ast$.
  + 对任意两个开集 $V, V'$, 均有
    $ F(V union V') xto(tilde) F(V) times_(F(V inter V')) F(V'). $
  + 若开集 $U$ 为一族开集 $cal(V)$ 的滤过并, 则将 $cal(V)$ 视作关于包含关系的偏序集, 有
    $ F(U) xto(tilde) lim_(V in cal(V)^opp) F(V). $
] <prop-sheaf-criterion>

#proof[
  先设 $F$ 为层. 由于空筛覆盖空集, 故 $(1)$ 成立. 由 @lem-sieve-presentations 的 $(3)$ 即得 $(2)$.

  #block(width: 100%, breakable: false)[
    为了证明 $(3)$, 记 $cal(U)$ 为 $cal(V)$ 生成的筛. 在任意开集 $W$ 上取值即知
    $ colim_(V in cal(V)) h_V simeq h_(cal(U)). $
  ]
  事实上, 各 $h_V$ 均为集合值预层 $h_U$ 的子预层, 且它们的滤过并恰好是 $h_(cal(U))$. 由于同伦群函子与滤过余极限交换, 故集合的滤过并也是 $Ani$ 中的滤过余极限. 对上式应用 $Map(-, F)$, 再利用层条件即得所求.

  反之, 设 $(1)$, $(2)$ 和 $(3)$ 成立. 设 $cal(U)$ 为覆盖 $U$ 的筛, 由开覆盖 $lr({U_i})_(i in I)$ 生成. 对于任意有限子集 $J subset I$, 记 $U_J := union.big_(i in J) U_i$, 并记 $cal(U)_J$ 为 $lr({U_i})_(i in J)$ 生成的筛. 由于 $cal(U)$ 为各 $cal(U)_J$ 的滤过并, 故下述交换图中上方的箭头为同构
  #align(center, diagram(
    node((0, 0), $colim_J h_(cal(U)_J)$), node((1, 0), $h_(cal(U))$),
    node((0, 1), $colim_J h_(U_J)$), node((1, 1), $h_U$),
    edge((0, 0), (1, 0), "->", $tilde$), edge((0, 0), (0, 1), "->"),
    edge((1, 0), (1, 1), "->"), edge((0, 1), (1, 1), "->"),
  ))
  由 $(3)$, 对下方的箭头应用 $Map(-, F)$ 也得到同构.#footnote[(译注) 原文此处引用 $(1)$. 这里用到的是 $U$ 为各 $U_J$ 的滤过并, 故应引用 $(3)$.] 因而只需对由有限开覆盖生成的筛验证层条件.

  现在对开覆盖中开集的个数作归纳. 空覆盖的情形即为 $(1)$, 只有一个开集时结论显然. 若开覆盖至少含有两个开集, 则从中取出一个开集, 将其单独作为一族, 其余开集作为另一族. 记这两族开集生成的筛分别为 $cal(U)_1, cal(U)_2$. 由于 $cal(U)_1 inter cal(U)_2$ 由两族开集的两两交生成, 故对这三个筛均可应用归纳假设. 由于 $h_(cal(U))$ 是 $h_(cal(U)_1)$ 与 $h_(cal(U)_2)$ 沿 $h_(cal(U)_1 inter cal(U)_2)$ 的推出, 应用 $Map(-, F)$ 后即归结为 $(2)$.
]

== 层化与同调预层

现在回到取值于 $Dcat(ZZ)$ 的层. 对于开集 $U$, 我们也可以定义一个取值于 $Dcat(ZZ)$ 的预层
$ ZZ[h_U] (V) := ZZ[h_U (V)], $
即当 $V subset U$ 时取值为 $ZZ$, 否则取值为 $0$. 同理可以定义 $ZZ[h_(cal(U))]$. 于是对任意 $F in Pcat(X; Dcat(ZZ))$, 均有
$ Map(ZZ[h_U], F) &simeq Map(ZZ, F(U)), \
  Map(ZZ[h_(cal(U))], F) &simeq lim_(V in cal(U)^opp) Map(ZZ, F(V)) \
  &simeq Map lr((ZZ, lim_(V in cal(U)^opp) F(V))). $
对任意开集 $U$ 及其任意覆盖筛 $cal(U)$, 考虑余纤维
$ cofib(ZZ[h_(cal(U))] -> ZZ[h_U]). $
由上述同构即知, $F$ 满足层条件当且仅当对这些余纤维生成的余完备稳定全子范畴中的任意对象 $A$, 均有 $Map(A, F) simeq ast$. 事实上, 我们还有下述更精确的结论.

#lemma[
  包含函子 $Sh(X; Dcat(ZZ)) arrow.r.hook Pcat(X; Dcat(ZZ))$ 有左伴随 $F |-> F^sh$, 称为#term("层化", "sheafification"). 对于预层 $F$, 有 $F^sh simeq 0$ 当且仅当 $F$ 属于由所有
  $ cofib(ZZ[h_(cal(U))] -> ZZ[h_U]) $
  生成的余完备稳定全子范畴, 其中 $U$ 遍历 $X$ 的开集, $cal(U)$ 遍历 $U$ 的覆盖筛.
] <lem-sheafification-kernel>

#proof[
  这是#term[可展示 $oo$-范畴][presentable $oo$-category]理论的一个推论, 可参见 Lurie 的 #HTT(). 由于 $Dcat(ZZ)$ 是紧生成的, 故它是可展示的. 又由于取值于可展示 $oo$-范畴的函子 $oo$-范畴也是可展示的, 故 $Pcat(X; Dcat(ZZ))$ 是可展示的.

  设 $cal(C)$ 为可展示 $oo$-范畴, $S$ 为其中的一个态射集. 记 $cal(C)[S^(-1)] subset cal(C)$ 为满足对任意 $f in S$ 均有 $Map(f, X)$ 为同构的对象 $X$ 所构成的全子范畴. 由一般理论, $cal(C)[S^(-1)]$ 也是可展示的, 且包含函子有左伴随. 被该左伴随映为同构的态射恰好构成由 $S$ 生成的#term("强饱和类", "strongly saturated class"). (此外, 该左伴随 $cal(C) -> cal(C)[S^(-1)]$ 还具有局部化的泛性质, 即它在所有从 $cal(C)$ 出发且将 $S$ 中的态射映为同构的函子中是始对象. 不过这里用不到这一点.)

  在稳定 $oo$-范畴的情形下, 将一个态射映为同构等价于将它的余纤维映为零. 因此, 若要将一族对象及其所有移位映为零, 只需将相应的态射集取为从这些对象及其所有移位到零对象的映射. 此时, 由该态射集生成的强饱和类在取余纤维后恰好对应于包含这族对象的最小余完备稳定全子范畴. 将这一结论应用于上面给出的余纤维即得所求.
]

我们希望能更具体地描述由满足 $A^sh simeq 0$ 的预层 $A$ 所构成的余完备稳定全子范畴, 至少在一定的有界性假设下如此. 对于任意 $F in Pcat(X; Dcat(ZZ))$ 及 $n in ZZ$, 记其第 $n$ 个#term("同调预层", "homology presheaf")为
$ H_n (F) in Pcat(X; Ab), quad U |-> H_n (F(U)). $
对这一 Abel 群预层作层化, 就得到 Abel 群层 $H_n (F)^sh in Sh(X; Ab)$. 以下仍采用上一讲的同调次数约定, 见 @rem-homological-indexing.

#block(width: 100%, breakable: false)[
  #proposition[
    设 $A in Pcat(X; Dcat(ZZ))$.
    + 若 $A^sh simeq 0$, 则对任意 $n in ZZ$, 均有 $H_n (A)^sh = 0$.#footnote[(译注) 原文此处作 $H_n (F)^sh$, 按上下文应为 $H_n (A)^sh$.]
    + 若 $A$ 上有界, 且对任意 $n in ZZ$ 均有 $H_n (A)^sh = 0$, 则 $A^sh simeq 0$.
  ] <prop-sheafified-homology>
]

#proof[
  先证 $(1)$. 由 @lem-sheafification-kernel, 满足 $A^sh simeq 0$ 的对象 $A$ 可以由上述余纤维取移位及余极限生成. 由于同调函子给出长正合列且与滤过余极限交换, 而 Abel 群预层的层化函子是保持余极限的正合函子, 故只需对作为生成元的下述零调对象
  $ A = cofib(ZZ[h_(cal(U))] -> ZZ[h_U]) $
  验证结论. 事实上, 在任意 $V in cal(U)$ 上取值时, 上述映射为同构 $ZZ = ZZ$, 而在任意不包含于 $U$ 的开集上取值时, 它为同构 $0 = 0$. 其余开集均可由 $cal(U)$ 中的开集覆盖. 故上述映射为局部同构, 从而在各次同调预层的层化上诱导同构, 即得所求.

  再证 $(2)$. 由下面的引理, $A^sh$ 也是上有界的. 先注意到, 一个上有界的层若非零, 则其最高次非零同调预层本身就是 Abel 群层. 事实上, 设最高次为 $d$, 则只需对层条件中的极限应用截断函子 $tau_(>=d)$ 即可. 该函子作为右伴随保持极限, 而截断后的各项均集中在第 $d$ 次.

  另一方面, 映射 $A -> A^sh$ 的余纤维经层化后为零. 由 $(1)$ 及同调长正合列即知
  $ H_n (A^sh)^sh simeq H_n (A)^sh = 0. $
  因此, 若 $A^sh$ 非零, 则其最高次非零同调预层是一个层化为零的非零 Abel 群层, 矛盾.
]

#lemma[
  若 $A$ 上有界, 即存在 $d in ZZ$ 使得对任意 $n > d$ 均有 $H_n (A) = 0$, 则 $A^sh$ 也上有界, 且可取同一个上界 $d$.
] <lem-sheafification-bounded>

#proof[
  这一点其实颇为微妙. 为此, 我们需要更具体地了解层化函子的构造. 它是所谓的#term("Čech 构造", "Čech construction") $F |-> F^dagger$ 的超限复合, 其中 $F^dagger$ 在 $U$ 上的截面由下式给出
  $ F^dagger (U) := colim_(cal(U)) lim_(V in cal(U)^opp) F(V). $
  换言之, 对于 $U$ 的每个覆盖筛, 先沿该筛的对偶偏序集取极限, 再对所有覆盖筛按加细关系取滤过余极限.

  若你见过取值于通常范畴的预层的层化公式, 这一构造应该不难理解. 例如, 对于集合值预层, 只需作两次 Čech 构造即得层化. 更一般地, 若预层取值于 $n$-截断生象, 则作 $n+2$ 次即可.#footnote[(译注) 原文作 $n+1$ 次. 按集合为 $0$-截断生象的约定, 一般需作 $n+2$ 次, 见 Anel 与 Leena Subramaniam 的 #link("https://arxiv.org/pdf/2004.00731#page=44")[命题 3.4.22 及其应用].] 因此很容易猜想, 若允许取值于任意生象, 只要迭代可数次就够了. 但是, 和可展示 $oo$-范畴理论中通常的情形一样, 从小对象论证出发, 先验地需要作一次长度依赖于筛的大小的超限复合. (不过在这里, 也许取 $aleph_1$ 总是足够的.) 在 $oo$-范畴的框架下证明上述层化公式, 是 Lurie 在 #HTT() 中讨论层时的主要技术性结果之一. 此处我们直接使用这一结果.

  由于 $Dcat(ZZ)_(<=d)$ 对任意极限及滤过余极限封闭, 故由上述构造即得所求.
]

#corollary[
  设 $F -> G$ 为预层之间的映射. 若它在层化后为同构, 则它在各次同调预层的层化上诱导同构. 当 $F$ 和 $G$ 均上有界时, 反之亦然.
] <cor-sheafification-equivalence>

#corollary[
  设 $F -> G$ 为上有界预层之间的映射. 则该映射将 $G$ 等同于 $F$ 的层化当且仅当它在各次同调预层的层化上诱导同构, 且 $G$ 为层.
] <cor-sheafification-criterion>

== 内射解消与层上同调

现在我们终于可以回到内射解消了.

#proposition[
  设 $I_bullet$ 为 $X$ 上由内射 Abel 群层构成的链复形, 且关于同调次数上有界. 则预层 $abs(I_bullet) in Pcat(X; Dcat(ZZ))$ 是层, 其中
  $ abs(I_bullet) (U) := abs(I_bullet (U)). $
] <prop-injective-complex-sheaf>

#proof[
  记 $F^(<=p) I_bullet$ 为仅保留上同调次数 $<= p$ (即同调次数 $>= -p$) 的各项所得到的朴素截断. 则有
  $ abs(I_bullet) xto(tilde) lim_p abs(F^(<=p) I_bullet). $
  事实上, 在每个开集上取截面后, 只需在同调上验证这一点即可. 由于层条件在取极限下保持, 故只需考虑 $I_bullet$ 仅有有限项非零的情形. 再利用朴素滤过以及相应的纤维序列作归纳, 即可归结为 $I_bullet$ 集中在单一次数的情形. 作适当的移位后, 不妨设该次数为 $0$. 因此, 只需证明对于内射 Abel 群层 $I$ 以及覆盖 $U$ 的筛 $cal(U)$, 有
  $ I(U) xto(tilde) lim_(V in cal(U)^opp) I(V), $
  其中右端的极限在 $Dcat(ZZ)$ 中取.

  #block(width: 100%, breakable: false)[
    为此, 在预层的 $oo$-范畴中考虑余纤维
    $ C := cofib lr((colim_(V in cal(U)) ZZ[h_V] -> ZZ[h_U])). $
  ]
  存在一个预层的链复形 $C_bullet$, 使得 $C simeq abs(C_bullet)$, 且 $C_bullet$ 的每一项均为形如 $ZZ[h_W]$ 的自由预层的直和, 其中 $W$ 为开集. (直接考察 $C$ 的定义就能写出这样一个复形. 不过, 这也是一个一般性结论. 任意同调集中在非负次的预层均可由这样的复形表示. 事实上, 任意 Abel 群预层都是上述直和的商, 故只需仿照上一讲 @prop-connective-generation 的证明, 将自由 Abel 群换成上述自由预层的直和即可.)

  回顾上一讲 @prop-complex-filtration 中链复形与某类滤过对象之间的对应, 这就是说, $C$ 有一个递增滤过, 其第 $n$ 个相伴分次项集中在第 $n$ 次, 且其第 $n$ 个同调预层为
  $ C_n simeq plus.o.big_(i in I_n) ZZ[h_(W_i)]. $
  因此, 对任意 $F in Pcat(X; Dcat(ZZ))$, 从 $C$ 到 $F$ 的映射对象有一个对偶的滤过. 这里我们考虑的是 $Dcat(ZZ)$ 中的映射对象, 记作 $underline(Map)(C, F)$. 该滤过的第 $n$ 个相伴分次项为
  $ underline(Map) lr((Sigma^n plus.o.big_(i in I_n) ZZ[h_(W_i)], F)) simeq Sigma^(-n) product_(i in I_n) F(W_i). $

  若 $F$ 集中在第 $0$ 次, 即对应于一个 Abel 群预层, 则上式集中在第 $-n$ 次. 再次利用滤过对象与链复形之间的对应即知, $underline(Map)(C, F)$ 可由上链复形 $Hom(C_bullet, F)$ 表示. 若 $F$ 还是 Abel 群层, 则由层化的泛性质, 该复形即为 $Hom(C_bullet^sh, F)$, 其中 $C_bullet^sh$ 表示对 $C_bullet$ 逐项作 Abel 群预层的层化.

  现在取 $F = I$. 我们只需证明上述 Abel 群的上链复形的上同调均为零. 这样一来, 它在 $Dcat(ZZ)$ 中的像也为零, 即 $underline(Map)(C, I) simeq 0$, 从而得到所需的同构. 由于 $I$ 是内射对象, 函子 $Hom(-, I)$ 正合, 故只需证明 $C_bullet^sh$ 的各次同调均为零, 即 $C_bullet$ 的各次同调预层的层化均为零. 而由 @lem-sieve-presentations 的 $(1)$ 及 $C$ 的构造即知, $abs(C_bullet) simeq C$ 的层化为零. 由 @prop-sheafified-homology 的 $(1)$ 即得所求.
]

#corollary[
  设 $F_bullet$ 为任意上有界的 Abel 群预层的链复形, $I_bullet$ 为上有界的内射 Abel 群层的链复形. 若映射 $F_bullet -> I_bullet$ 在各次同调预层的层化上诱导同构, 则 $Pcat(X; Dcat(ZZ))$ 中的映射
  $ abs(F_bullet) -> abs(I_bullet) $
  将 $abs(I_bullet)$ 典范地等同于 $abs(F_bullet)$ 的层化.
] <cor-injective-sheafification>

#proof[
  由于这两个预层均上有界, 且上述映射在各次同调预层的层化上诱导同构, 故它在层化后为同构. 又由 @prop-injective-complex-sheaf, $abs(I_bullet)$ 已经是层, 故由 @cor-sheafification-criterion 即得所求.
]

#block(width: 100%, breakable: false)[
  这就证明了第一讲末尾的 @thm-derived-sheafification. 特别地, 给定 $X$ 上的一个 Abel 群层 $F$, 我们有
  $ H^n (X; F) simeq H_(-n) Gamma(X; F[0]^sh). $
]
这就解释了层上同调究竟是什么. 右端的记号看起来有些古怪, 其实意思很简单. 给定一个 Abel 群预层, 我们既可以在 $Ab$ 中对它作层化, 也可以先将它视作集中在第 $0$ 次的复形, 再在 $Dcat(ZZ)$ 中作层化. 后者包含的信息要丰富得多. 事实上, 取所得对象的第 $0$ 次同调就恢复了通常的 Abel 群预层的层化, 而在任意开集上取截面后, 各负次同调给出的正是这个 Abel 群层在该开集上的高阶层上同调.

== 奇异上同调与层上同调

下面来看一个例子. 从上述观点出发, 这个结论很容易证明, 而用第一讲中的经典方法来证明却颇为棘手. 在仿紧性假设下, 这一结论早已为人所知. Sella 在文章 #link("https://arxiv.org/abs/1602.06674")[_Comparison of sheaf cohomology and singular cohomology_] 中首次在下述一般性下证明了它. 另可参见 Dan Petersen 的 #link("https://arxiv.org/abs/2102.06927")[arXiv:2102.06927], 其中用模型范畴的语言给出了一个与下面的证明十分类似的论证.

#theorem[
  设 $X$ 为局部可缩的拓扑空间. 则对任意 Abel 群 $A$, 均有自然同构
  $ H^ast_sing (X; A) simeq H^ast (X; underline(A)), $
  即 $X$ 的#term("奇异上同调", "singular cohomology")与层上同调一致.
] <thm-singular-sheaf-cohomology>

#proof[
  从一点拉回即得 $X$ 上的预层复形之间的比较映射
  $ A[0] -> C^ast_sing (-; A), $
  其中左端为集中在第 $0$ 次的常值预层. 我们只需证明由此诱导的映射
  $ abs(A[0]) -> abs(C^ast_sing (-; A)) $
  将右端等同于左端在 $Dcat(ZZ)$ 中的层化. 为此, 我们分别验证该映射在层化后为同构, 以及右端为层.

  由于这两个复形关于同调次数均上有界, 由 @cor-sheafification-equivalence, 第一个断言只需在各次同调预层的层化上验证. 这由局部可缩性即得. 事实上, 我们只用到了如下性质. 在任意一点处, 奇异上同调所给出的分次预层的茎在负同调次数均为零, 在第 $0$ 次则为 $A$.

  下面验证第二个断言. 利用链复形与滤过对象之间的对应, 并注意到奇异链复形的各项均为自由 Abel 群, 即知 $abs(C^ast_sing (U; A))$ 是 $Dcat(ZZ)$ 中从 $abs(C_ast^sing (U; ZZ))$ 到 $abs(A[0])$ 的内部 Hom. 故只需证明
  $ U |-> abs(C_ast^sing (U; ZZ)) $
  是取值于 $Dcat(ZZ)^opp$ 的层. 我们来验证 @prop-sheaf-criterion 中三个条件的对偶形式.

  由于单纯形是紧的, 从单纯形到开集的映射所构成的集合与开集的滤过并交换. 因此, 奇异链复形与这样的滤过余极限交换, 对其应用 $abs(dot)$ 后仍然如此. 这就验证了 $(3)$. 至于 $(2)$, 它要求由两个开集及其交与并所给出的方块在 $Dcat(ZZ)$ 中为推出方块, 这恰好是奇异同调的 Mayer-Vietoris 定理. 最后, 空集的奇异链复形为零, 即得 $(1)$.
]

#remark[
  结合第一讲的 de Rham 定理 (见 @thm-real-de-rham), 对任意光滑流形 $M$, 我们得到同构
  $ H^ast_dR (M; RR) simeq H^ast (M; underline(RR)) simeq H^ast_sing (M; RR). $
  这样得到的复合同构看起来十分抽象. 我们怎么知道它就是通常对单纯形作积分所诱导的同构呢?

  其实这一点很容易验证. 首先, 为了在单纯形上作积分, 不能像定义奇异链复形时那样允许任意连续的单纯形. 最方便的做法是考虑光滑单纯形. 为此, 我们改用奇异链复形的 $C^oo$ 版本, 其第 $n$ 项为以所有光滑映射 $Delta^n -> U$ 所构成的集合为基的自由 Abel 群. 对它也可以建立 Mayer-Vietoris 长正合列. 照搬上述证明即知, 相应的光滑奇异上链复形也计算以 $underline(RR)$ 为系数的层上同调.

  另一方面, 对单纯形作积分给出了上链复形之间的自然比较映射
  $ i: C^ast_dR (-; RR) -> C^ast_(C^oo"-"sing) (-; RR), quad i(omega)(sigma) := integral_(Delta^n) sigma^ast omega, $
  其中 $omega$ 为 $n$ 次微分形式, $sigma$ 为光滑 $n$-单纯形. 由单纯形上的 Stokes 定理, $i$ 与微分交换. 再次从一点拉回即知, 下述两个解消与比较映射 $i$ 相容, 即有交换图
  #align(center, diagram(
    node((1, 0), $underline(RR)$),
    node((0, 1), $C^ast_dR (-; RR)$), node((2, 1), $C^ast_(C^oo"-"sing) (-; RR)$),
    edge((1, 0), (0, 1), "->"), edge((1, 0), (2, 1), "->"),
    edge((0, 1), (2, 1), "->", $i$),
  ))
  应用 $abs(dot)$ 将上图视作取值于 $Dcat(ZZ)$ 的预层之间的交换图. 由第一讲及上述定理的证明, 两个解消映射在层化后均为同构. 而 $abs(C^ast_dR (-; RR))$ 和 $abs(C^ast_(C^oo"-"sing) (-; RR))$ 已经是层, 故 $abs(i)$ 为同构. 事实上, 由层化的泛性质, 它是使上述三角形交换的唯一同构. 因此, 先前抽象地构造出的同构恰好是具体的积分映射 $i$ 在上同调上诱导的同构. 特别地, $i$ 为拟同构, 这也许是 de Rham 定理更为经典的表述.

  上述论证的关键在于我们可以在 $Dcat(ZZ)$ 中工作. 链复形的范畴过于刚性, 而若只保留上同调所构成的分次 Abel 群, 又丢掉了太多的结构. 在 $Dcat(ZZ)$ 中, 只需一个简单的泛性质就可以刻画上述构造, 从而证明所需的唯一性.

  事实上, 从这个抽象的观点出发, 还可以反过来构造积分映射 $i$ (并证明 Stokes 定理). 由于抽象地构造出的 $abs(C^ast_dR)$ 与 $abs(C^ast_(C^oo"-"sing))$ 之间的比较同构关于光滑映射具有函子性, 我们只需取限制映射的纤维就可以得到它的相对版本, 例如带角流形相对于其边界的情形.

  对于 $n$-单纯形, 其第 $n$ 次相对同调中有一个典范的#term("基本类", "fundamental class"). 因此, 给定 $n$-单纯形上的一个第 $n$ 次相对 de Rham 上同调类, 经上述比较同构后与基本类作配对, 即得到一个实数. 但是任意一个 $n$ 次微分形式都给出了这样的相对上同调类! 这是因为边界的维数小于 $n$, 故即使在复形的层面上, 该微分形式在边界上的限制也已经为零.

  现在, 给定光滑流形 $M$ 上的一个 $n$ 次微分形式以及一个光滑 $n$-单纯形 $sigma: Delta^n -> M$, 只需沿 $sigma$ 拉回微分形式, 再作上述配对, 就给出了沿该单纯形积分的一个完全合理的定义. 这样一来, Stokes 定理以及 de Rham 定理几乎就成了定义的直接推论.
] <rem-integration-comparison>

== 习题

#exercise[
  若拓扑空间 $X$ 的任意开覆盖都有一个开加细 $lr({U_i})_(i in I)$, 使得对 $I$ 中任意 $d+2$ 个互异的元素 $i_0, dots.c, i_(d+1)$, 均有
  $ U_(i_0) inter dots.c inter U_(i_(d+1)) = emptyset, $
  则称 $X$ 的#term("覆盖维数", "covering dimension")不超过 $d$.#footnote[(译注) 原文此处作 $n+1$ 个互异的指标, 其中 $n$ 未定义. 按覆盖维数的通常约定, 至多允许 $d+1$ 个开集交于一点, 即任意 $d+2$ 个不同成员的交为空集.]

  本题中, 设 $X$ 的任意开子集的覆盖维数均不超过某个固定的 $d < oo$. 我们将证明, 对于任意 $F in Sh(X; Dcat(ZZ))$, 即使不假设 $F$ 上有界, 仍有
  $ H_n (F)^sh = 0 thin (forall n in ZZ) quad ==> quad F simeq 0. $
  换言之, 每个层都是#term("超完备", "hypercomplete")的. 因此, 对于这样的拓扑空间 (例如任意流形), 本讲中判别层化是否为同构时的上有界假设均可去掉.

  本题共 $3$ 问, 任选其中 $2$ 问完成即可. 即使没有证明某一问的结论, 也可以直接使用它.

  + 设 $P$ 为 Krull 维数不超过 $d$ 的偏序集, 即对于任意链
    $ p_0 <= p_1 <= dots.c <= p_(d+1), $
    均存在某个 $i$ 使得 $p_i = p_(i+1)$. 证明对任意函子 $F: P -> Dcat(ZZ)_(>=0)$, 都有
    $ lim_P F in Dcat(ZZ)_(>=-d). $
  + #block(width: 100%, breakable: false)[
      利用 @lem-sheafification-bounded 的证明中给出的 Čech 构造, 证明若 $F in Pcat(X; Dcat(ZZ)_(>=0))$, 则
      $ F^sh in Pcat(X; Dcat(ZZ)_(>=-d)). $
    ]
  + #block(width: 100%, breakable: false)[
      由此推出, 对任意 $F in Sh(X; Dcat(ZZ))$, 均有典范同构
      $ F xto(tilde) lim_n (tau_(<=n) F)^sh. $
    ]
    利用这一同构证明上述断言, 即若 $F$ 的各次同调预层的层化均为零, 则 $F simeq 0$. 再由第 $2$ 问推出, 对于 $X$ 上的任意 Abel 群层 $A$ 以及任意 $i > d$, 均有 $H^i (X; A) = 0$.
] <ex-covering-dimension>

#exercise[
  我们在本讲中看到, 对取值于 $Dcat(ZZ)$ 的层直接取整体截面, 就得到了通常的整体截面函子的导出函子. 本题的目的是说明, 层论中常用的其他导出函子也可以用 $oo$-范畴的语言从这一纯粹的导出观点来理解, 完全不必选取解消. 本题共 $3$ 问, 任选其中 $2$ 问完成即可.

  先回顾一下, 给定拓扑空间之间的连续映射 $f: X -> Y$, 预层的#term("直像函子", "pushforward functor")
  $ f_ast: Pcat(X) -> Pcat(Y) $
  就是与 $f^(-1): Open(Y) -> Open(X)$ 作预合成, 即 $(f_ast F)(V) = F(f^(-1)(V))$. 这一定义适用于任意目标 $oo$-范畴. 由于 $f_ast$ 保持层条件, 故它限制为函子 $f_ast: Sh(X) -> Sh(Y)$.

  + 给定 $F in Sh(X; Ab)$, 先将它视作取值于 $Dcat(ZZ)$ 的预层, 再作层化, 记所得的层为 $abs(F) in Sh(X; Dcat(ZZ))$. 证明对任意 $i >= 0$, 均有自然同构
    $ (H_(-i) f_ast abs(F))^sh simeq R^i f_ast (F) in Sh(Y; Ab), $
    其中右端为 Abel 群层的直像函子的第 $i$ 个右导出函子在 $F$ 上的取值.#footnote[(译注) 原文右端作 $Sh(X; Ab)$. 由于 $f: X -> Y$, 直像为 $Y$ 上的层.]

  + 回顾一下, 预层的拉回函子定义为直像函子的左伴随. 它由沿 $f^(-1)$ 的左 Kan 延拓给出, 可以逐个开集用下述滤过余极限计算
    $ (f^ast G)(U) = colim_(V in Open(Y)^opp, f^(-1)(V) supset U) G(V). $
    这一定义适用于任意具有所有余极限的目标 $oo$-范畴. 若目标 $oo$-范畴是可展示的, 则对预层的拉回再作层化, 就得到层的拉回.

    对于 Abel 群层, 拉回函子是正合的, 故无需再取导出函子. 证明对任意 $G in Sh(Y; Ab)$, 均有自然同构
    $ abs(f^ast G) simeq f^ast abs(G). $
    这里 $abs(dot)$ 同第 $1$ 问, 两端的 $f^ast$ 分别为 $Ab$ 值层和 $Dcat(ZZ)$ 值层的拉回函子.

  + #block(width: 100%, breakable: false)[
      设 $X$ 为 Hausdorff 空间. 定义函子 $Gamma_c (X; -): Sh(X; Ab) -> Ab$ 如下
      $ Gamma_c (X; F) := lr({s in F(X) mid(|) s|_(X without K) = 0 " 对某个紧子集 " K subset X " 成立"}). $
      这就是 $F$ 在 $X$ 上的#term("紧支撑截面", "compactly supported section")所构成的群. 证明该函子是左正合的, 从而可以定义其右导出函子 $R^i Gamma_c (X; -)$.

      另一方面, 可以直接定义相应的导出版本
      $ Gamma_c (X; -): Sh(X; Dcat(ZZ)) -> Dcat(ZZ), $
      $ Gamma_c (X; F) := colim_(K subset X) fib(F(X) -> F(X without K)), $
      其中 $K$ 遍历 $X$ 的所有紧子集. 证明对任意 $F in Sh(X; Ab)$ 及 $i >= 0$, 均有自然同构
      $ R^i Gamma_c (X; F) simeq H_(-i) Gamma_c (X; abs(F)). $
    ]
] <ex-derived-sheaf-functors>
