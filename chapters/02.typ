#import "/hakurei.typ": *
#import "/config/math.typ": *
#import "/config/diagrams.typ": *

#let gen = $bold(1)$

= 导出 $oo$-范畴 $Dcat(R)$

#text(size: 0.9em, fill: palette.muted)[
  译自 Dustin Clausen 的 #link("https://www.ihes.fr/~dustin/files/AlgebraicDeRham/Lec2.pdf")[Lecture 2: Interlude on $Dcat(R)$] (2021/4/29).
]

回顾上一讲末尾的讨论, 我们希望在层上同调理论中避开既不直观又非典范的内射解消. 为此, 我们考虑取值于 $Dcat(ZZ)$ 的层所构成的 $oo$-范畴, 其中 $Dcat(ZZ)$ 为 Abel 群的导出 $oo$-范畴.

我们将在之后给出 $Dcat(ZZ)$ 的一个构造. 现在不妨先从公理化的角度出发. 这一做法受 Schwede-Shipley 定理的启发, 见他们的文章 _Stable model categories are categories of modules_. 该定理用现在的语言作出的表述可参见 Lurie 的 #HA(section: "定理 7.1.2.1"). 事实上, 以下我们将考虑任意环 $R$.

== 稳定 $oo$-范畴与同调函子

#definition[
  设 $R$ 为环. $Dcat(R)$ 是一个具有任意余极限的稳定 $oo$-范畴. 作为余完备的稳定 $oo$-范畴, 它由一个指定的#term("紧对象", "compact object") $gen$ 生成. 此外, 给定一个环同构
  $ pi_0Map(gen, gen) simeq R^opp, $
  且对任意 $d in ZZ without {0}$, 均有 $pi_0Map(Sigma^d gen, gen) = 0$.#footnote[(译注) 在通常的链复形模型中, 可取 $gen = R[0]$, 即将左正则模 $R$ 集中在第 $0$ 次. 由于左 $R$-模 $R$ 的自同态均由右乘给出, 故其自同态环为 $R^opp$.]
] <def-derived-infinity-category>

我们不妨逐一解释上述条件. 所谓#term[稳定 $oo$-范畴][stable $oo$-category], 即一个具有所有推出和拉回的带点 $oo$-范畴 $cal(C)$, 使得#term("悬挂函子", "suspension functor")
$ Sigma(X) := colim(0 <- X -> 0) $
与其右伴随, 即#term("环路函子", "loop functor")
$ Omega(X) := lim(0 -> X <- 0) $
互为拟逆.#footnote[(译注) 原文在 $Omega(X)$ 的定义中也写作 $0 <- X -> 0$. 此处应取 $0 -> X <- 0$ 的极限.] 因此我们也记 $Sigma^(-1) (X) := Omega(X)$, 从而对任意 $d in ZZ$ 都可定义 $Sigma^d (X)$.

由上述公理可以推出 $h cal(C)$ 是加性范畴, 尽管这一点并不显然. 关于这一结论以及下文用到的稳定 $oo$-范畴的基本性质, 均可参见 Lurie 的 _Higher Algebra_. 正是由于加性, $pi_0Map(gen, gen)$ 自然地具有环结构, 因而才谈得上指定它与 $R^opp$ 之间的环同构.

此外, $cal(C)$ 中的交换方块是拉回方块当且仅当它是推出方块. 由此可见, 稳定性的公理十分对称, 它使得某些有限余极限图表同时也是对偶的有限极限图表. 事实上, 由于任意有限余极限均可由推出及始对象构造, 而任意有限极限均可由拉回及终对象构造, 故在某种意义下, 这两类构造可以相互表出.

交换方块的一个重要特例是复合为零的序列
$ X -> Y -> Z. $
这里要注意, 从复合映射 $X -> Z$ 到零映射的一个同伦也是所给数据的一部分! 换言之, 我们给定了下述交换方块
#align(center, diagram(
  node((0, 0), $X$), node((1, 0), $Y$),
  node((0, 1), $0$), node((1, 1), $Z$),
  edge((0, 0), (1, 0), "->"), edge((0, 0), (0, 1), "->"),
  edge((1, 0), (1, 1), "->"), edge((0, 1), (1, 1), "->"),
))
故上述序列是#term("余纤维序列", "cofiber sequence")当且仅当它是#term("纤维序列", "fiber sequence"). 以下将这样的序列简称为纤维序列.

例如, 由悬挂的定义即知 $X -> 0 -> Sigma X$ 是一个纤维序列. 将 $X -> Y -> Z$ 映到该序列, 由余纤维的函子性即得边界映射 $partial: Z -> Sigma X$. 此外, 对原序列作旋转所得到的序列, 如
$ Y -> Z xto(partial) Sigma X, $
其复合均典范地同伦于零, 且仍为纤维序列. 特别地, 给定 $X$ 和 $Z$, 形如 $X -> Y -> Z$ 的纤维序列亦称为用 $X$ 对 $Z$ 所作的#term("扩张", "extension"). 这样的扩张由映射 $partial: Z -> Sigma X$ 分类, 取 $partial$ 的纤维即可恢复 $Y$.

对任意 $X, Y in cal(C)$, 记 $[X, Y] := pi_0Map(X, Y)$. 更一般地, 对任意 $d in ZZ$, 记
$ [X, Y]_d := [Sigma^d X, Y] simeq [X, Sigma^(-d) Y]. $
当 $d >= 0$ 时, 还有 $[X, Y]_d simeq pi_(d)Map(X, Y)$. 由 $cal(C)$ 的加性, 这些都是 Abel 群. 给定纤维序列 $X -> Y -> Z$ 以及任意 $A in cal(C)$, 即得下述两个长正合列
$ dots.c -> [A, X]_d -> [A, Y]_d -> [A, Z]_d -> [A, X]_(d-1) -> dots.c, $
$ dots.c -> [X, A]_(d+1) -> [Z, A]_d -> [Y, A]_d -> [X, A]_d -> dots.c . $

任意既是推出又是拉回的方块都可以转化为一个纤维序列. 事实上, 设 $D$ 为 $B <- A -> C$ 的推出, 则按通常的方式构造的序列
$ A -> B plus.o C -> D $
即为纤维序列. 故对任意对象 $T$, 无论应用 $Map(T, -)$ 还是 $Map(-, T)$, 均可得到 Mayer-Vietoris 型的长正合列.

以下函子在本讲中起着关键的作用.

#definition[
  对任意 $d in ZZ$, 定义#term("同调函子", "homology functor")
  $ H_d: Dcat(R) -> Mod(R), quad X |-> [gen, X]_d. $
] <def-derived-homology>

这里 $Mod(R)$ 表示左 $R$-模范畴. 事实上, 由预合成, $[gen, X]_d$ 是 $[gen, gen] simeq R^opp$ 上的右模, 即左 $R$-模. 在上述第一个长正合列中取 $A = gen$ 即知, 任一纤维序列 $X -> Y -> Z$ 均诱导通常的同调长正合列. 借助同调函子, 我们就可以着手证明 $Dcat(R)$ 的一些基本性质.

#lemma[
  对任意 $d in ZZ$, 函子 $H_d$ 与任意积和余积 (即直和) 交换, 且与任意滤过余极限交换. 对于可数逆序列的极限, 则有相应的 Milnor 正合列.
] <lem-homology-limits>

#proof[
  称 $oo$-群胚为#term("生象", "anima"), 记其所构成的 $oo$-范畴为 $Ani$. 由 $pi_0: Ani -> Set$ 与积交换即得关于积的断言. 同理, 由 $gen$ 的紧性以及 $pi_0$ 与滤过余极限交换即得关于滤过余极限的断言. 由于任意直和均可表为有限直和的滤过余极限, 故只需考虑有限直和. 而由加性, 在 $Dcat(R)$ 和 $Mod(R)$ 中有限直和均与有限积一致.

  对于逆序列 $dots.c -> X_2 -> X_1 -> X_0$, 在一般的 $oo$-范畴中, 利用 Milnor 的望远镜构造可以将其逆极限表为可数积的拉回. 在稳定 $oo$-范畴中, 这等价于给出纤维序列
  $ lim_n X_n -> product_n X_n xto(sigma - 1) product_n X_n, $
  其中 $sigma$ 为移位映射, 即其第 $n$ 个分量为复合 $product_i X_i -> X_(n+1) -> X_n$. 取同调长正合列, 再利用 $H_d$ 与积交换这一事实, 即得所求的 Milnor 正合列
  $ 0 -> limits(scripts(lim)^1)_n H_(d+1) (X_n) -> H_d lr((lim_n X_n)) -> lim_n H_d (X_n) -> 0, $
  其中 $scripts(lim)^1$ 为逆极限的第一个右导出函子.
]

#lemma[
  $Dcat(R)$ 中的映射 $f: X -> Y$ 是同构当且仅当对任意 $d in ZZ$, $H_d (f)$ 均为同构.
] <lem-homology-detects-equivalences>

#proof[
  取 $f$ 的余纤维即知, 只需证明若 $Z in Dcat(R)$ 满足对任意 $d in ZZ$ 都有 $H_d (Z) = 0$, 则 $Z simeq 0$.

  考虑由满足下述条件的对象 $A$ 所构成的全子范畴 $cal(C) subset Dcat(R)$
  $ Map(Sigma^d A, Z) simeq ast, quad forall d in ZZ. $
  对上述映射生象取各阶同伦群即知, 这一条件等价于对任意 $d in ZZ$ 均有 $[Sigma^d A, Z] = 0$. 由假设, $gen in cal(C)$.

  由第一个条件, $cal(C)$ 对任意余极限封闭, 这是因为映入 $Z$ 将余极限变成极限, 而由 $ast$ 构成的图表的极限仍为 $ast$. 由第二个条件及 Mayer-Vietoris 长正合列, $cal(C)$ 对推出和拉回封闭. 因此, $cal(C)$ 是包含 $gen$ 的余完备稳定全子范畴. 由 @def-derived-infinity-category 即知 $cal(C) = Dcat(R)$, 再由 Yoneda 引理即得 $Z simeq 0$.
]

== 截断函子与典范滤过

现在我们来尝试构造 $Dcat(R)$ 中任意对象 $X$ 的典范滤过.

#lemma[
  设 $X in Dcat(R)$. 则存在 $Y in Dcat(R)$ 以及映射 $f: Y -> X$, 满足下述条件.
  + 对任意 $d < 0$, 均有 $H_d (Y) = 0$.
  + 对任意 $d >= 0$, $H_d (f)$ 均为同构.
] <lem-connective-approximation>

#proof[
  我们在切片范畴 $Dcat(R)_(\/ X)$ 中归纳构造序列
  $ Y_0 -> Y_1 -> dots.c, $
  使得每个 $Y_n$ 均满足第一个条件, 且 $H_d (Y_n) -> H_d (X)$ 在 $0 <= d < n$ 时为同构, 在 $d = n$ 时为满射.#footnote[(译注) 原文称每个 $Y_n$ 均满足上述两个条件. 归纳过程中只要求上述有限范围内的结论, 取余极限后即得第二个条件.]

  先取 $H_0 (X) = [gen, X]$ 的一组生成元, 并为每个生成元选取一个代表元 $gen -> X$. 令 $Y_0$ 为相应份数的 $gen$ 的直和, 则所得映射 $Y_0 -> X$ 在 $H_0$ 上诱导满射.

  假设已构造出 $Y_(n-1) -> X$, 考虑其纤维序列
  $ F -> Y_(n-1) -> X. $
  同理, 取映射 $Sigma^(n-1) plus.o.big_I gen -> F$, 使其在 $H_(n-1)$ 上诱导满射. 令 $Y_n$ 为下述复合的余纤维
  $ Sigma^(n-1) plus.o.big_I gen -> F -> Y_(n-1). $
  由同调长正合列即知 $Y_n -> X$ 满足归纳所需的条件. 最后取滤过余极限 $Y := colim_n Y_n$, 由 @lem-homology-limits 即得所求. (这一构造与作 CW 逼近或自由解消十分相似.)
]

#proposition[
  对于 $X in Dcat(R)$, 下述条件等价.
  + 对任意 $d < 0$, 均有 $H_d (X) = 0$.
  + $X$ 可由 $gen$ 取余极限生成.
  + 存在以 $X$ 为余极限的序列 $0 = X_(-1) -> X_0 -> X_1 -> dots.c$, 使得对任意 $i >= 0$, 存在集合 $I_i$ 满足
    $ cofib(X_(i-1) -> X_i) simeq Sigma^i plus.o.big_(I_i) gen. $
] <prop-connective-generation>

#proof[
  先证 $(1) => (3)$. 在 @lem-connective-approximation 的证明中, 我们构造的 $Y$ 同时满足 $(3)$ 和 $(1)$, 且 $f: Y -> X$ 在非负次同调上诱导同构. 由假设, $f$ 在负次同调上也诱导同构, 故由 @lem-homology-detects-equivalences 即知 $f$ 为同构.

  $(3) => (2)$ 是显然的. 事实上, $X_0$ 是若干个 $gen$ 的直和, 而对任意 $i >= 1$, 旋转相应的纤维序列即知 $X_i$ 是某个映射 $Sigma^(i-1) plus.o.big_(I_i) gen -> X_(i-1)$ 的余纤维.

  最后证明 $(2) => (1)$. 回顾一下, 任意余极限均可由有限余极限及滤过余极限构造, 而有限余极限又可由推出及始对象构造. 由 @lem-homology-limits, 条件 $(1)$ 在取滤过余极限下保持. 由 Mayer-Vietoris 长正合列, 条件 $(1)$ 在取推出下也保持. 又 $gen$ 及 $0$ 均满足 $(1)$, 故结论成立.
]

记 $Dcat(R)_(>=0) subset Dcat(R)$ 为满足 @prop-connective-generation 中等价条件的对象所构成的全子范畴. 与之相对, 记 $Dcat(R)_(<0)$ 为满足对任意 $d >= 0$ 均有 $H_d (X) = 0$ 的对象 $X$ 所构成的全子范畴.#footnote[(译注) 原文此处及下一推论中作 $Dcat(X)$, 按上下文应为 $Dcat(R)$.]

#corollary[
  设 $X in Dcat(R)_(>=0)$, $Y in Dcat(R)_(<0)$, 则 $Map(X, Y) simeq ast$.
] <cor-derived-orthogonality>

#proof[
  当 $X = gen$ 时, 结论由定义即得. 固定 $Y$, 则满足上述条件的对象 $X$ 所构成的全子范畴对任意余极限封闭, 这是因为由 $ast$ 构成的图表的极限仍为 $ast$. 由 @prop-connective-generation 的第二个条件即得所求.
]

#corollary[
  包含函子 $Dcat(R)_(>=0) arrow.r.hook Dcat(R)$ 有右伴随 $tau_(>=0)$, 而包含函子 $Dcat(R)_(<0) arrow.r.hook Dcat(R)$ 有左伴随 $tau_(<0)$.

  若 $Y -> X$ 如 @lem-connective-approximation 所述, 则 $Y simeq tau_(>=0) X$, 且该同构与到 $X$ 的映射相容. 同理, 若 $X -> Z$ 在负次同调上诱导同构, 且 $Z in Dcat(R)_(<0)$, 则 $Z simeq tau_(<0) X$, 且该同构与从 $X$ 出发的映射相容.#footnote[(译注) 原文末式作 $tau_(>0) X$. 由左伴随的定义应为 $tau_(<0) X$.]
] <cor-derived-truncations>

#proof[
  回顾一下, 为了证明一个函子存在伴随, 只需逐个对象验证相应的泛性质, 函子性等即由泛性质自动给出.

  因此, 对于 @lem-connective-approximation 中的 $f: Y -> X$, 只需证明对任意 $A in Dcat(R)_(>=0)$, 下述映射为等价
  $ Map(A, Y) -> Map(A, X). $
  事实上, 由同调长正合列即知 $Z := cofib(f) in Dcat(R)_(<0)$. 对纤维序列 $Y -> X -> Z$ 应用 $Map(A, -)$, 由 @cor-derived-orthogonality 即得所求. 同理, 对任意 $B in Dcat(R)_(<0)$, 应用 $Map(-, B)$ 即得 $Map(Z, B) simeq Map(X, B)$, 故 $X -> Z$ 也满足所需的泛性质.
]

通过移位即可定义任意次数的#term("截断函子", "truncation functor"). 由上述泛性质, 它们之间有如下典范映射
$ dots.c -> tau_(<=n) -> tau_(<=n-1) -> dots.c, $
$ dots.c -> tau_(>=n+1) -> tau_(>=n) -> dots.c . $
这两列截断函子都是收敛的.#footnote[(译注) 原文第二列箭头的方向与右伴随的泛性质相反. 由 $Dcat(R)_(>=n+1) subset Dcat(R)_(>=n)$, 映射 $tau_(>=n+1) X -> X$ 典范地经由 $tau_(>=n) X$ 分解.]

#corollary[
  对任意 $X in Dcat(R)$, 均有典范同构
  $ X simeq lim_n tau_(<=n) X, quad X simeq colim_n tau_(>=-n) X. $
] <cor-truncation-convergence>

#proof[
  由 @lem-homology-detects-equivalences, 只需在同调上验证. 关键在于固定任意次数 $d$, 上述两列对象的第 $d$ 个同调群从某一项开始均稳定为 $H_d (X)$. 因此, 对于逆极限应用 Milnor 正合列, 对于余极限利用同调函子与滤过余极限交换, 即得所求.
]

这一结论十分有用. 借助它, 我们常常可以将关于任意 $X in Dcat(R)$ 的问题归结为同调集中在某个有界区间内的情形, 再逐次截断, 就可以进一步归结为同调集中在单一次数的情形.

顺便提一下, 若想在更一般的框架下理解上述关于截断函子的论证, 可以参阅 $t$-结构理论. Beilinson-Bernstein-Deligne 最早在三角范畴的框架下引入了这一概念 (见 _Astérisque_ 第 100 卷), 之后 Lurie 在 _Higher Algebra_ 中用稳定 $oo$-范畴的语言重新阐述了这一理论.

#remark[
  为了与上一讲 @rem-two-filtrations 中上链复形的典范滤过作比较, 需要注意本讲采用同调次数. 两种指标约定的关系如下.#footnote[(译注) 原文右端作 $tau^(>=-n)$. 由 $H_n = H^(-n)$, 同调次数 $>= n$ 对应于上同调次数 $<= -n$.]
  $ H_n = H^(-n), quad tau_(>=n) = tau^(<=-n). $
] <rem-homological-indexing>

既然可以利用截断函子将问题归结为同调集中在单一次数的情形, 一个自然的问题就是, 这样的对象究竟是什么?

#proposition[
  记 $Dcat(R)_0 subset Dcat(R)$ 为满足对任意 $d != 0$ 均有 $H_d (X) = 0$ 的对象 $X$ 所构成的全子范畴. 则函子
  $ H_0: Dcat(R)_0 -> Mod(R) $
  是 $oo$-范畴的等价, 其中右端为通常的 $R$-模范畴.
] <prop-derived-heart>

#proof[
  对任意 $X, Y in Dcat(R)_0$ 及 $d > 0$, 由 @cor-derived-orthogonality 及移位即知
  $ pi_(d)Map(X, Y) simeq [Sigma^d X, Y] = 0. $
  故 $Dcat(R)_0$ 等价于一个通常的范畴. 事实上, 它还是一个 Abel 范畴. 对于 $Dcat(R)_0$ 中的映射 $f: X -> Y$, 其核与余核分别为
  $ ker(f) simeq tau_(>=0) fib(f), quad coker(f) simeq tau_(<=0) cofib(f). $
  同时可见 $H_0$ 是正合函子, 且由 @lem-homology-limits 已知它与任意直和交换.

  此外, 对 @lem-connective-approximation 的证明中构造的映射 $Y_1 -> X$ 应用 $tau_(<=0)$ 即知, $Dcat(R)_0$ 中的任意对象 $X$ 都有如下形式的展示, 即有正合列
  $ plus.o.big_J gen -> plus.o.big_I gen -> X -> 0. $
  在 $Mod(R)$ 中, 取生成元 $R$ 也有同样的结论. 由于 $H_0$ 保持直和与余核, 且 $H_0 (gen) simeq R$, 为了比较两边的态射集, 只需证明 $gen$ 在 $Dcat(R)_0$ 中是紧射影对象. 这样一来, 两边的态射集就都由生成元的自同态环决定, 而这两个环按定义均为 $R^opp$.

  $gen$ 的紧性由假设即得. 为了证明射影性, 设 $X -> gen$ 为 $Dcat(R)_0$ 中的满射. 则其纤维 $F$ 仍属于 $Dcat(R)_0$, 且短正合列
  $ 0 -> F -> X -> gen -> 0 $
  由映射 $gen -> Sigma F$ 分类. 在同伦意义下, 这样的映射对应于
  $ [gen, Sigma F] simeq H_(-1) (F) = 0 $
  中的一个元素. 故该扩张由零映射分类. 由稳定 $oo$-范畴的一般性质, 零映射所分类的扩张即为分裂扩张, 从而 $X -> gen$ 有截面.
]

在本讲末尾的习题中, 你还将证明, 若将 $M, N in Mod(R)$ 视作 $Dcat(R)_0$ 中的对象, 则对任意 $d in ZZ$ 均有自然同构
$ [M, N]_d simeq Ext_R^(-d) (M, N). $
结合上述关于截断函子的讨论可见, $Dcat(R)$ 的性质与我们对 $R$-模导出范畴的预期完全一致. 事实上, 在许多问题中, 我们可以直接在 $Dcat(R)$ 中工作, 而不必考虑复形.

== 滤过对象与链复形

但是, 我们所关心的是 de Rham 上同调, 而 de Rham 上同调的一个基本特征就在于它按定义由一个自然的复形给出. 那么, 从 $oo$-范畴 $Dcat(R)$ 本身来看, 用一个复形表示其中的一个对象究竟意味着什么呢? 上一讲的讨论以及本讲的 @prop-connective-generation 已经给出了一些提示. 现在我们来详细说明这一点.

#definition[
  记 $ZZ_(<=)$ 为赋予通常偏序 $<=$ 的整数集. 所谓 $Dcat(R)$ 中的一个#term("滤过对象", "filtered object"), 即函子 $oo$-范畴 $Fun(ZZ_(<=), Dcat(R))$ 中的一个对象 $F$.

  若 $lim_n F(n) simeq 0$, 则称滤过 $F$ 是收敛的. 此时称 $F$ 收敛到
  $ F(oo) := colim_n F(n), $
  亦称 $F(oo)$ 为该滤过的底对象. 定义 $F$ 的第 $n$ 个#term("相伴分次项", "associated graded piece")为
  $ gr_n F := cofib(F(n-1) -> F(n)), $
  亦简记作 $F(n) / F(n-1)$.
] <def-derived-filtration>

#remark[
  上述定义看起来有些不对称. 我们要求极限为零, 而称滤过收敛到其余极限. 事实上, 两者的角色很容易互换. 定义函子
  $ G: ZZ_(>=) -> Dcat(R), quad n |-> cofib(F(-n) -> F(oo)), $
  则有
  $ F(oo) simeq lim_n G(n), quad colim_n G(n) simeq 0. $
  由此即可在收敛滤过及其对偶概念之间来回转换.
] <rem-dual-filtration>

现在我们就可以说明什么是复形了. 若想从更精细的角度来看待这个问题, 可以参阅 Bhatt-Morrow-Scholze 的文章 _Topological Hochschild homology and $p$-adic Hodge theory_ 中关于 Beilinson $t$-结构的讨论.

#proposition[
  设 $F: ZZ_(<=) -> Dcat(R)$ 为一个收敛滤过, 满足对任意 $n in ZZ$ 均有 $gr_n F in Dcat(R)_n$, 即 $gr_n F$ 的同调集中在第 $n$ 次. 记
  $ M_n := H_n (gr_n F) in Mod(R). $
  考虑纤维序列
  $ gr_(n-1) F -> F(n) / F(n-2) -> gr_n F $
  的分类映射 $partial_n: gr_n F -> Sigma gr_(n-1) F$. 对其应用 $H_n$, 即得映射
  $ d_n: M_n -> H_n (Sigma gr_(n-1) F) simeq M_(n-1). $
  则 $d^2 = 0$, 从而得到一个 $R$-模的链复形 $M_bullet$. 此外, 还有下述结论.

  + 对任意 $n in ZZ$, 均有典范同构 $H_n (F(oo)) simeq H_n (M_bullet)$.
  + 记 $Fun(ZZ_(<=), Dcat(R))_"cx"$ 为上述滤过所构成的全子范畴.#footnote[(译注) 原文此处及下文数处将指标范畴写作 $ZZ_(>=0)$. 由于考虑的是任意链复形, 此处应为 @def-derived-filtration 中的 $ZZ_(<=)$.] 则上述构造给出的函子
    $ Fun(ZZ_(<=), Dcat(R))_"cx" -> Ch(R), quad F |-> M_bullet $
    是 $oo$-范畴的等价, 其中右端为通常的 $R$-模的链复形范畴.
] <prop-complex-filtration>

#proof[
  我们不妨对区间 $[n, m] subset ZZ$ 的长度作归纳, 证明下述更精确的断言. 给定一个以 $[n, m]$ 为指标的滤过, 使其第 $k$ 个相伴分次项的同调集中在第 $k$ 次, 等价于给定一个集中在 $[n, m]$ 内的链复形. 这一等价由上述构造给出, 且 $F(m)$ 的同调与所得复形的同调一致. 这里约定 $F(n-1) = 0$. 由于对每个固定的次数, 同调群最终都会稳定, 故取极限即可由有限区间的情形得到一般情形.

  当 $n = m$ 时, 作适当的移位后, 这正是 @prop-derived-heart. 为了完成归纳, 我们需要说明如何将区间向左或向右延长一项. 两者的论证互为对偶, 故只考虑从 $[n, m]$ 延长到 $[n, m+1]$ 的情形.

  将滤过延拓到 $[n, m+1]$ 所需的额外数据, 等价于给定一个对象 $M_(m+1) in Mod(R) simeq Dcat(R)_0$ 以及纤维序列
  $ F(m) -> F(m+1) -> gr_(m+1) F $
  的分类映射
  $ Sigma^(m+1) M_(m+1) -> Sigma F(m). $
  由于 $Sigma^(m+1) M_(m+1) in Dcat(R)_(>=m+1)$, 故由截断函子的泛性质, 给定上述映射等价于给定映射
  $ Sigma^(m+1) M_(m+1) -> tau_(>=m+1) Sigma F(m). $
  由归纳假设中关于同调的断言, 右端的同调也集中在第 $m+1$ 次,#footnote[(译注) 原文在截断的目标中多出 $\/ F(n)$ 一项. 按此处的指标约定, 滤过始于 $F(n-1) = 0$, 故直接对 $Sigma F(m)$ 作截断.] 且
  $ H_(m+1) (Sigma F(m)) simeq H_m (F(m)) simeq ker(d_m colon M_m -> M_(m-1)). $
  因此, 再次应用 @prop-derived-heart, 给定上述数据恰好等价于给定一个 $R$-模同态
  $ M_(m+1) -> ker(d_m colon M_m -> M_(m-1)), $
  即为原复形添上一项, 且 $d_m d_(m+1) = 0$. 最后, 取上述纤维序列的同调长正合列, 即可验证关于同调的断言对延长后的复形仍成立.
]

#definition[
  定义函子 $abs(dot): Ch(R) -> Dcat(R)$ 为下述复合
  $ Ch(R) simeq Fun(ZZ_(<=), Dcat(R))_"cx" -> Dcat(R), $
  其中第一个函子为 @prop-complex-filtration 中所给等价的逆, 第二个函子为 $F |-> F(oo)$.
] <def-complex-realization>

当 $R = ZZ$ 时, 这就是上一讲末尾用到的函子 $Ch(ZZ) -> Dcat(ZZ)$. 用现在的语言来说, @prop-connective-generation 表明 $Dcat(R)_(>=0)$ 中的任意对象均可由一个集中在非负次的自由 $R$-模链复形表示.

不难验证函子 $abs(dot)$ 具有我们所期望的各种性质. 例如, 将链复形的同调次数上移一次对应于 $Dcat(R)$ 中的悬挂函子 $Sigma$. 对 $C$ 的朴素滤过逐项应用 $abs(dot)$, 即可恢复 $C$ 所对应的滤过对象 $F in Fun(ZZ_(<=), Dcat(R))_"cx"$. 对 $C$ 在 $Ch(R)$ 中的典范滤过逐项应用 $abs(dot)$, 则得到 $abs(C)$ 的典范滤过. 此外, 余纤维可以用映射锥来实现, 等等.

== 单纯 $R$-模的几何实现

下述例子就不那么显然了. 它是 Lurie 在 _Higher Algebra_ 中给出的 Dold-Kan 定理的 $oo$-范畴版本的一个推论.

#theorem[
  设 $M_bullet in Fun(Delta^opp, Mod(R))$ 为一个#term("单纯模", "simplicial module"). 与函子 $Mod(R) simeq Dcat(R)_0 arrow.r.hook Dcat(R)$ 复合, 即可将 $M_bullet$ 视作 $Dcat(R)$ 中的单纯对象. 定义 $Dcat(R)$ 中的一个滤过对象, 其第 $n$ 个滤过项为
  $ abs(M_bullet)_(<=n) := colim_(Delta_(<=n)^opp) M_bullet, $
  其中 $Delta_(<=n)$ 为单纯形范畴 $Delta$ 中由 $[k]$, $0 <= k <= n$ 所构成的全子范畴. 注意到该滤过的底对象为
  $ abs(M_bullet) := colim_n abs(M_bullet)_(<=n) simeq colim_(Delta^opp) M_bullet. $

  则上述滤过属于 $Fun(ZZ_(<=), Dcat(R))_"cx"$, 且在 @prop-complex-filtration 给出的等价下, 它所对应的 $R$-模链复形恰好是 $M_bullet$ 在 Dold-Kan 对应下的像, 即 $M_bullet$ 的#term("正规化链复形", "normalized chain complex").
] <thm-simplicial-realization>

单纯 $R$-模的余极限亦称为它的#term("几何实现", "geometric realization"). 由上述定理, 几何实现上最自然的滤过, 即按维数给出的滤过, 确实对应于一个链复形. 这是单纯形范畴的一个基本性质. 例如, 非空有限集 (不赋予序) 所构成的范畴与单纯形范畴一样, 也可用来给出同伦型以及导出范畴等的模型, 但是相应的结论并不成立. 这也正是我们用单纯形来定义拓扑空间的同调的根本原因.

此外, @thm-simplicial-realization 还说明, 在 Dold-Kan 对应下, 我们为函子 $abs(dot): Ch(R) -> Dcat(R)$ 所采用的记号与几何实现 (即沿 $Delta^opp$ 取余极限) 的通常记号相容.

#remark[
  正如经典情形中可对带滤过的复形构造谱序列一样, 对于 $Dcat(R)$ 中任意一个滤过对象 $F$, 也有相应的同调谱序列. 其 $E^1$ 页由各相伴分次项的同调给出, 即
  $ E^1_(p,q) = H_(p+q) (gr_p F). $
  若 $F$ 是收敛的, 则上述谱序列在 Boardman 的意义下条件收敛到其底对象的同调 $H_(p+q) (F(oo))$. (在实际应用中, 它通常确实收敛, 且这一点往往不难验证.)

  $E^1$ 页集中在横轴上这一条件恰好对应于 $F in Fun(ZZ_(<=), Dcat(R))_"cx"$. 此时横轴上的微分
  $ d^1: E^1_(p,0) -> E^1_(p-1,0) $
  给出的正是 $F$ 所对应的链复形. 这些结论均可由定义直接看出.
] <rem-derived-spectral-sequence>

#exercise[
  本题共 $4$ 问, 任选其中 $2$ 问完成即可. 在做第 $n$ 问时, 可以直接使用前 $n-1$ 问的结论.

  + 设 $M, N in Mod(R)$. 将它们视作 $Dcat(R)_0 subset Dcat(R)$ 中的对象, 构造自然同构
    $ [M, N]_d simeq Ext_R^(-d) (M, N). $
  + 设 $I in Mod(R)$ 为内射模, $X in Dcat(R)$. 证明
    $ [X, I] simeq Hom_R (H_0 (X), I). $
  + 证明 $Dcat(R)_(<=0)$ 中的任意对象均可由一个集中在非正同调次数的内射 $R$-模链复形表示. 即对任意 $X in Dcat(R)_(<=0)$, 存在这样的链复形 $I_bullet$ 以及同构 $abs(I_bullet) simeq X$.
  + 证明 $Dcat(R)$ 中的任意对象均可由一个 $R$-模链复形表示.
] <ex-derived-complexes>
