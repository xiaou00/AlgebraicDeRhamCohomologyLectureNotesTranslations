#import "/hakurei.typ": *
#import "/config/math.typ": *
#import "/config/diagrams.typ": *

#let sh = "sh"
#let an = "an"

= 复流形的 de Rham 理论

#text(size: 0.9em, fill: palette.muted)[
  译自 Dustin Clausen 的 #link("https://www.ihes.fr/~dustin/files/AlgebraicDeRham/Lec4.pdf")[Lecture 4: de Rham cohomology for complex manifolds] (2021/5/10).
]

== 全纯 de Rham 复形与 Poincaré 引理

现在我们回到 de Rham 上同调, 只是这一次要从实流形转向复流形. 这一变化可不小. 回顾一下, 对于$CC^n$ 的开集到 $CC^m$ 的开集的映射, 若它在定义域的每一点都复可微, 则它实际上无穷次复可微, 甚至是解析的. 换言之, 在每一点处它都有一个收敛的幂级数展开, 这里的收敛是指在以该点为中心的某个多圆盘上收敛. 满足上述等价条件的映射称为#term("全纯映射", "holomorphic map").

因此, 在实情形下, 从 $C^1$ 到 $C^oo$ 再到实解析, 我们可以考虑许多种不同的流形, 而到了复情形就只剩下一种了. 这也意味着, 对于同一个结论, 往往有好几种不同的证明方法. 譬如, 可以从分析的角度出发, 利用 Cauchy-Riemann 方程, 也可以从代数的角度出发, 利用幂级数展开. 复流形理论的趣味正在于它介乎分析与代数之间.

记复流形 $M$ 的#term("全纯 de Rham 复形", "holomorphic de Rham complex")为
$ Omega^bullet (M) = lr([Omega^0 (M) xto(d) Omega^1 (M) xto(d) Omega^2 (M) -> dots.c]). $
下述性质刻画了函子 $M |-> Omega^bullet (M)$.

+ $Omega^bullet (M)$ 是一个交换微分分次 $CC$-代数, 且关于 $M$ 具有反变函子性.
+ $Omega^0 (M)$ 与 $M$ 上的全纯函数环 $cal(O)(M)$ 关于 $M$ 自然同构.
+ 对任意复流形 $M$ 和任意 $k >= 0$, 定义在 $M$ 的开集上的预层 $U |-> Omega^k (U)$ 满足层条件.
+ 设 $U$ 是 $CC^n$ 的开子集, 坐标函数为 $z_1, dots.c, z_n in cal(O)(U)$. 此时有以下性质.
  #set enum(numbering: "(a)")
  + $Omega^1 (U)$ 是秩为 $n$ 的自由 $cal(O)(U)$-模, 以 $d z_1, dots.c, d z_n$ 为基.
  + 乘法映射 $Lambda^k_(cal(O)(U)) Omega^1 (U) -> Omega^k (U)$ 是同构. 特别地, 后者是秩为 $binom(n, k)$ 的自由模, 以满足 $1 <= i_1 < dots.c < i_k <= n$ 的 $d z_(i_1) dots.c d z_(i_k)$ 为基. 当 $k > n$ 时, $Omega^k (U) = 0$.
  + 对任意 $f in cal(O)(U)$, 有 $d f = (partial_1 f) d z_1 + dots.c + (partial_n f) d z_n$.#footnote[(译注) 原文在 (a) 中作 $Omega^1 (M)$, 在 (c) 中作 $d x_i$. 依此处的开集及坐标, 分别改为 $Omega^1 (U)$ 和 $d z_i$.]

和第一讲一样, 不难看出上述条件唯一地确定了 de Rham 复形. 这些条件之所以相容, 仍然归结为多元微积分中的三个基本定理. 由混合偏导数相等即得 $d^2 = 0$, 由乘积的求导法则可验证 cdga 的公理, 而链式法则则保证了上述借助坐标给出的描述确实具有函子性.

一点 $ast$ 的 de Rham 复形就是集中在第 $0$ 次的 $CC$. 因此, 对于任意复流形 $M$, 沿 $M -> ast$ 拉回即得复形之间的自然比较映射
$ CC -> Omega^bullet (M). $
和实情形一样, 这无非是说常值函数的微分为零.

我们仍然有 Poincaré 引理. 不过, 这一次仅以 $CC^n$ 作为局部模型就不够了, 这是因为单位开圆盘 $D subset CC$ 与 $CC$ 并不双全纯等价. 好在 $CC^n$ 中的每一点都有一组由#term("多圆盘", "polydisk")构成的邻域基, 其中多圆盘就是 $CC$ 中若干个开圆盘的积, 各个圆盘的半径可以不同. 通过平移和伸缩, 任意开圆盘都与 $D$ 双全纯等价. 因此, 在 $n$ 维复流形的每一点处, 与 $D^n$ 双全纯等价的开邻域构成一组邻域基. 这就引出了 Poincaré 引理在复情形下的表述.

#lemma(title: [全纯 Poincaré 引理])[
  设 $M = D^n$ 为多圆盘. 则复形之间的比较映射
  $ CC -> Omega^bullet (D^n) $
  为拟同构.
] <lem-holomorphic-poincare>

#proof[
  为了少写一些指标, 我们仍用 @lem-poincare 中的张量积技巧. 赋予 $CC$-向量空间 $cal(O)(D^n)$ 以函数及其各阶偏导数在紧集上一致收敛的拓扑, 就得到一个 Fréchet 空间.#footnote[有趣的是, 复情形下各阶可微性的等价性也反映在这个拓扑上. 只要求函数本身在紧集上一致收敛, 所得拓扑就已相同. 事实上, 任意紧集都包含在某个更大的紧集的内部. 由 Cauchy 积分公式, 函数在大紧集上的界给出了各阶偏导数在小紧集上的界. 也可以在幂级数的系数序列上选取一族范数, 使其给出相应的收敛条件.] 此时 Schwartz 核定理仍然成立, 即对完备化射影张量积有
  $ cal(O)(D^n) hat(tens)_CC cal(O)(D^m) simeq cal(O)(D^(n+m)). $
  #block(width: 100%, breakable: false)[
    比较由坐标函数给出的基即知
    $ Omega^bullet (D^n) hat(tens)_CC Omega^bullet (D^m) simeq Omega^bullet (D^(n+m)). $
  ]

  因此, 只需将 $Omega^bullet (D)$ 写成 $CC[0]$ 与一个可缩的零调复形的直和. 事实上, 记 $cal(O)(D)_0 := lr({f in cal(O)(D) : f(0) = 0})$, 则它是常值函数所构成的子空间的一个直和补, 从而
  $ Omega^bullet (D) &= lr([cal(O)(D) xto(d / d z) cal(O)(D)]) \
    &simeq lr([CC -> 0]) plus.o lr([cal(O)(D)_0 xto(d / d z) cal(O)(D)]). $
  后一个直和项中的微分为同构. 事实上, 对任意 $g in cal(O)(D)$, 从 $0$ 到 $z$ 对 $g$ 作积分即得其在 $cal(O)(D)_0$ 中的原像. 也可以将 $g$ 在原点处的幂级数展开逐项积分, 并注意到所得幂级数在单位开圆盘内仍然收敛.
]

由于多圆盘构成一组拓扑基, 我们立即得到下述推论.

#corollary[
  对于任意复流形 $M$, 比较映射 $underline(CC) -> Omega^bullet$ 在各次上同调预层的层化上诱导同构, 即 $Omega^bullet$ 是常值层 $underline(CC)$ 的一个解消.
] <cor-holomorphic-resolution>

== Hodge-de Rham 谱序列

到这里为止, 复情形与实情形并无太大区别. 不过接下来就大不相同了. 由 @cor-holomorphic-resolution 及 @prop-resolution-spectral-sequence 即得谱序列
$ E_1^(p,q) = H^q (M; Omega^p) ==> H^(p+q) (M; underline(CC)). $

回顾一下这个谱序列的构造. 按上一讲的记号, $M$ 上的 $CC$-向量空间预层的复形 $C^bullet$ 的超上同调为
$ bold("R")Gamma(M; C^bullet) := Gamma(M; abs(C^bullet)^sh) in Dcat(CC). $
即逐个开集应用 @def-complex-realization 中的函子 $abs(dot)$, 再作层化并取整体截面.#footnote[(译注) 原文此处考虑任意 Abel 群预层的复形, 此时超上同调取值于 $Dcat(ZZ)$. 为使其取值于 $Dcat(CC)$, 这里考虑 $CC$-向量空间预层的复形.]

超上同调是从通常的预层复形范畴到 $oo$-范畴 $Dcat(CC)$ 的函子. 它将短正合列映为纤维序列, 将在各次上同调预层的层化上诱导同构的映射映为同构. (下有界情形见 @cor-sheafification-equivalence, 一般情形可用 @ex-covering-dimension.)

#block(width: 100%, breakable: false)[
  因此, 由 @cor-holomorphic-resolution 即得
  $ bold("R")Gamma(M; underline(CC)) simeq bold("R")Gamma(M; Omega^bullet). $
]
#block(width: 100%, breakable: false)[
  对全纯 de Rham 复形的朴素滤过取超上同调, 就得到左端的一个递减滤过
  $ F^(>=p) bold("R")Gamma(M; underline(CC)) := bold("R")Gamma(M; F^(>=p) Omega^bullet). $
]
其第 $p$ 个相伴分次项, 即 $F^(>=p+1) -> F^(>=p)$ 的余纤维, 由下式给出
$ gr_F^p bold("R")Gamma(M; underline(CC)) simeq bold("R")Gamma(M; Omega^p [-p]) simeq bold("R")Gamma(M; Omega^p) [-p]. $
这里沿用第一讲 @rem-two-filtrations 中上链复形的次数约定.#footnote[(译注) 原文此处作 $Sigma^p Omega^p$, 下文又作 $Omega^p [p]$. 朴素滤过的第 $p$ 个相伴分次项是集中在上同调次数 $p$ 的 $Omega^p$, 故应为 $Omega^p [-p]$.]

现在对上述滤过对象取谱序列 (见 @rem-derived-spectral-sequence, 一般的构造可参见 Lurie 的 _Higher Algebra_ 中关于带 $t$-结构的稳定 $oo$-范畴的讨论), 就得到开头所说的谱序列
$ E_1^(p,q) = H^q (M; Omega^p) ==> H^(p+q) (M; underline(CC)), $
称为#term("Hodge-de Rham 谱序列", "Hodge-de Rham spectral sequence").

在实情形下, $E_1$ 页的非零项全部集中在 $q = 0$ 这一行. 在复情形下, 一般来说就不再如此了. 为了研究这一谱序列, 我们自然要考察复流形上向量丛的上同调. 幸运的是, 关于这个问题有许多精彩的定理.

以下说到复流形上的向量丛, 总是指#term("全纯向量丛", "holomorphic vector bundle"). 换言之, 选定局部平凡化后, 其粘合数据由全纯映射 $U_i inter U_j -> GL_n (CC)$ 给出. 记 $cal(O)$ 为全纯函数层. 取全纯截面就给出了全纯向量丛范畴与有限秩局部自由 $cal(O)$-模层范畴之间的等价. 以下我们总是将向量丛视作这样的层. 各个 $Omega^p$ 就是最基本的例子.

对于任意 (仿紧的) 复流形, 向量丛的上同调有下述一般性的界. 由于它是所谓的#term("Dolbeault 解消", "Dolbeault resolution")的直接推论, 想来这一结果应归功于 Dolbeault.

#theorem[
  设 $M$ 为复维数为 $d$ 的复流形, $E$ 为 $M$ 上的向量丛. 则对任意 $q > d$, 均有
  $ H^q (M; E) = 0. $
] <thm-dolbeault-vanishing>

这里 $d$ 为复维数, 故 $M$ 的实维数为 $2d$, 这也是 $M$ 及其任意非空开子集的覆盖维数. 因此, 由 @ex-covering-dimension, $M$ 上任意 Abel 群层的上同调在次数 $> 2d$ 时均为零. 对于全纯向量丛, 我们将这个上界减小了一半. 在光滑实流形上, 借助光滑截断函数甚至可以将这个上界降到 $0$ (见 @lem-smooth-acyclic). 不过我们马上就会看到, 在复情形下第 $d$ 次上同调确实可能非零, 因而上述界是最优的.

现在我们可以很直观地描述 Hodge-de Rham 谱序列的 $E_1$ 页了. 由于 de Rham 复形的长度为 $d$, 故只有当 $0 <= p <= d$ 时 $H^q (M; Omega^p)$ 才可能非零. 由 @thm-dolbeault-vanishing, 对于 $q$ 也有同样的限制. 于是 $E_1$ 页的非零项都落在正方形 $0 <= p, q <= d$ 内. 这也就重新证明了 $M$ 的 $CC$ 系数上同调集中在第 $0$ 次到第 $2d$ 次.

例如, 当 $d = 2$ 时, 将 $E_1$ 页及其微分写出来就是
$ mat(delim: #none, column-gap: #0.8em,
  H^2 (M; cal(O)), ->, H^2 (M; Omega^1), ->, H^2 (M; Omega^2);
  H^1 (M; cal(O)), ->, H^1 (M; Omega^1), ->, H^1 (M; Omega^2);
  H^0 (M; cal(O)), ->, H^0 (M; Omega^1), ->, H^0 (M; Omega^2)
). $

回到一般的情形, 看一看这个正方形的右上角. 由于总次数为 $2d$ 的项只有一个, 且没有非零微分从该项出发, 故总有满射
$ H^d (M; Omega^d) ->> H^(2d) (M; underline(CC)). $
这就是谱序列的一个#term("边缘映射", "edge map"). 若 $M$ 紧且连通, 则右端为一维 $CC$-向量空间. (注意复流形总是有典范定向的, 因为双全纯的坐标变换保持定向.) 特别地, $H^d (M; Omega^d) != 0$, 这就验证了我们刚才的断言. 对于紧复流形, 实际上还可以说得精确得多.

== 紧复流形上的向量丛与 Serre 对偶

首先是 Cartan-Serre 定理.

#theorem(title: [Cartan-Serre 定理])[
  设 $M$ 为紧复流形, $E$ 为 $M$ 上的向量丛. 则对任意 $q >= 0$, $H^q (M; E)$ 均为有限维 $CC$-向量空间.
] <thm-cartan-serre>

这一点与实情形大不相同. 在紧光滑实流形上, 向量丛的上同调在 $q > 0$ 时均为零, 而在 $q = 0$ 时, 所得的整体截面空间通常是一个很大的无穷维 Fréchet 空间. 另一方面, 对于紧复流形, 各个 $H^q (M; Omega^p)$ 构成一个谱序列的 $E_1$ 页, 而它所收敛到的 $H^(p+q) (M; underline(CC))$ 由紧性也是有限维的. 因此, 尽管在实情形下只有第一个微分可能非零, 在复情形下却可能有许多非零的微分, 从维数上看, 复情形的 $E_1$ 页反倒离最终的答案更近一些.

事实上, 利用 @thm-cartan-serre, 我们还可以证明某些微分必为零, 而这一点仅从谱序列的形式是看不出来的.

#corollary[
  设 $M$ 为紧复流形. 则 $cal(O)(M) = CC^(pi_0(M))$, 即 $M$ 上的全纯函数都是局部常值函数. 特别地, 若 $M$ 连通, 则 $cal(O)(M) = CC$. 因此, Hodge-de Rham 谱序列中从 $(0, 0)$ 出发的所有微分均为零.
] <cor-compact-holomorphic-functions>

#proof[
  由 @thm-cartan-serre, $cal(O)(M) = H^0 (M; cal(O))$ 是有限维交换 $CC$-代数. 由于函数环中没有非零的幂零元, 故它同构于有限个 $CC$ 的直积. 特别地, $cal(O)(M)$ 作为向量空间由幂等元张成. 然而幂等函数只能取值 $0$ 和 $1$, 故必为局部常值函数. 因此, 从 $(0, 0)$ 出发的第一个微分为零, 而其余微分由次数的缘故均为零.
]

再来看 Serre 对偶定理能告诉我们些什么.

#theorem(title: [Serre 对偶])[
  设 $M$ 为复维数为 $d$ 的连通紧复流形. 则边缘映射
  $ H^d (M; Omega^d) -> H^(2d) (M; underline(CC)) simeq CC $
  是同构. 此外, 对任意向量丛 $E$ 及 $q >= 0$, 下式给出#term("完美配对", "perfect pairing")
  $ H^q (M; E) tens_CC H^(d-q) (M; E^or tens_(cal(O)) Omega^d) -> H^d (M; Omega^d) simeq CC. $
] <thm-serre-duality>

第一个断言等价于说, 谱序列中所有以 $(d, d)$ 为终点的微分均为零. (事实上, 由次数的缘故, 只有第一个微分可能非零, 故只需说 $H^d (M; Omega^(d-1)) -> H^d (M; Omega^d)$ 为零即可.)

那么, 第二个断言对于#term("Hodge 上同调群", "Hodge cohomology group") $H^q (M; Omega^p)$ 又意味着什么呢? 注意到乘法给出了完美配对
$ Omega^p tens_(cal(O)) Omega^(d-p) -> Omega^d, $
故 $(Omega^p)^or tens_(cal(O)) Omega^d simeq Omega^(d-p)$. 由 Serre 对偶即得
$ H^q (M; Omega^p)^or simeq H^(d-q) (M; Omega^(d-p)). $
在 Hodge-de Rham 谱序列的 $E_1$ 页上, 这就是说, 关于上述正方形的中心对称的两项互为对偶.#footnote[(译注) 原文称这一对偶为沿直线 $p+q=d$ 的反射. 由上式可见, 这里的对应为 $(p,q) |-> (d-p,d-q)$, 即绕正方形的中心旋转 $180 degree$.]

事实上, 整个谱序列上都有一个对偶配对, 它在极限处给出的正是拓扑上同调 $H^ast (M; underline(CC))$ 上的 Poincaré 对偶. 我们将在讨论代数 de Rham 上同调时再来仔细考察这一现象.

== Hodge-de Rham 谱序列的退化与 Hodge 分解

说到这里, 我们也许会乐观地猜想, 只要 $M$ 是紧复流形, 所有的微分就都为零. 这一猜想一般而言并不成立. 不过, 由 Hodge 理论中的下述定理, 在许多我们感兴趣的情形下, 它确实成立.

#block(width: 100%, breakable: false)[
  #theorem[
    设 $M$ 为容许 Kähler 度量的紧复流形. 则 Hodge-de Rham 谱序列
    $ E_1^(p,q) = H^q (M; Omega^p) ==> H^(p+q) (M; underline(CC)) $
    在 $E_1$ 页退化. 因此, 它在拓扑上同调 $H^ast (M; underline(CC))$ 上诱导的典范递减滤过 $F^(>=p)$, 即#term("Hodge 滤过", "Hodge filtration"), 具有如下相伴分次项
    $ F^(>=p) H^k (M; underline(CC)) / F^(>=p+1) H^k (M; underline(CC)) simeq H^(k-p) (M; Omega^p). $
  ] <thm-hodge-de-rham-degeneration>
]

注意, 复流形之间的全纯映射经拉回诱导谱序列之间的映射, 故上同调上的 Hodge 滤过也具有函子性. 我们对全纯映射与 Kähler 度量之间的相容性没有任何要求. 这里用到度量的地方仅在于它的存在保证了谱序列的退化.

#term("Kähler 流形", "Kähler manifold")的例子很多. 对我们而言最重要的例子是光滑复射影代数簇的解析化. 事实上, 只需将 $PP^n (CC)$ 上的 Fubini-Study 度量限制到该子流形上, 就得到一个 Kähler 度量. 此外还有许多别的例子. 譬如, 设 $Lambda$ 为 $CC^d$ 中的格, 则#term("复环面", "complex torus") $CC^d / Lambda$ 从 $CC^d$ 继承的典范平坦度量也是 Kähler 度量. (当 $d >= 2$ 时, 大多数复环面都不是代数簇, 因而这确实给出了另一类例子.)

在 $E_1$ 页退化是说, 从 $E_1$ 页开始, 每一页上每一项的微分都为零. 但是, 一想到要研究譬如第 $7$ 页上的微分, 就不免令人望而生畏. 那么, 退化究竟意味着什么呢?

其实完全可以不用谱序列的语言来表述这一性质. 为简化记号, 令
$ K := bold("R")Gamma(M; underline(CC)), quad F^(>=p) K := bold("R")Gamma(M; F^(>=p) Omega^bullet). $
我们在 $Dcat(CC)$ 中用 $K$ 计算 $M$ 的拓扑上同调, 而 $K$ 上的 Hodge 滤过则由 de Rham 复形的朴素滤过取超上同调而得. 所谓退化, 就是说对任意 $p$, 纤维序列
$ F^(>=p+1) K -> F^(>=p) K -> bold("R")Gamma(M; Omega^p) [-p] $
在每一次上同调上均给出短正合列
$ 0 -> H^k (F^(>=p+1) K) -> H^k (F^(>=p) K) -> H^(k-p) (M; Omega^p) -> 0. $
换言之, 相应的上同调长正合列中的边界映射均为零.#footnote[(译注) 原文在这两个序列中作 $F^(<=p)$ 及 $F^(<=p+1)$. 此处用的是前面定义的递减滤过, 故应分别为 $F^(>=p)$ 及 $F^(>=p+1)$.]

从本质上说, 这意味着 $K$ 上的 Hodge 滤过与其典范滤过相容, 从而在典范滤过的各个相伴分次项上, 也就是在 $M$ 的各次拓扑上同调群上, 诱导了相应的滤过.

此外, 在我们所考虑的情形下, 由于 $E_1$ 页是有限维的, 故谱序列的退化只需数一数维数就能判定.

#block(width: 100%, breakable: false)[
  记第 $k$ 个#term("Betti 数", "Betti number")及#term("Hodge 数", "Hodge number")分别为
  $ h^k := dim_CC H^k (M; underline(CC)), quad h^(p,q) := dim_CC H^q (M; Omega^p). $
  则谱序列在 $E_1$ 页退化当且仅当对任意 $k$ 均有
  $ h^k = sum_(p+q=k) h^(p,q). $
]
事实上, 任意一个非零的微分都会使相应各项在下一页上的维数减小, 从而使得相应的 Betti 数严格小于右端的和.

关于 Hodge-de Rham 谱序列的退化还有一个十分重要的补充, 即 Hodge 分解. 为了说明这一点, 注意 $bold("R")Gamma(M; underline(CC))$ 还带有额外的结构. 事实上, 对整系数同调类取整数值的上同调类在 $H^k (M; underline(CC))$ 中构成了一个整格. 我们暂且只保留实系数上同调, 这等价于只记住由 $CC$ 上的复共轭诱导的复共轭作用. 于是, 在 $H^ast (M; underline(CC))$ 上又得到了一个滤过, 即原来那个滤过的复共轭.

#theorem(title: [Hodge 分解])[
  设 $M$ 为容许 Kähler 度量的紧复流形. 则在每个上同调群 $H^k (M; underline(CC))$ 上, Hodge 滤过 $F^(>=p)$ 与其复共轭 $overline(F^(>=p))$ 彼此相对, 从而给出一个典范的直和分解
  $ H^k (M; underline(CC)) simeq plus.o.big_(p+q=k) H^q (M; Omega^p). $
  称之为#term("Hodge 分解", "Hodge decomposition").
] <thm-hodge-decomposition>

两个长度相同的滤过彼此相对是什么意思呢? 这里有一件有趣的线性代数事实. 设向量空间 $V$ 带有一个长度为 $n$ 的递减滤过
$ V = F^0 supset F^1 supset dots.c supset F^n = 0. $
给定这个滤过的一个分裂, 从而得到 $V$ 的一个直和分解, 等价于给定另一个长度为 $n$ 的递减滤过 $G$, 使得 $F$ 和 $G$ 构成一对#term("相对滤过", "opposed filtrations"), 即
$ F^i plus.o G^(n-i) = V, quad 0 <= i <= n. $
事实上, 此时第 $i$ 个直和项就是 $F^i inter G^(n-i-1)$.#footnote[也可以考虑 $GL(V)$ 中相应的稳定子. 滤过的稳定子是一个抛物子群, 选定分裂就将它约化到一个 Levi 子群. 因此, 给定一个抛物子群, 指定它的一个 Levi 子群等价于指定一个与它相对的抛物子群. 在与分裂相适应的基下, 这两个抛物子群分别由分块上三角矩阵和分块下三角矩阵构成.]

应用于 $V = H^k (M; underline(CC))$ 时, 取 $n = k+1$. 因此, 对于 $p+q=k$, 我们可以将 Hodge 分解中的各个直和项写成
$ H^(p,q) (M) := F^(>=p) inter overline(F^(>=q)) simeq H^q (M; Omega^p). $
为了得到一个分解, 恰好需要两个滤过, 而复数域也恰好有两个连续自同构, 即恒等映射和复共轭, 这实在是件奇妙的事. 此外, 由于这两个滤过互为复共轭, 它们的各个滤过项以及相伴分次项的维数分别相等. 特别地, 复共轭交换 $H^(p,q) (M)$ 和 $H^(q,p) (M)$. 故对于紧 Kähler 流形, 除了由 Serre 对偶给出的对称性
$ h^(p,q) = h^(d-p,d-q) $
以外, 我们还有#term("Hodge 对称性", "Hodge symmetry")
$ h^(p,q) = h^(q,p). $

== 椭圆曲线的周期

上述退化定理及分解定理赋予紧 Kähler 流形的上同调以十分丰富的结构, 从中可以读出许多关于流形本身的信息. 举一个最简单的例子. 对于一维复环面, 也就是椭圆曲线, 利用这些数据竟然可以完全恢复原来的椭圆曲线!

我们来看一看椭圆曲线 $E$ 的 Hodge 上同调群 $H^q (E; Omega^p)$. 由于 $E$ 是一维的, 只有双次数为 $(0,0)$, $(1,0)$, $(0,1)$ 和 $(1,1)$ 的四项可能非零. 和一般的连通紧复流形一样, 在 $(0,0)$ 和 $(1,1)$ 两处, 所得的上同调群均为 $CC$.

另一方面, 万有覆盖 $CC -> E$ 上的微分形式 $d z$ 在平移下不变, 故下降为 $E$ 上一个处处非零的全纯 $1$-形式. 因此 $Omega^1 simeq cal(O)$, 从而 $E_1$ 页的两列同构. 于是这四个上同调群都同构于 $CC$.

和任意紧 Riemann 曲面一样, 此处 Hodge-de Rham 谱序列的退化是显然的, 而第 $0$ 次和第 $2$ 次上同调上的 Hodge 分解也是显然的.#footnote[(译注) 原文前后两处均作 Hodge 分解定理. 由上下文可知, 前一处指退化定理. 事实上, $E_1$ 页上仅有的两个可能非零的微分, 一个从 $(0,0)$ 出发, 另一个以 $(1,1)$ 为终点, 前面已经证明了它们均为零.] 然而在第 $1$ 次上同调上, Hodge 分解
$ H^1 (E; underline(CC)) = H^(1,0) (E) plus.o H^(0,1) (E), quad H^(0,1) (E) = overline(H^(1,0) (E)) $
却给出了一个实质性的结论. 它告诉我们, 一个非零的全纯 $1$-形式 $omega$ 不可能代表一个实上同调类. 事实上, 若它的上同调类在复共轭下不变, 则它就同时属于上述两个直和项.

换言之, 取 $H_1 (E; ZZ)$ 的一组基 $gamma_1, gamma_2$, 则 $omega$ 的两个#term("周期", "period")
$ integral_(gamma_1) omega, quad integral_(gamma_2) omega $
中至少有一个不是实数. 由于还可以将 $omega$ 乘以任意非零复数, 这实际上是说, 上述两个周期在 $RR$ 上线性无关.

#block(width: 100%, breakable: false)[
  因此, 将边缘映射 $H^0 (E; Omega^1) -> H^1 (E; underline(CC))$ 对偶化所得到的映射
  $ H_1 (E; CC) -> H^0 (E; Omega^1)^or, quad gamma |-> lr((omega |-> integral_gamma omega)) $
  将 $H_1 (E; ZZ)$ 嵌入为 $H^0 (E; Omega^1)^or simeq CC$ 中的一个满格. 取商便恢复了椭圆曲线
  $ E simeq H^0 (E; Omega^1)^or / H_1 (E; ZZ). $
]

由此可见, 椭圆曲线的模问题与它的第 $1$ 次上同调上由 Hodge 理论给出的全部结构 (包括整格) 的模问题是一样的. 即使对于更复杂的复流形, 上同调上所得的这种#term("Hodge 结构", "Hodge structure")也蕴含着大量关于模的信息.

== Stein 流形

本讲最后我们来谈一谈 Stein 流形. 和紧复流形相比, 这一类复流形的许多性质倒是更接近光滑实流形. Stein 流形的定义有许许多多种, 要证明这些定义彼此等价, 足以写成一本书了. 这里我们采用一个最朴素的定义.

#definition[
  若复流形 $M$ 与某个 $CC^n$ 的闭复子流形双全纯等价, 则称 $M$ 为一个#term("Stein 流形", "Stein manifold").
] <def-stein-manifold>

如果你熟悉实流形, 也许会问, 这究竟对 $M$ 施加了什么限制呢? 毕竟任意光滑实流形都可以嵌入某个 $RR^d$ 中成为一个闭子流形. 然而一个紧的 Stein 流形只能由有限个点组成. 事实上, 由 @cor-compact-holomorphic-functions, 从紧复流形到 $CC^n$ 的任意全纯映射均为局部常值映射. 若这样的映射是嵌入, 则流形只能是有限个点.

另一方面, Stein 流形的例子也很多.

+ 设 $X$ 为 $CC$ 上的光滑仿射代数簇, 则它的解析化 $X^an$ 为 Stein 流形. 事实上, 我们有代数簇的闭嵌入 $X arrow.r.hook AA_CC^n$, 故 $X^an$ 在 $CC^n$ 中由有限个多项式的公共零点给出, 且满足 Jacobi 判别准则.
+ 两个 Stein 流形的积仍为 Stein 流形, Stein 流形的任意闭复子流形也是 Stein 流形. 这由定义即得.
+ 若复流形 $M$ 的两个开子集 $U, V$ 均为 Stein 流形, 则 $U inter V$ 也是 Stein 流形. 这是因为沿对角嵌入 $M arrow.r.hook M times M$ 可以将 $U inter V$ 等同于 $U times V$ 与对角线的交, 再应用上一条即可.
+ 任意多圆盘都是 Stein 流形. 这一点可就不那么显然了, 毕竟我们需要设法把一个开嵌入换成一个闭嵌入. 事实上, 任意非紧 Riemann 曲面都是 Stein 流形, 这一点同样不显然. 特别地, 单位开圆盘是 Stein 流形, 从而任意多圆盘都是 Stein 流形.
+ 由以上两条, 任意复流形都有一组由 Stein 开集构成的拓扑基, 且这组基对有限交封闭. 这使得我们可以通过局部到整体的论证, 将一般复流形上的问题归结到 Stein 流形的情形.

关于 Stein 流形上向量丛的上同调, 最重要的结果是 Cartan 定理 B.

#theorem(title: [Cartan 定理 B])[
  设 $M$ 为 Stein 流形, $E$ 为 $M$ 上的向量丛. 则对任意 $q > 0$, 均有
  $ H^q (M; E) = 0. $
] <thm-cartan-b>

特别地, 和实流形的情形一样, Hodge-de Rham 谱序列的 $E_1$ 页集中在 $q = 0$ 这一行. 因此, 只需对全纯 de Rham 复形取整体截面, 就可以计算拓扑上同调.

#corollary[
  设 $M$ 为 Stein 流形. 则在 $Dcat(CC)$ 中有典范同构
  $ bold("R")Gamma(M; underline(CC)) simeq abs(Omega^bullet (M)). $
] <cor-stein-de-rham>

这一结论有很具体的含义. 譬如, $M$ 上的一个全纯闭 $1$-形式 $omega$ 有原函数 $f in cal(O)(M)$ 当且仅当对任意 $gamma in H_1 (M; ZZ)$ 都有 $integral_gamma omega = 0$.

#example[
  设 $M = CC^times$ 为去掉原点的复平面. 用处处非零的整体 $1$-形式 $d z$ 将余切丛平凡化, 即知全纯函数 $g in cal(O)(CC^times)$ 有原函数当且仅当沿绕原点一周的闭路对 $g d z$ 的积分为零. 这当然是复分析中十分熟悉的结论.

  也可以直接利用 Laurent 级数计算全纯 de Rham 复形的上同调. 除了 $z^(-1)$ 项以外, 其余各项均可逐项积分得到单值的原函数. 因此第 $1$ 次上同调是一维的, 由 $d z / z$ 的上同调类生成.
] <ex-punctured-complex-plane>

另一方面, 和实流形的情形一样, Stein 流形的 de Rham 复形的各项通常都是无穷维的, 因而在取上同调时要靠微分消去许多项. (许多 Stein 流形虽然不紧, 却有有限维的拓扑上同调, 例如光滑仿射代数簇的解析化就是如此.)

Stein 流形理论中还有一个与 Cartan 定理 B 密切相关的主题, 即只要知道整体截面, 就可以恢复我们所关心的全部信息. 例如, 我们有下述由 Forster 证明的 Serre-Swan 定理的类似物.

#theorem(title: [Forster 定理])[
  设 $M$ 为 Stein 流形. 则取整体截面 $E |-> E(M)$ 给出了 $M$ 上的全纯向量丛范畴与有限生成射影 $cal(O)(M)$-模范畴之间的等价.
] <thm-forster>

由此以及其他许多结果都可以看出, Stein 流形上的全纯函数环在很大程度上决定了整个流形. 因此, 在复流形的世界中, Stein 流形也扮演着仿射概形的角色.

#exercise[
  + 设 $X = CC^2 without {(0,0)}$. 利用由两个 Stein 开集 $U = CC^times times CC$ 和 $V = CC times CC^times$ 构成的开覆盖, 计算 $H^q (X; cal(O))$. 由此推出 $X$ 不是 Stein 流形.
  + 考虑群 $ZZ$ 在 $X$ 上的作用
    $ k dot (a,b) = (2^k a, 2^k b). $
    相应的商流形称为#term("Hopf 曲面", "Hopf surface"). 计算 Hopf 曲面的拓扑上同调和 Hodge 上同调, 并由此推出, 对于 Hopf 曲面, Hodge-de Rham 谱序列在 $E_1$ 页退化, 但 Hodge 分解不成立.
] <ex-hopf-surface>
