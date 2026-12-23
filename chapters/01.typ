#import "/hakurei.typ": *
#import "/config/math.typ": *
#import "/config/diagrams.typ": *

= 实流形的 de Rham 理论

#text(size: 0.9em, fill: palette.muted)[
  译自 Dustin Clausen 的 #link("https://www.ihes.fr/~dustin/files/AlgebraicDeRham/Lec1.pdf")[Lecture 1: de Rham cohomology of real manifolds] (2021/7/22).
]

== de Rham 定理

该课程主要讨论的是代数 de Rham 上同调. 但是为了说明研究它的动机以及交代历史背景, 我们不妨先从光滑实流形的 de Rham 上同调讲起.

先回顾一下流形 $M$ 的#term("de Rham 复形", "de Rham complex"), 记作
$ Omega^bullet (M) = lr([Omega^0 (M) xto(d) Omega^1 (M) xto(d) Omega^2 (M) -> dots.c]). $
下述性质刻画了函子 $M |-> Omega^bullet (M)$.

+ $Omega^bullet (M)$ 是一个交换微分分次代数 (即 cdga), 且 $Mfd^opp -> cdga_RR^(>=0), M |-> Omega^bullet (M)$ 是反变函子.
+ $Omega^0 (M)$ 与 $M$ 上的光滑实值函数环 $C^oo (M)$ 关于 $M$ 自然同构.
+ 对任意流形 $M$ 和任意 $k >= 0$, 定义在 $M$ 的开集上的预层 $U |-> Omega^k (U)$ 满足层条件.
+ 设 $U$ 是 $#R^n$ 的开子集, 坐标函数为 $x_1, dots.c, x_n in C^oo (U)$. 此时有以下性质.
  #set enum(numbering: "(a)")
  + $Omega^1 (U)$ 是秩为 $n$ 的自由 $C^oo (U)$-模, 以 $d x_1, dots.c, d x_n$ 为基.#footnote[(译注) 原文此处作 $Omega^1 (M)$, 按上下文应为 $Omega^1 (U)$.]
  + 乘法映射 $Lambda^k_(C^oo (U)) Omega^1 (U) -> Omega^k (U)$ 是同构. 特别地, 后者是秩为 $binom(n, k)$ 的自由模, 以所有满足 $1 <= i_1 < dots.c < i_k <= n$ 的 $d x_(i_1) dots.c d x_(i_k)$ 为基. 当 $k > n$ 时, $Omega^k (U) = 0$.
  + 对任意 $f in C^oo (U)$, 有 $d f = (partial_1 f) d x_1 + dots.c + (partial_n f) d x_n$.

由这些性质可以看出, 只要知道第一个微分 $C^oo (M) -> Omega^1 (M)$, 利用 Leibniz 法则就能完全确定复形中的其余微分. 等式 $d^2 = 0$ 的实质是混合偏导数相等定理. 至于 $C^oo (M)$ 的反变函子性之所以能延拓到整个 cdga $Omega^bullet (M)$, 其根本原因是多元函数的链式法则. 这尤其保证了上述描述与坐标的选取无关. 就这样, de Rham 复形用 cdga 这一简洁的代数结构, 概括了多元微积分的这些基本定理.

对上述 cdga $Omega^bullet (M)$ 取上同调, 就得到了 $M$ 的#term("de Rham 上同调", "de Rham cohomology"). 记 $H^k_dR (M) := H^k (Omega^bullet (M))$. 本讲的主要定理断言, $M$ 的 de Rham 上同调与其底拓扑空间的 \"通常\" 上同调自然同构.

#theorem(title: [de Rham 定理])[
  设 $M$ 为光滑流形, 则有关于 $M$ 的典范自然同构
  $ H^k_dR (M) simeq H^k (M; underline(RR)). $
  其中右端是 $M$ 的层上同调, 系数为离散 Abel 群 $RR$ 所确定的常值层 $underline(RR)$.
] <thm-real-de-rham>

为了构造上述同构, 并给出一个更便于应用的表述, 我们不妨先回顾一下常值层 $underline(RR)$ 的定义. 它是常值预层 $Open(M)^opp -> Ab, U |-> RR$ 的层化, 即 $M$ 上的局部常值实函数所构成的层. 由于局部常值函数是光滑的, 故 $underline(RR) subset Omega^0$. 更确切地说,
$ underline(RR) = ker(d colon Omega^0 -> Omega^1), $
这是因为一个光滑函数局部常值当且仅当它的所有一阶偏导数均为零. 于是我们得到了下述层复形之间的比较映射
$ underline(RR) -> Omega^bullet, $
其中我们将 $underline(RR)$ 视作集中在 $0$ 次的复形, 而 $Omega^bullet$ 则由函子 $Open(M)^opp -> cdga_RR^(>=0), U |-> Omega^bullet (U)$ 给出. 由此, de Rham 定理的证明可以归结为下述两个断言.

#proposition[
  设 $M$ 为光滑流形.
  + 上述比较映射 $underline(RR) -> Omega^bullet$ 是#term("拟同构", "quasi-isomorphism"), 即预层 $U |-> H^k_dR (U)$ 的层化在 $k > 0$ 时为零, 在 $k = 0$ 时即为上述常值层 $underline(RR)$.
  + 对任意 $q > 0$ 和 $p >= 0$, 都有 $H^q (M; Omega^p) = 0$.
] <prop-real-de-rham>

在证明 @prop-real-de-rham 之前, 我们不妨先说明它是如何推出 de Rham 定理的. 这里要用到一点同调代数, 有好几种讲法. 我们先给出最基本的论证, 在本讲的后半部分再以此为出发点作进一步的讨论.

#lemma[
  由 @prop-real-de-rham 可推出 @thm-real-de-rham. 更一般地, 设 $X$ 为拓扑空间, $A in Sh(X; Ab)$ 为 $X$ 上的 Abel 群层. 给定 $A$ 的一个#term("解消", "resolution"), 即层复形的拟同构
  $ A simeq A^bullet = lr([A^0 -> A^1 -> dots.c]). $
  若每一项 $A^p$ 关于整体截面函子都是#term("零调", "acyclic")的, 即对任意 $p >= 0$ 和 $q > 0$ 都有 $H^q (X; A^p) = 0$, 则
  $ H^ast (X; A) simeq H^ast lr([A^0 (X) -> A^1 (X) -> dots.c]). $
] <lem-acyclic-resolution>

#proof[
  先回顾一下层上同调的定义. 整体截面函子
  $ Gamma(X; -): Sh(X; Ab) -> Ab, quad F |-> F(X) $
  是左正合的, 其第 $q$ 个右导出函子即为 $H^q (X; -)$. 因此, 为了计算 $H^q (X; A)$, 我们可以先取 $A$ 的一个#term("内射解消", "injective resolution") $A -> I^bullet$, 再逐项取整体截面, 最后取所得复形的上同调, 即 $H^q (X; A) simeq H^q (I^bullet (X))$.

  但是, 由同调代数中的一个一般性结论可知, 计算左正合函子的右导出函子时, 取一个关于该函子的#term("零调解消", "acyclic resolution")即可. 由假设, $A^bullet$ 正是这样的解消, 故结论成立.
]

现在来证明 @prop-real-de-rham. 这两个断言的证明彼此独立. 对于第二个断言, 我们不妨证明下述更一般的结论.

#lemma[
  设 $M$ 为光滑流形, 记 $C^oo_M$ 为环层 $U |-> C^oo (U)$. 若 $F in Sh(M; Ab)$ 可以赋予 $C^oo_M$-模层结构, 则对任意 $q > 0$ 都有 $H^q (M; F) = 0$.
] <lem-smooth-acyclic>

#proof[
  记 $Mod(C^oo_M)$ 为 $C^oo_M$-模层范畴. 我们先证明整体截面函子
  $ Gamma(M; -): Mod(C^oo_M) -> Ab, quad F |-> F(M) $
  是正合的. 由于左正合性是显然的, 故只需证明对任意 $C^oo_M$-模层的满射 $f: A -> B$, 诱导的映射 $A(M) -> B(M)$ 仍为满射. 关键在于光滑函数允许我们作单位分解.

  任取 $b in B(M)$. 由 $f$ 的满射性, 存在 $M$ 的开覆盖 $lr({U_i})_(i in I)$ 以及截面 $a_i in A(U_i)$, 使得 $f(a_i) = b|_(U_i)$. 由于 $M$ 是仿紧的, 适当加细后不妨设上述开覆盖是局部有限的. 取从属于该开覆盖的#term("单位分解", "partition of unity") $lr((phi_i))_(i in I)$, 其中 $phi_i in C^oo (M)$.

  由于 $Supp(phi_i) subset U_i$, 截面 $phi_i a_i in A(U_i)$ 可唯一地延拓为一个在 $Supp(phi_i)$ 之外为零的整体截面, 仍记作 $phi_i a_i$. 由局部有限性, 和式 $sum_i phi_i a_i$ 在每一点附近都只有有限个非零项. 由层条件, 将这些局部的和粘合起来即得到一个整体截面. 同理, 下述等式也只需在局部验证
  $ f lr((sum_i phi_i a_i)) = sum_i phi_i f(a_i) = lr((sum_i phi_i)) b = b. $

  因此, 在 $Mod(C^oo_M)$ 中计算 $Gamma(M; -)$ 的右导出函子, 所得高阶上同调均为零. 我们还需说明, 这样得到的上同调与经遗忘函子 $Mod(C^oo_M) -> Sh(M; Ab)$ 后计算的层上同调一致. 事实上, 这是对任意环层都成立的标准结论. 只需验证内射模层是#term("松层", "flasque sheaf"), 而 Abel 群的松层关于整体截面函子是零调的.
]

取 $F = Omega^p$ 即得 @prop-real-de-rham 的第二个断言. 对于第一个断言, 由于 $M$ 上微分同胚于 $RR^d$ 的开集构成一组拓扑基, 故只需证明下述 Poincaré 引理.

#lemma(title: [Poincaré 引理])[
  对任意 $k > 0$, 有 $H^k_dR (RR^d) = 0$, 且 $H^0_dR (RR^d) simeq RR$.
] <lem-poincare>

#proof[
  为了简化记号, 我们不妨借助一点泛函分析, 将问题归结到 $d = 1$ 的情形. 先回顾一下, 赋予 $C^oo (RR^d)$ 以函数及其各阶导数在紧集上一致收敛的拓扑, 则 $C^oo (RR^d)$ 是 Fréchet 空间, 且有自然同构
  $ C^oo (RR^(d+e)) simeq C^oo (RR^d) hat(tens)_RR C^oo (RR^e), $
  其中 $hat(tens)_RR$ 表示 Fréchet 空间的完备化射影张量积. (事实上, 上述 Fréchet 空间都是核的, 故在此处选取任一种合理的完备化张量积, 所得结果均相同.)

  由于 $Omega^q (RR^d)$ 是有限个 $C^oo (RR^d)$ 的直和, 赋予它相应的 Fréchet 空间结构, 即可将 $Omega^bullet (RR^d)$ 视作 Fréchet 空间的复形. 由此即得 de Rham 复形的 Künneth 公式
  $ Omega^bullet (RR^(d+e)) simeq Omega^bullet (RR^d) hat(tens)_RR Omega^bullet (RR^e). $

  将 Fréchet 空间范畴视作加性范畴, 则 $hat(tens)_RR$ 是双加性函子. 因此, 只需证明 $Omega^bullet (RR)$ 可以分解为 $RR [0]$ 与一个可缩复形的直和. 事实上, 记 $C^oo (RR)_0 := lr({f in C^oo (RR) : f(0) = 0})$, 则
  $ Omega^bullet (RR) &= lr([C^oo (RR) xto(d / d x) C^oo (RR)]) \
    &simeq lr([RR -> 0]) plus.o lr([C^oo (RR)_0 xto(d / d x) C^oo (RR)]). $
  由微积分基本定理, 后一个直和项中的微分是同构, 其逆映射为
  $ C^oo (RR) -> C^oo (RR)_0, quad g |-> lr((x |-> integral_0^x g(t) dif t)). $
  故该直和项的恒等映射与零映射链同伦, 即该复形可缩. (由开映射定理, 我们甚至无需另行验证逆映射的连续性, 尽管直接验证也很容易.)
]

至此我们就证明了 de Rham 上同调与以 $underline(RR)$ 为系数的层上同调自然同构. 在本讲的后半部分, 我们不妨回过头来重新考察 @lem-acyclic-resolution, 即如何利用任意零调解消计算层上同调. 我们将逐步引入更现代的观点, 为之后讨论复流形作准备.

== 层的同调代数初步

由 @lem-acyclic-resolution, 给定 $A in Sh(X; Ab)$ 的任意零调解消 $A simeq A^bullet$, 只需逐项取整体截面再取上同调, 即可计算 $H^ast (X; A)$. 但是, 若不再假设各项 $A^p$ 关于 $Gamma(X; -)$ 都是零调的, 我们还能得到什么呢? 上述证明并未回答这一问题. 即使对一般的解消, 我们也应当能从中得到一些有用的信息. 这一点在之后的讨论中十分重要.

举一个最简单的例子. 给定 $Sh(X; Ab)$ 中的短正合列
$ 0 -> A -> B -> C -> 0 $
即给出了层复形的拟同构 $A simeq lr([B -> C])$, 亦即 $A$ 的一个两项解消. 此时无需对 $B$ 和 $C$ 作任何额外的假设, 就有相应的上同调长正合列. 即使这个长正合列不能完全确定 $H^ast (X; A)$, 它也给出了关于 $H^ast (X; A)$ 的一些信息.

那么, 对于长度大于 $2$ 的解消, 上述长正合列应当如何推广呢?

#proposition[
  设 $X$ 为拓扑空间, $A in Sh(X; Ab)$. 给定 $A$ 的一个解消 $A simeq A^bullet = lr([A^0 -> A^1 -> dots.c])$, 则有下述收敛的#term("谱序列", "spectral sequence")
  $ E_1^(p,q) = H^q (X; A^p) ==> H^(p+q) (X; A), $
  其中 $d_1^(p,q) = H^q (X; d^p)$, $d^p: A^p -> A^(p+1)$ 为复形 $A^bullet$ 的微分.
] <prop-resolution-spectral-sequence>

若 $A^bullet$ 只有两项, 则 $E_1$ 页的非零项仅可能出现在 $p = 0, 1$ 这两列. 考察微分 $d_r$ 的双次数 $(r, 1-r)$ 即知, 当 $r >= 2$ 时 $d_r = 0$. 由此恰好可以恢复上述上同调长正合列. (若你从未验证过这一点, 不妨自己试一试, 理由并不那么显然!) 另一方面, 若每个 $A^p$ 都是零调的, 则 $E_1$ 页的非零项全部集中在 $q = 0$ 这一行.#footnote[(译注) 原文作 $p = 0$. 按上式的指标约定, 零调性意味着 $q > 0$ 时 $H^q (X; A^p) = 0$, 故应为 $q = 0$.] 于是
$ H^ast (X; A) simeq H^ast lr([A^0 (X) -> A^1 (X) -> dots.c]), $
即得 @lem-acyclic-resolution. 以上是 @prop-resolution-spectral-sequence 的两个直接推论. 现在我们来证明该命题.

#proof[
  我们不妨借助#term("超上同调", "hypercohomology")理论来证明上述命题. 所谓超上同调, 即将层上同调从单个层推广到层复形.

  设 $A^bullet$ 为 $X$ 上的下有界 Abel 群层复形. 取一个拟同构 $A^bullet -> I^bullet$, 其中 $I^bullet$ 为下有界的内射层复形. 逐项取整体截面再取上同调, 即得
  $ H^k (X; A^bullet) := H^k (I^bullet (X)). $
  与通常的层上同调一样, 超上同调是良定义的, 具有函子性, 且在拟同构下不变. 这同样归结为内射解消在链同伦意义下的唯一性.

  特别地, 对于 $A$ 的任意解消 $A simeq A^bullet$, 都有 $H^ast (X; A) simeq H^ast (X; A^bullet)$. 现在我们可以去掉 $A^bullet$ 与单个层拟同构这一假设.

  #block(width: 100%, breakable: false)[
    我们断言, 对任意下有界的层复形 $A^bullet$, 仍有下述谱序列
    $ E_1^(p,q) = H^q (X; A^p) ==> H^(p+q) (X; A^bullet), $
    只是这次它收敛到超上同调.
  ]

  事实上, 任意上链复形 $A^bullet$ 都自然地带有一个递减滤过, 称为#term("朴素滤过", "brutal filtration"), 即
  $ F^(>=p) A^bullet := lr([0 -> dots.c -> 0 -> A^p -> A^(p+1) -> dots.c]). $
  其第 $p$ 个相伴分次项为 $gr_F^p A^bullet := F^(>=p) A^bullet / F^(>=p+1) A^bullet simeq A^p [-p]$, 故
  $ H^ast (X; gr_F^p A^bullet) simeq H^ast (X; A^p [-p]) simeq H^(ast-p) (X; A^p). $
  此外, 由于 $F^(>=p) A^bullet$ 在次数 $< p$ 的各项均为零, 故对任意 $k < p$ 都有 $H^k (X; F^(>=p) A^bullet) = 0$.

  我们暂且假设存在一个计算超上同调的正合函子
  $ bold("R")Gamma(X; -): Ch^+ (Sh(X; Ab)) -> Ch(ZZ), $
  其中 $Ch^+$ 表示下有界上链复形范畴, $Ch(ZZ)$ 表示 Abel 群的链复形范畴. 将该函子作用于上述滤过, 即得到带滤过的复形 $F^(>=dot) bold("R")Gamma(X; A^bullet)$. 其底复形计算 $A^bullet$ 的超上同调. 由正合性, 第 $p$ 个滤过项及相伴分次项分别计算 $F^(>=p) A^bullet$ 及 $A^p [-p]$ 的超上同调. 对该带滤过复形取谱序列即得所求. 第 $p$ 个滤过项在次数 $< p$ 的上同调均为零, 这就保证了谱序列的收敛性.

  但是, 在链复形的层面上我们并没有这样的正合函子. 为此, 可取 $A^bullet$ 的一个 Cartan-Eilenberg 解消 $I^(bullet,bullet)$. 这是一个内射层的双复形, 其第 $p$ 行 $I^(p,bullet)$ 为 $A^p$ 的内射解消. 赋予全复形以通常的行滤过, 再取整体截面即得所求.
]

#remark[
  事实上, 任意上链复形 $A^bullet$ 都有两个常用的滤过. 除了上述朴素滤过, 还有一个递增滤过 $tau^(<=dot) A^bullet$, 称为#term("典范滤过", "canonical filtration"). 以集中在非负次的上链复形为例, 其第 $n$ 项为
  $ tau^(<=n) A^bullet := lr([A^0 -> A^1 -> dots.c -> A^(n-1) -> ker(d^n) -> 0 -> dots.c]), $
  其中 $d^n: A^n -> A^(n+1)$ 为第 $n$ 次微分. 这样定义的好处在于, 对任意 $k <= n$, 自然映射 $tau^(<=n) A^bullet -> A^bullet$ 在第 $k$ 个上同调群上诱导同构, 而当 $k > n$ 时, $H^k (tau^(<=n) A^bullet) = 0$.

  上述两个滤过的区别主要有以下两点.
  + 朴素滤过是收敛的递减滤过, 而典范滤过是收敛的递增滤过. 即分别取下述逆极限与余极限, 均可恢复原复形
    $ lim_p lr((A^bullet / F^(>=p) A^bullet)) simeq A^bullet simeq colim_n tau^(<=n) A^bullet. $
  + 两者关于 $A^bullet$ 都具有函子性, 但是只有典范滤过将拟同构映为拟同构. 因此, 若仅给定导出范畴中的一个对象, 而未选取代表它的具体复形, 则可以谈论其典范滤过, 却无法谈论其朴素滤过.
] <rem-two-filtrations>

或许你和我一样, 觉得上述证明中涉及内射解消的部分既费解又不尽如人意. 譬如, 在构造与朴素截断相伴的谱序列时, 我们不得不借助一些技巧来绕过函子性的问题, 这似乎不太自然. 此外, 对于层上同调这样重要的构造, 我们理应能直接看出其典范性以及直观含义. 但是从内射解消的角度来看, 这两点都不甚明了.

所幸, 现代 $oo$-范畴理论解决了上述问题. 以构造谱序列时遇到的函子性问题为例, 我们原先希望用一个取值于 $Ch(ZZ)$ 的正合函子来计算超上同调. 在 $oo$-范畴的框架下, 适当选取目标范畴, 即可赋予这一想法严格的数学含义. 我们将在下一讲讨论这一点, 此处不妨先作一简要说明.

存在一个 $oo$-范畴 $Dcat(ZZ)$, 称为 Abel 群的#term[导出 $oo$-范畴][derived $oo$-category], 以及一个典范函子
$ Ch(ZZ) -> Dcat(ZZ), quad C |-> abs(C). $
其中 $Dcat(ZZ)$ 的同伦范畴即为通常意义下 Abel 群的导出范畴, 亦即 $Ch(ZZ)$ 关于拟同构的局部化.

设 $X$ 为拓扑空间, $A^bullet in Ch^+ (Sh(X; Ab))$. 我们可以将 $A^bullet$ 视作一个取值于 $Ch(ZZ)$ 的层. 将其与上述函子复合, 即得到预层
$ abs(A^bullet): Open(X)^opp -> Dcat(ZZ), quad U |-> abs(A^bullet (U)). $
关键在于函子 $Ch(ZZ) -> Dcat(ZZ)$ 不保持极限, 故 $abs(A^bullet)$ 未必满足层条件. 于是我们自然会想到对 $abs(A^bullet)$ 作层化. 而在链复形的层面上, 取内射解消所做的恰好就是这件事.

#theorem[
  设 $A^bullet -> I^bullet$ 为 $A^bullet$ 的一个内射解消, 即从 $A^bullet$ 到下有界内射层复形 $I^bullet$ 的拟同构. 则由此诱导的 $Pcat(X; Dcat(ZZ))$ 中的映射 $abs(A^bullet) -> abs(I^bullet)$ 将 $abs(I^bullet)$ 典范地等同于 $abs(A^bullet)$ 的层化.
] <thm-derived-sheafification>

#block(width: 100%, breakable: false)[
  换言之, 内射解消为下述典范的层化函子提供了一个非典范的模型
  $ a: Pcat(X; Dcat(ZZ)) -> Sh(X; Dcat(ZZ)). $
]

特别地, 对于 $A in Sh(X; Ab)$, 计算其层上同调 \"无非\" 是对相应的预层 $abs(A)$ 作层化, 再取整体截面, 即在 $Dcat(ZZ)$ 中有
$ bold("R")Gamma(X; A) simeq lr((a abs(A))) (X). $
由于层化由泛性质刻画, 其函子性是自然的. 因此, 在构造上述谱序列时, 我们无需再借助精巧的双复形解消. 事实上, 完全可以在取值于 $Dcat(ZZ)$ 的层与预层的范畴中进行上述讨论, 从而避开内射解消.

#exercise[
  设 $M$ 为光滑流形, $N subset M$ 为闭子流形. 定义 $M$ 的 de Rham 复形的子复形
  $ Omega^bullet (M; N) subset Omega^bullet (M), $
  其中只取那些在局部坐标下所有系数函数及其各阶偏导数都在 $N$ 上为零的微分形式.

  记 $j: M without N arrow.r.hook M$ 为开嵌入, $j_! underline(RR)$ 为 $M without N$ 上的常值层 $underline(RR)$ 沿 $j$ 的#term("零延拓", "extension by zero"). 证明
  $ H^k (Omega^bullet (M; N)) simeq H^k (M; j_! underline(RR)), $
  并由此建立下述长正合列
  $ dots.c -> H^k (Omega^bullet (M; N)) -> H^k (M; underline(RR)) -> H^k (N; underline(RR)) -> H^(k+1) (Omega^bullet (M; N)) -> dots.c . $
] <ex-relative-de-rham>
