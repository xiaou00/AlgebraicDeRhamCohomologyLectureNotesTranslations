# Hakurei · Typst

由同名 LaTeX 项目迁移的中文数学文章模板。首页将篇名和原封面插画并排放置，目录紧接题图，正文随目录连续排版。支持数学公式、交换图和双语术语。

正文和图表均为可编辑的 Typst 内容，编译不需要 TeX Live、XeLaTeX、BibTeX 或在线下载包。已用 Typst 0.15.1 验证。

## 编译与预览

在项目目录运行：

```sh
make          # 生成 build/main.pdf
make watch    # 监听文件变化并自动运行 make，需要 Python 3
make check    # 编译并检查模板功能，需要 Python 3 和 pdftotext
```

`make watch` 启动后先编译一次，之后监听正文、配置、图片、字体和 `Makefile` 的变化；连续保存会合并为一次编译。编译失败后仍会继续监听，修改并保存即可重试。生成目录 `build/` 和根目录的 `main.pdf`、`main.txt` 不参与监听。按 `Ctrl+C` 停止。

也可运行 `python3 scripts/watch.py`；脚本会自动定位项目目录。

也可以直接运行：

```sh
typst compile --root . --font-path fonts --ignore-system-fonts main.typ build/main.pdf
```

`fonts/` 附带原版使用的字体，`vendor/` 附带绘图依赖，整个目录可直接搬动。编译时请保留 `--font-path fonts`，以保证字体一致。VS Code 可安装推荐的 Tinymist 插件，打开 `main.typ` 预览；`Ctrl+Shift+B` 使用项目的构建任务。

## 文件分工

| 文件 | 用途 |
| --- | --- |
| `main.typ` | 文章入口、正文顺序、术语表与文献 |
| `hakurei.typ` | 页面、题图、标题、定理环境、目录与术语表 |
| `config/book-info.typ` | 篇名、作者、年份、题图与目录开关 |
| `config/abbrev.typ` | 从 Website 迁入的数学记号 |
| `config/math.typ` | 数学记号及参考资料快捷链接 |
| `config/diagrams.typ` | 交换图的字体、箭头、字号和拉回标记 |
| `chapters/01.typ` | 文章正文 |
| `references.bib` | 原稿的文献库 |
| `assets/` | 完整封面、原图、线稿及原项目记录 |

## 写作

`main.typ` 通过 `#show: article.with(..info)` 应用模板。在 `chapters/01.typ` 中写正文，也可以用 `#include "chapters/02.typ"` 在入口文件中添加后续内容。标题按 1、1.1、1.1.1 分级编号。引用 `@section-label` 显示为“第 1 节”。

```typst
#import "/hakurei.typ": *
#import "/config/math.typ": *

= 节标题 <section-label>
== 小节标题 <subsection-label>
=== 三级标题

#definition(title: [初等对应])[
  这里写定义。#term("初等对应", "elementary correspondence")是一个术语。
] <def-label>

#lemma[
  这里写引理。
] <lemma-label>

#proof[
  这里写证明。
]

参见 @def-label 和 @lemma-label。

$ f : X -> Y $
$ W subset X times_k Y $ <eq-label>
参见 @eq-label。
```

可用环境为 `theorem`、`lemma`、`proposition`、`corollary`、`definition`、`claim`、`objective`（目标）、`question`、`answer`、`exercise`、`remark`、`construction`、`example` 和 `proof`。除证明外，各类环境分别编号，在每个带编号的一级标题处重置。没有分节时直接从 1 开始。环境可跨页，证明末尾自动加方框。

无标签的展示公式不编号，带 `<标签>` 的公式按节编号。数学公式和图表中的数学符号统一使用 Libertinus Math，汉字使用与正文一致的思源宋体。`Cor`、`Sm`、`Spec`、`pr` 等多字母记号可直接写在公式中；单字母黑板体别名需要写 `$#Z$`、`$#A$` 等，普通 `$Z$` 仍表示斜体字母。

`config/math.typ` 已完整导出 Website 的 `abbrev` 记号，无需增加导入。例如 `$tens$`、`$dtens$`、`$simeq$`、`$Dcat$`、`$QCoh$`、`$Set$`、`$yo$`、`$varinjlim(i in I) X_i$` 均沿用网站的写法和字体。`Set` 表示集合范畴，原来的集合构造改用 `$setof(x, x > 0)$`；`Cor`、`Sm`、`PST`、黑板体别名和文献快捷链接仍由本项目补充。

`config/abbrev.typ` 是 2026-10-21 从 `~/Website/content/abbrev.typ` 复制的完整本地快照，包含 `style/abbrev.typ` 的全部记号以及新增的 `Jac`、`KK`、`Ell`。编译不依赖 Website 目录，后续网站修改不会自动同步。

模板将 `/` 默认排为横向斜杠，例如 `$Sm/k$`、`$a/b$`；导入 `config/math.typ` 后，`$frac(a, b)$` 仍生成竖式分数。此设置改变排版，Typst 仍将 `/` 解析为带左右表达式的分式语法；单独的斜杠仍写 `\/`。

普通括号默认使用 `0.95em` 的固定目标大小，例如 `$(frac(a, b))$`；这能让 Libertinus Math 的双线方括号 `$[|x|]$` 保持常规字形，与普通方括号 `$[x]$` 高度协调。需要随内容伸缩时，显式写 `$lr((frac(a, b)))$`。花括号遵循同样规则，正文与交换图一致。

`hat(...)` 的帽子按底部内容宽度加 `0.3em` 选择字形，让 `$hat(times.o)$` 等较宽符号获得合适的宽帽；正文与交换图一致。需要单独调整时可写 `$hat(X, size: #100%)$`，其他重音符号不受影响。

正文展示公式直接使用 `$ 公式 $`（两端保留空白），上下间距由模板统一设置。

`#term("AA", "BB")` 显示粗体 AA 和普通翻译 (BB)，紧接汉字时补可断行的空白，紧接标点时不补。`#print-terms()` 去重后按英文译名的字母顺序排列（忽略大小写及首尾空白），输出 8.5 pt 的紧凑双栏词条清单：每行两条，从左到右、从上到下排列，粗体术语后紧接浅色译文，长词条自然换行，不设表头和表格横线；没有术语时不生成空页。

`term` 的两个参数也支持内容块：`#term[中文术语][English term]`，或 `#term([中文术语], [English term])`。内容块可以包含公式和排版标记，例如 `#term[$AA^1$-同伦][$AA^1$-homotopy]`，正文和术语表都会保留这些内容。

无编号的节使用 `#unnumbered-section([标题])`。旧的 `book` 和 `bookchapter` 写法仍可使用。附录示例如下。

```typst
#appendix[
  = 补充材料
  #lemma[附录中的编号为 A.1。]
]
```

引用文献使用 `@maclane1998`；取消 `main.typ` 中 `#bibliography(...)` 的注释即可打印文献表。快捷外链为 `#HTT(section: "1.1.1.1")`、`#HA(section: "1.1.1")`、`#Kerodon("0001")`、`#Stacks("01IQ")`。

## 交换图

交换图直接写在正文的对应位置，文件开头导入 `config/diagrams.typ` 即可。

```typst
#import "/config/diagrams.typ": *
#align(center, diagram(
  node((0, 0), $X$),
  node((1, 0), $Y$),
  edge((0, 0), (1, 0), $f$, "->", label-side: left),
))
```

`diagram` 的默认箭头是细线曲线箭头，线宽 0.04 em；标签和节点采用相同字号。箭头端点在节点边界外留出 `0.2em`（`node-outset`），标签与箭头的间距为 `0.25em`（`label-sep`）。这些默认值在 `config/diagrams.typ` 统一设置，也可在单个 `diagram(...)` 中覆盖；`spacing` 控制行列间距，`node-outset` 控制端点留白且不改变节点位置。拉回角标使用 `pullback(at: (0, 0))`，大小和位移也在该配置中设置。原 TikZ / tikz-cd / Quiver 源码须转换为这里的原生图代码，不能直接粘贴 TeX。

## 版式调整

纸张为 170 × 240 mm，左右页边距均为 21 mm，上下页边距分别为 19 和 20 mm。正文默认为 10.2 pt，三级标题依次为 14、11.3 和 10.5 pt（由 `texpt` 换算）。页码从首页起连续编号，第二页起页眉显示短标题和作者。

题图、目录和正文共用白底。一级标题用粗宋体和青绿色节号，各节、附录和术语表都随正文自然分页。需要另起一页时可以显式插入 `#pagebreak()`。配色集中在 `hakurei.typ` 的 `palette` 中。

首页和目录由 `config/book-info.typ` 控制。

- `front-pages: false` 隐藏整个标题区。只想隐藏插画时，将 `cover-image: "/assets/cover.png"` 改为 `cover-image: none`，标题会占满整行。
- `toc: auto` 在有两个或更多条目时显示目录。`toc: true` 可保留单条目录，`toc: false` 关闭目录。`toc-depth` 默认是 2，改为 1 可只列一级标题。

在 `config/book-info.typ` 的 `info` 中可以覆盖以下参数：

```typst
  font-size: 10.2 * (72pt / 72.27),
  leading: 0.72em,
  par-spacing: 0.18em,
```

`leading` 为行间额外留白，`par-spacing` 为段间相对于行间再增加的留白。展示公式间距集中在 `hakurei.typ` 的 `equation-spacing` 中，`display(...)` 默认跟随该设置，也支持逐个公式覆盖。

## 迁移记录

本次迁移是独立副本，之后修改 LaTeX 原稿不会自动更新本项目。迁移时的源文件校验值见 `migration.json`。原项目保留不动。

模板功能参考 [Typst 官方文档](https://typst.app/docs/)、[Fletcher](https://github.com/Jollywatt/typst-fletcher) 与 [CeTZ](https://github.com/cetz-package/cetz)。第三方文件和字体的来源见 `THIRD-PARTY.txt`。
