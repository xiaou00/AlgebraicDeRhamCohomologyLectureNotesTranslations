// Website 的全部 abbrev 记号；本项目的补充记号定义在下方。
#import "abbrev.typ": *

// / 默认横排；显式 frac(a, b) 保留竖式分数。
#let frac = math.frac.with(style: "vertical")
// 普通括号使用模板的固定大小，显式 lr(...) 自动适配内容。
#let lr = math.lr.with(size: 100%)
#let N = math.bb("N")
#let Z = math.bb("Z")
#let Q = math.bb("Q")
#let R = math.bb("R")
#let C = math.bb("C")
#let A = math.bb("A")
#let P = math.bb("P")
#let id = math.upright("id")
#let div = math.upright("div")
#let xto(label) = math.attach(sym.arrow.r.long, t: label)
#let abs(body) = math.abs(body)
#let norm(body) = math.norm(body)
// Set 沿用 Website 的集合范畴记号，集合构造使用 setof。
#let setof(a, b) = $lr({thin #a mid #b thin})$
#let Supp = math.op("Supp")
#let Ass = math.op("Ass")
#let Div = math.op("Div")
#let codim = math.op("codim")
#let im = math.op("im")
#let Sm = math.sans("Sm")
#let Pcat = math.sans("P")
#let PST = math.sans("PST")

#let HTT(section: none) = link("https://www.math.ias.edu/~lurie/papers/HTT.pdf")[[HTT#if section != none [, #section]]]
#let HA(section: none) = link("https://www.math.ias.edu/~lurie/papers/HA.pdf")[[HA#if section != none [, #section]]]
#let Kerodon(tag) = link("https://kerodon.net/tag/" + tag)[[Kerodon, Tag #tag]]
#let Stacks(tag) = link("https://stacks.math.columbia.edu/tag/" + tag)[[Stacks, Tag #tag]]
