// 本地依赖可离线编译；diagram、node、edge 均为原生 Typst / Fletcher。
#import "/vendor/fletcher/src/exports.typ" as fletcher
#import "/hakurei.typ": fonts
#let node = fletcher.node
#let edge = fletcher.edge
#let cetz = fletcher.cetz

// 所有图中节点和箭头标签使用正文数学字体、相同字号。
// 曲线式细箭头接近原 tikz-cd 的经典箭头，不使用实心三角箭头。
#let diagram(..args) = {
  set math.frac(style: "horizontal")
  set math.lr(size: 0.95em)
  show math.accent.where(accent: "\u{302}"): set math.accent(size: 100% + 0.3em)
  show math.equation: set text(font: fonts.math)
  show math.equation: math.text
  fletcher.diagram(
    spacing: (2.35em, 2em),
    edge-stroke: 0.04em,
    label-size: 1em,
    label-sep: 0.25em,
    node-inset: 0.12em,
    // 端点在节点边界外留白；outset 不改变节点大小或行列布局。
    node-outset: 0.2em,
    ..args,
  )
}

// 拉回角标独立于文字与箭头样式；可通过 size / offset 调整。
#let pullback(at: (0, 0), size: 0.36em, offset: (0.7em, -0.72em)) = {
  fletcher.node(
    (rel: offset, to: at), snap: false,
    inset: 0pt,
    box(width: size, height: size,
      stroke: (left: 0.04em, top: 0.04em)),
  )
}
