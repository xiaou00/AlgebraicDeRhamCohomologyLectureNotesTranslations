// Hakurei · 原生 Typst 中文数学文章模板
// TeX 的 pt = 1/72.27 inch；Typst 的 pt = 1/72 inch。
#let texpt = 72pt / 72.27
#let fonts = (
  body: ((name: "Libertinus Serif", covers: "latin-in-cjk"), "Source Han Serif"),
  sans: ((name: "Libertinus Sans", covers: "latin-in-cjk"), "Source Han Sans"),
  math: ("Libertinus Math", "Source Han Serif"),
  mono: ("Latin Modern Mono", "Source Han Sans"),
)
#let palette = (
  // 中性灰作全局基调，陈述环境使用低饱和色作轻量区分。
  ink: rgb("24292C"), muted: rgb("687277"), title: rgb("465156"), rule: rgb("D9DEDF"),
  wash: rgb("F4F6F6"), accent: rgb("687277"), warm: rgb("A18B78"),
  paper: white, jade: rgb("718780"),
  environment: (
    "hakurei-definition": rgb("B34D43"),
    "hakurei-theorem": rgb("466F97"),
    "hakurei-proposition": rgb("86649A"),
    "hakurei-lemma": rgb("438B7B"),
    "hakurei-corollary": rgb("AA784D"),
    "hakurei-remark": rgb("697277"),
    "hakurei-claim": rgb("466F97"),
    "hakurei-objective": rgb("438B7B"),
    "hakurei-question": rgb("AA784D"),
    "hakurei-answer": rgb("438B7B"),
    "hakurei-exercise": rgb("86649A"),
    "hakurei-construction": rgb("638D85"),
    "hakurei-example": rgb("638D85"),
  ),
)
#let environment-kinds = (
  "hakurei-definition", "hakurei-theorem", "hakurei-proposition", "hakurei-lemma",
  "hakurei-corollary", "hakurei-remark", "hakurei-claim", "hakurei-objective",
  "hakurei-question", "hakurei-answer", "hakurei-exercise",
  "hakurei-construction", "hakurei-example",
)
#let environment-selector = selector.or(..environment-kinds.map(kind =>
  figure.where(kind: kind)))
#let appendix-state = state("hakurei-appendix", false)
#let section-number(n) = {
  let section = counter(heading).get().first()
  if section == 0 { numbering("1", n) }
  else { numbering(if appendix-state.get() { "A.1" } else { "1.1" }, section, n) }
}
#let appendix-heading-number(..n) = {
  let n = n.pos()
  numbering(if n.len() == 1 { "附录 A" } else { "A.1" }, ..n)
}
#let appendix(body) = {
  set heading(numbering: appendix-heading-number)
  appendix-state.update(true)
  counter(heading).update(0)
  body
}
#let unnumbered-section(title) = heading(level: 1, numbering: none, title)

// 只展平文本序列，不改动公式、样式和标签。术语后遇到汉字时补空白。
#let flatten-text(body) = if body.func() == [].func() {
  body.children.fold((), (a, b) => a + flatten-text(b))
} else { (body,) }
#let space-terms(body, collect: true) = {
  let pieces = flatten-text(body)
  for (i, piece) in pieces.enumerate() {
    if piece.func() == metadata and piece.has("label") and piece.label == <hakurei-term> and not collect {
      continue
    }
    if piece.has("text") and piece.text == "\u{2060}" { continue }
    if piece.has("text") and piece.text == "\u{200B}" {
      let next = pieces.at(i + 1, default: none)
      if next != none and next.func() == text and next.text.match(regex("^[\p{Han}]")) != none {
        h(0.25em, weak: true)
      }
    } else { piece }
  }
}

// 展示公式统一使用适度留白；短公式可进一步收紧，也可单独覆盖。
#let equation-spacing = (above: 1.35em, below: 1.1em)
#let display(body, short: false, above: auto, below: auto) = {
  show math.equation.where(block: true): set block(
    above: if above != auto { above } else if short { 0.75em } else { equation-spacing.above },
    below: if below != auto { below } else if short { 0.85em } else { equation-spacing.below },
  )
  math.equation(block: true, body)
}

#let statement(kind, name, body, title: none, ruled: true) = {
  let env-color = palette.environment.at(kind, default: palette.accent)
  figure(
    kind: kind, supplement: name, numbering: section-number, outlined: false,
    block(
    width: 100%, breakable: true,
    above: if ruled { 0.85em } else { 1.05em },
    below: if ruled { 0.85em } else { 1.05em },
    inset: if ruled { (left: 3.4mm, y: 0.9mm) } else { 0pt },
    stroke: if ruled { (left: 0.7 * texpt + env-color.lighten(58%)) } else { none },
  )[
    #set par(first-line-indent: 0pt)
    #let head = [
      #text(font: fonts.sans, size: 0.93em, weight: "bold",
        fill: env-color)[
        #name #context counter(figure.where(kind: kind)).display(section-number)
      ]#if title != none {
        h(0.7em)
        text(size: 0.93em, fill: palette.muted,
          if ruled or kind in ("hakurei-remark", "hakurei-construction") { title } else { [(#title)] })
      }
    ]
    #if ruled {
      block(above: 0pt, below: 0.6em, sticky: true, head)
      space-terms(body)
    } else {
      head
      h(0.65em)
      space-terms(body)
    }
    ]
  )
}
#let definition = statement.with("hakurei-definition", [定义])
#let theorem = statement.with("hakurei-theorem", [定理])
#let lemma = statement.with("hakurei-lemma", [引理])
#let proposition = statement.with("hakurei-proposition", [命题])
#let corollary = statement.with("hakurei-corollary", [推论])
#let claim = statement.with("hakurei-claim", [断言])
#let objective = statement.with("hakurei-objective", [目标])
#let question = statement.with("hakurei-question", [问题])
#let answer = statement.with("hakurei-answer", [解答])
#let exercise = statement.with("hakurei-exercise", [习题])
#let remark = statement.with("hakurei-remark", [注], ruled: false)
#let construction = statement.with("hakurei-construction", [构造], ruled: false)
#let example = statement.with("hakurei-example", [例], ruled: false)
#let proof(body, title: [证明]) = block(width: 100%, breakable: true, above: 0.8em, below: 0.65em)[
  #set par(first-line-indent: 0pt)
  #text(font: fonts.sans, size: 0.93em, weight: "bold", fill: palette.muted, title).
  #space-terms(body) #h(1fr) #text(fill: palette.muted)[$square$]
]

#let booktable(columns: auto, ..cells) = {
  set text(size: 9.3 * texpt)
  set par(first-line-indent: 0pt)
  table(columns: columns, inset: (x: 6pt, y: 4.5pt),
    stroke: (_, y) => if y == 0 { (bottom: 0.5pt + palette.rule) } else { none },
    fill: (_, y) => if calc.odd(y) { palette.wash } else { none },
    align: center + horizon, ..cells)
}
#let tablehead(body) = text(font: fonts.sans, weight: "bold", fill: palette.accent, body)

// 零宽标记只用于在紧随汉字时插入可断行的空白；标点前不补空格。
// 条目通过 metadata 收集并去重，术语表按英文译名排序。
#let term(a, b) = [#metadata((term: a, translation: b))<hakurei-term>#strong(a)~(#b)\u{2060}\u{200B}]
// 从字符串或带样式的内容中提取排序文字；公式取基符号，显示内容保持原样。
#let term-sort-text(body) = {
  if type(body) == str { body }
  else if body == [ ] { " " }
  else if body.has("text") { body.text }
  else if body.has("children") { body.children.map(term-sort-text).join() }
  else if body.has("body") { term-sort-text(body.body) }
  else if body.has("base") { term-sort-text(body.base) }
  else { "" }
}
#let print-terms() = context {
  let entries = query(<hakurei-term>).map(it => it.value).dedup()
    .sorted(key: entry => lower(term-sort-text(entry.translation).trim()))
  if entries.len() > 0 {
    unnumbered-section([术语表])
    set text(size: 8.5 * texpt)
    set par(first-line-indent: 0pt, justify: false, leading: 0.22em, spacing: 0pt)
    // 每行两条，按从左到右、从上到下的顺序阅读；长词条自然换行。
    table(
      columns: (1fr, 1fr),
      column-gutter: 1.8em,
      inset: (x: 0pt, y: 0.18em),
      stroke: none,
      align: left + top,
      ..entries.map(entry => [
        #strong(entry.term)#h(0.5em)#text(fill: palette.muted, entry.translation)
      ]),
    )
  }
}

#let running-header(short-title, author) = context {
  if here().page() > 1 {
    set text(font: fonts.sans, size: 8 * texpt, fill: palette.muted)
    block(width: 100%, inset: (bottom: 3pt), stroke: (bottom: 0.35 * texpt + palette.rule))[
      #short-title #h(1fr) #author
    ]
  }
}
#let folio = align(center, text(font: fonts.sans, size: 8.3 * texpt,
  fill: palette.accent, context counter(page).display("1")))

#let page-margin = (x: 21mm, top: 19mm, bottom: 20mm)

// 题图和标题共用正文的纸色，副标题与署名合排。
#let article-title(title, subtitle, author, series, edition, year, cover-image) = block(
  width: 100%, breakable: false, spacing: 0pt, inset: (top: -4mm),
)[
  #set par(justify: false, leading: 0.3em, spacing: 0pt)
  #let details = (subtitle, author, edition, year).filter(item => item not in (none, "", []))
  #let title-text = [
    #if series not in (none, "", []) {
      text(font: fonts.sans, size: 8.5 * texpt, fill: palette.jade, series)
      v(3.5mm)
    }
    #text(size: 24 * texpt, weight: "bold", fill: palette.title, title)
    #if details.len() > 0 {
      v(4mm)
      text(size: 9.8 * texpt, fill: palette.muted, details.join([#h(0.65em)·#h(0.65em)]))
    }
  ]
  #if cover-image != none and cover-image != "" {
    grid(columns: (1fr, 31mm), column-gutter: 5mm, align: horizon,
      title-text, image(cover-image, width: 100%, height: 34mm, fit: "contain"))
  } else { title-text }
]

// 目录与正文左对齐。自动模式省去只有一个条目的目录。
#let contents(depth, min-entries: 1) = context {
  let entries = query(heading).filter(it => it.outlined and (depth == none or it.level <= depth))
  if entries.len() >= min-entries {
    set par(justify: false, leading: 0.3em, spacing: 0pt)
    show outline.entry: it => {
      let main = it.level == 1
      let prefix = it.prefix()
      block(above: if main { 0.62em } else { 0.48em }, below: 0pt,
        inset: (left: (it.level - 1) * 1.5em), breakable: false)[
        #link(it.element.location())[
          #set text(size: if main { 9.8 * texpt } else { 9.1 * texpt },
            fill: if main { palette.title } else { palette.muted })
          #grid(columns: (auto, 1fr, auto), align: top,
            if prefix != none { [#text(fill: palette.jade, prefix)#h(0.75em)] },
            space-terms(it.element.body, collect: false),
            [#h(1em)#text(font: fonts.sans, fill: palette.muted, it.page())])
        ]
      ]
    }
    block(width: 100%, above: 3mm, below: 2.8mm, sticky: true)[
      #grid(columns: (auto, 1fr), column-gutter: 3mm, align: horizon,
        text(size: 9 * texpt, tracking: 0.12em, fill: palette.jade)[目录],
        block(width: 100%, height: 0.45pt, fill: palette.rule))
    ]
    outline(title: none, depth: depth)
  }
}

#let article(
  title: "未命名文章", subtitle: "", author: "作者姓名", series: [HAKUREI / 中文数学文章],
  edition: "", year: "2026", short-title: auto, description: "", note: "",
  cover-image: none, toc: auto, toc-depth: 2, front-pages: true,
  font-size: 10.2 * texpt, leading: 0.72em, par-spacing: 0.18em,
  body,
) = {
  let short-title = if short-title == auto { title } else { short-title }
  set document(title: title, author: author,
    description: if description == "" { note } else { description },
    keywords: ("中文文章", "数学", "Hakurei"))
  set text(font: fonts.body, size: font-size, fill: palette.ink,
    lang: "zh", region: "CN", top-edge: 0.88em, bottom-edge: 0.12em,
    cjk-latin-spacing: auto)
  // 段间留白以正文行间距为基准，par-spacing 表示额外增加的距离。
  set par(justify: true, leading: leading, spacing: leading + par-spacing,
    first-line-indent: 0pt)
  set block(breakable: true)
  set page(width: 170mm, height: 240mm,
    margin: page-margin, fill: palette.paper,
    header-ascent: 6.52mm, footer-descent: 7.21mm,
    header: running-header(short-title, author), footer: folio, numbering: "1")
  set heading(numbering: "1.1", supplement: [节])
  set math.equation(numbering: none, supplement: [式])
  set math.frac(style: "horizontal")
  // Libertinus 的双线方括号在 1em 时会跳到大一档；0.95em 保持常规字形。
  set math.lr(size: 0.95em)
  // hat 的目标宽度随底部内容伸展，并留出余量以选中 Libertinus 的宽帽字形。
  show math.accent.where(accent: "\u{302}"): set math.accent(size: 100% + 0.3em)
  show math.equation: set text(font: fonts.math)
  show math.equation.where(block: true): set block(..equation-spacing, breakable: true)
  // 仅带标签的公式编号，普通展示公式不占编号。
  show: body => context {
    let equations = query(math.equation.where(block: true)).filter(it => it.has("label"))
    if equations.len() > 0 {
      show selector.or(..equations.map(it => it.label).dedup()): set math.equation(
        numbering: n => "(" + section-number(n) + ")")
      body
    } else { body }
  }
  show regex("\u{2060}\u{200B}"): none
  show link: set text(fill: palette.accent)
  show ref: it => context {
    let el = it.element
    if el != none and el.func() == heading {
      let n = counter(heading).at(el.location())
      link(el.location(), text(fill: palette.accent,
        if el.numbering == none { el.body }
        else if el.level == 1 and el.numbering == appendix-heading-number { numbering(el.numbering, ..n) }
        else { [第#numbering(el.numbering, ..n)节] }))
    } else { text(fill: palette.accent, it) }
  }
  show raw: set text(font: fonts.mono, size: 0.9em)
  show raw.where(block: true): set block(stroke: (left: 0.65pt + palette.rule), inset: (left: 3mm))
  show raw.where(block: true): set par(first-line-indent: 0pt)
  show list: set par(first-line-indent: 0pt)
  show enum: set par(first-line-indent: 0pt)
  show list: set block(above: leading, below: leading)
  show enum: set block(above: leading, below: leading)
  set list(indent: 1em, body-indent: 0.55em, spacing: auto)
  set enum(numbering: "1.", indent: 1em, body-indent: 0.55em, spacing: auto)
  show figure.caption: set text(font: fonts.sans, size: 0.9em, fill: palette.muted)
  show figure.caption: set par(first-line-indent: 0pt)
  show figure.where(kind: image): set figure(supplement: [图], numbering: section-number)
  show figure.where(kind: table): set figure(supplement: [表], numbering: section-number)
  show environment-selector: set block(breakable: true)
  show environment-selector: set align(left)
  show environment-selector: it => it.body
  show heading: set par(first-line-indent: 0pt)
  show heading.where(level: 1): it => {
    if it.numbering != none {
      for kind in environment-kinds { counter(figure.where(kind: kind)).update(0) }
      counter(math.equation).update(0)
      counter(figure.where(kind: image)).update(0)
      counter(figure.where(kind: table)).update(0)
    }
    block(width: 100%, above: 1.25em, below: 0.7em, sticky: true, breakable: false)[
      #set par(justify: false, leading: 0.3em, spacing: 0pt)
      #set text(size: 14 * texpt, weight: "bold", fill: palette.title)
      #if it.numbering != none {
        text(fill: palette.jade, context counter(heading).display(it.numbering))
        h(0.55em)
      }#it.body
    ]
  }
  show heading.where(level: 2): it => block(above: 1.25em, below: 0.85em, sticky: true)[
    #set text(font: fonts.sans, size: 11.3 * texpt, weight: "bold", fill: palette.title)
    #if it.numbering != none {
      text(fill: palette.title)[#context counter(heading).display(it.numbering)]
      h(0.7em)
    }
    #it.body
  ]
  show heading.where(level: 3): it => block(above: 1.05em, below: 0.65em, sticky: true)[
    #set text(font: fonts.sans, size: 10.5 * texpt, weight: "bold")
    #if it.numbering != none {
      text(fill: palette.muted)[#context counter(heading).display(it.numbering)]
      h(0.7em)
    }
    #it.body
  ]
  if front-pages {
    article-title(title, subtitle, author, series, edition, year, cover-image)
  }
  if toc != false { contents(toc-depth, min-entries: if toc == auto { 2 } else { 1 }) }
  if front-pages or toc != false { v(6.5mm, weak: true) }
  space-terms(body)
}

// 兼容已有的入口和无编号标题写法。
#let book = article
#let bookchapter = unnumbered-section
