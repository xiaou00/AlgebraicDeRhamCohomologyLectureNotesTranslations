// Hakurei · 中文数学文章. 编译: make
#import "hakurei.typ": article, print-terms
#import "config/book-info.typ": info

#show: article.with(..info)

本笔记是 D. Clausen, _Algebraic de Rham Cohomology_ 讲义的翻译和个人笔记. 翻译使用了 Codex 的模型 GPT 6.3 Astra xhigh, 并由本人进行校对和修改, 并增加了我个人的批注.

#include "chapters/01.typ"
#include "chapters/02.typ"
#include "chapters/03.typ"
#include "chapters/04.typ"

#print-terms()

// 需要文献时取消下一行注释; 条目和引用均由 Typst 原生处理.
// #bibliography("references.bib", title: [参考文献], style: "ieee")
