"""模板集成检查：编号、引用、术语表、跨页、附录与数学记号。"""
from pathlib import Path
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "build/check"
OUT.mkdir(parents=True, exist_ok=True)
FLAGS = ["--root", str(ROOT), "--font-path", str(ROOT / "fonts"), "--ignore-system-fonts"]


def run(*args):
    return subprocess.run(args, cwd=ROOT, check=True, capture_output=True, text=True).stdout


def compile_case(name, source):
    path = OUT / (name + ".typ")
    path.write_text(source, encoding="utf-8")
    pdf = path.with_suffix(".pdf")
    run("typst", "compile", *FLAGS, str(path), str(pdf))
    return path, run("pdftotext", "-layout", str(pdf), "-")


PREAMBLE = '''#import "/hakurei.typ": *
#import "/config/math.typ": *
#show: article.with(front-pages: false, toc: false)
'''

# 标题、短目录和前两节连续排版，手动分页后的目录页码应为 2。
_, text = compile_case("article", '''#import "/hakurei.typ": *
#show: article.with(title: [测试文章], cover-image: "/assets/cover.png")
= 引言
正文开始。
== 记号
=== 细节
= 方法
正文继续。
#pagebreak()
= 结论
正文结束。
''')
first, second, _ = text.split("\f")
first = " ".join(first.split())
assert "测试文章" in first and "目录 1 引言 1 1.1 记号 1 2 方法 1 3 结论 2" in first, first
assert "正文开始" in first and "正文继续" in first and "正文结束" in second

# 只看目录深度内的条目。单条目录默认省略，也可以显式保留。
for mode, expected in [("auto", 1), ("true", 2)]:
    _, text = compile_case(f"single-{mode}", f'''#import "/hakurei.typ": *
#show: article.with(toc: {mode}, toc-depth: 1)
= 引言
== 记号
''')
    assert text.count("引言") == expected and text.count("记号") == 1, text

_, text = compile_case("no-headings", '''#import "/hakurei.typ": *
#show: article.with(title: [短文])
只有正文。
#lemma[无分节时使用连续编号。]
''')
compact = re.sub(r"\s+", "", text)
assert "目录" not in compact and "引理1无分节" in compact and text.count("\f") == 1, text

# 术语间距处理应保留正文中直接插入的表格。
_, table_text = compile_case("table", PREAMBLE + '''
#table(columns: 2, table.header([Volume], [Parameters]), [1], [2], [3], [4])
''')
rows = [line.split() for line in table_text.splitlines() if line.strip()]
assert rows[:3] == [["Volume", "Parameters"], ["1", "2"], ["3", "4"]], rows

path, text = compile_case("numbering", PREAMBLE + r'''
= 第一测试节 <section-one>
== 第一小节 <subsection-one>
#theorem[定理正文。] <thm-one>
#lemma[引理正文。] <lemma-one>
#proposition[命题正文。] <prop-one>
#corollary[推论正文。] <cor-one>
#lemma[同类环境的序号递增。]
#definition[定义正文。] <def-one>
$ x = y $ <eq-one>
$ a = b $
$ y = z $ <eq-two>
#term("初等对应", "elementary correspondence")是术语。
#term("初等对应", "elementary correspondence"), 重复条目。
#term("有限对应", "finite correspondence").
#term("图像对应", "graph correspondence").
= 第二测试节
#lemma[新节重新编号。] <lemma-two>
#definition[新节的定义。]
回引 @section-one、@subsection-one、@thm-one、@lemma-one、@prop-one、@cor-one、@def-one、@eq-one、@eq-two。
本节 @lemma-two。
#print-terms()
''')
compact = re.sub(r"\s+", "", text)
for expected in ["引理1.2", "引理2.1", "定义2.1", "(1.1)", "(1.2)", "本节引理2.1"]:
    assert expected in compact, (expected, compact)
assert "回引第1节、第1.1节、定理1.1、引理1.1、命题1.1、推论1.1、定义1.1、式(1.1)、式(1.2)" in compact, compact
entries = json.loads(run("typst", "eval", 'query(<hakurei-term>).map(it => it.value).dedup()', "--in", str(path), *FLAGS))
assert len(entries) == 3, entries
assert [x["term"] for x in entries] == ["初等对应", "有限对应", "图像对应"]

_, text = compile_case("empty", PREAMBLE + '= 空节\n#print-terms()\n')
assert "术语表" not in text
assert text.count("\f") == 1, text

_, text = compile_case("long", PREAMBLE + '''= 跨页检查
#theorem[
  #for i in range(90) [这是第 #i 行可跨页的中文数学正文。$X times_k Y$ 是纤维积。#parbreak()]
]
结束标记。
''')
assert text.count("\f") > 2
assert "结束标记" in text

_, text = compile_case("appendix", PREAMBLE.replace('toc: false', 'toc: true') + '''= 正文 <main-section>
#lemma[正文引理。] <main-lemma>
#appendix[
= 补充材料 <appendix-one>
== 补充小节
#lemma[附录引理。] <app-lemma>
引用 @main-lemma 和 @app-lemma。
参见 @main-section 和 @appendix-one。
]
''')
compact = re.sub(r"\s+", "", text)
assert "附录A" in compact and "引理A.1" in compact, compact
assert "引用引理1.1和引理A.1" in compact, compact
assert "参见第1节和附录A" in compact, compact
assert "附录A补充材料1A.1补充小节1" in compact and text.count("\f") == 1, compact

# 验证完整 abbrev 经 config/math.typ 导出后没有被同名旧记号覆盖，
# 并实际排版每个常量和函数，覆盖正文暂未使用的记号及字体回退。
definitions = dict(re.findall(
    r"^#let\s+([\w-]+)(\([^\n]*?\))?\s*=",
    (ROOT / "config/abbrev.typ").read_text(encoding="utf-8"), re.M,
))
samples = {
    "trunl": "trunl(n) X",
    "trunr": "trunr(n) X",
    "simp": "simp(X)",
    "cat": "cat(C)",
    "movebase": "movebase(#0pt, X)",
    "varinjlim": "varinjlim(i in I) X_i",
    "varprojlim": "varprojlim(i in I) X_i",
    "quot": "quot(C)",
    "brac": "brac.l x brac.r",
    "chev": "chev(x)",
}
checks = []
cells = []
for name, parameters in definitions.items():
    if parameters:
        assert name in samples, f"请为函数 {name} 添加排版样例"
    checks.append(f'#assert.eq(merged.{name}, website.{name}, message: "{name}")')
    cells.append(f'[#raw("{name}")], ${samples.get(name, name)}$,')
compile_case("abbrev", PREAMBLE + '''
#import "/config/abbrev.typ" as website
#import "/config/math.typ" as merged
#import "/config/diagrams.typ": *
''' + "\n".join(checks) + '''
= 数学记号
#set par(first-line-indent: 0pt, leading: 0.3em)
#table(columns: (auto, 1fr, auto, 1fr), inset: 4pt,
''' + "\n".join(cells) + '''
)
$ setof(x, x > 0), Cor_k, Sm/k, PST, frac(a, b), #Z, Supp X $
#align(center, diagram(
  node((0, 0), $Set$),
  node((1, 0), $Ab$),
  edge((0, 0), (1, 0), $Fun$, "->"),
))
''')
print(f"通过：文章首页、目录页码、分类编号、按节重置、跨节引用、公式编号、术语表、跨页、附录与 {len(definitions)} 个 Website 数学记号。")
