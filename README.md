# FML 证明检查器

![Version](https://img.shields.io/badge/version-0.4.0-blue)
![Python](https://img.shields.io/badge/python-3.7%2B-blue)
![Dependencies](https://img.shields.io/badge/dependencies-none-success)
![Tests](https://img.shields.io/badge/tests-129%20passed-success)

一个**从零手写、能读懂每一行**的一阶逻辑证明检查器：把证明写成 `.fml` 文件，一条命令检查它对不对。

> 检查器 **v0.4.0** ｜ 实现的 FML 语言规范 **v1.0** ｜ 更新记录见 [`CHANGELOG.md`](CHANGELOG.md)

- 三个文件：`checker.py`（检查器，1000 余行）+ `parser.py`（词法、AST 与语法分析，900 余行）+ `preprocess.py`（`#include` 预处理，100 余行），**只用标准库**，不需要 pip install 任何东西
- 一条动作 = 一条公式，不玩任何「黑盒自动化」；错了就告诉你**第几行第几列**、期望什么、你给了什么
- 语言规范在 [`FML_GRAMMAR.md`](FML_GRAMMAR.md)（v1.0，含完整例子与规则说明）
- 自带 129 条自测，**每条只管一件事**；`examples/` 里有从文档 §6 的归纳例子到**加法交换律**、**加法消去律**的完整证明，以及**或的引入与消去**的小例子

```console
$ python checker.py examples/comm_add.fml
✓ 全部通过：examples/comm_add.fml
```

把上面 `rw[h3, b]` 的两个参数写反成 `rw[b, h3]`，就会得到：

```console
第 19 行第 5 列: [demo.fml] rw 的第一个参数最外层必须是等式，实际是 belong(succ(zero), Nat)
```

## 为什么写这个

形式化证明工具（Coq / Lean / Isabelle）当然强大，但它们的证明脚本里塞满了自动化策略，读的人很难判断「这一步到底用了哪条规则」。
这个项目反过来：**每个步骤都只允许产生一条公式**，`qed` 时拿目标逐字比对，其余什么都不做。代价是证明写得长，好处是——

- 任何一步都能人工复核；
- 检查器本身可以被读完（1500 行，无依赖）；
- 报错信息就是学习材料。

它更像「一阶逻辑的汇编器」：把每一步摊开写，而不是替你猜。

## 快速开始

```bash
git clone https://github.com/sh2009wpy/math_proof.git
cd math_proof

python checker.py examples/doc_section6.fml      # 带归纳的完整例子
python checker.py examples/comm_add.fml          # 加法交换律（88 步，逐步骤注释）
python checker.py examples/add_cancel.fml        # 加法消去律（需要 succ 单射公理）
python checker.py examples/or_demo.fml           # 或的引入与消去（两个小例子）
python checker.py examples/neg_demo.fml          # 否定与经典逻辑（矛盾律、逆否、德摩根）
python checker.py examples/group_demo.fml        # 群论：单位元唯一与左右消去律
python checker.py examples/nonzero_shift.fml     # 归纳 + 否定：非零自然数加在右边会改变原数
python checker.py examples/include_demo/main.fml  # #include 两层嵌套引入
python checker.py examples/quantifier_duality.fml # 量词对偶：any 与 ~exists
python checker.py --version                      # fml-checker 0.4.0（FML 语言规范 v1.0）
python tests.py                                  # 全部自测（129 条）
```

要求 Python 3.7+（用到 `dataclasses`，所以不低于 3.7；开发与测试环境是 3.13），无第三方依赖。

## 语言长什么样

最小的完整例子，证的是 `belong(one, Nat)`：

```fml
func Nat: 0;                // 0 元函数 = 常量
func zero: 0;
func one: 0;
func succ: 1;               // 1 元函数
pred belong: 2;             // 2 元谓词

prop h1 belong(zero, Nat);
prop h2 any x { belong(x, Nat) -> belong(succ(x), Nat) };
prop h3 succ(zero) = one;
axiom: h1, h2, h3;

prop p1 belong(one, Nat);   // 要证的目标

proof p1 {
    a: h2[x: zero];         // ∀x. belong(x,Nat) -> belong(succ(x),Nat)  实例化 x:=zero
    b: apply[a, h1];        // 假言推理，得 belong(succ(zero), Nat)
    c: rw[h3, b];           // 用 succ(zero) = one 重写，得 belong(one, Nat)
    qed c;
};
```

核心约定一句话：**一个步骤就是一条公式**。`c: rw[h3, b];` 不是在“执行重写”，而是把「`belong(one, Nat)` 成立」这条命题命名为 `c`。
所以动作之间可以嵌套——内层先算出公式，当外层的参数：

```fml
rw[sym[h3], b]              // 反向用等式
apply[a, apply[b, h1]]      // 嵌套的假言推理
rw[h4[a: x][b: zero], b]    // 实例化后直接当参数
```

想自己写一个证明，只要四步：

1. 用 `func` / `pred` 声明函数和谓词的元数；
2. 把前提写成 `prop`，需要当公理的列进 `axiom:`；
3. 把要证的结论也声明成 `prop`，再写 `proof 名字 { … }`，**每行一个动作**，每个动作产出一条公式；
4. 最后 `qed 最后一步的名字;`——它会和结论逐字比对。

写错了不用猜：报错会告诉你哪一行、期望什么、你实际给了什么。

> **小技巧：把 `∀` 都写在最前面。**
> `any` 引入只能靠 `ind`（每个 `ind` 就是一次真实的归纳），所以想让 `y`、`z` 当「随便哪个」用时，
> 把它们写成**连续的三层 `any`、中间不夹 `->`**——`proof` 会一次性把它们拆成变量，只剩真正要归纳的变量用一次 `ind`。
> `add_cancel.fml` 就是靠这条把证明压到 20 来步；如果反过来写成
> `any x { belong(x,Nat) -> any y { … } }`，那 `y` 也得再写一遍归纳，步数会翻好几倍。

## 「或」长什么样

`examples/or_demo.fml` 演示了两种用法。**引入**：两个都写名字，有一个确实为真就够。

```fml
c: or[hS, hP];               // hS 为真 ⇒ 得 S | P（顺序照参数）
```

**消去**（分情况讨论）：目标写在步骤名后面，两支各假设一边、各自 `qed` 交代自己证到了目标。

```fml
c: R cases[hPQ] {
    left:  lp { a: apply[hPR, lp]; qed a; };   // 假设 P，证到 R
    right: rq { b: apply[hQR, rq]; qed b; };   // 假设 Q，证到 R
};
```

两支的 `qed` 会**当场**和目标逐字比对，对不上就指出是 `left` 还是 `right`——
不用等到最后才发现分情况分错了。

## 「存在」长什么样

公式写法和 `any` 对称：`exists x { P(x) }`。**引入**用 `ex_intro` 给出见证项：

```fml
e: ex_intro[x: zero, h];     // h : P(zero)  ⇒  e : exists x { P(x) }
```

**消去**用 `ex_elim`，先写目标、块内用 `qed` 收尾；块里 `y` 是固定变量，假设 `hy : P(y)`：

```fml
c: Q ex_elim[he, y, hy] {     // he : exists x { P(x) }
    q: hq;                        // hq : Q
    qed q;
};
```

`exists` 的变量同样不允许遮蔽外层变量；`rename` 也能改 `exists` 的绑定变量，`rw` 会检查捕获。

## 能证到什么程度

`examples/comm_add.fml` 是**加法交换律**的完整证明，从四条公理出发：

```
zero_is_nat, succ_closes_nat, add_zero_left, add_succ_left
                              ↓
add_zero_right      add(y, zero) = y                 （对 y 归纳）
add_succ_right      add(u, succ(w)) = succ(add(u, w)) （对 w 归纳 + 内层对 u 归纳）
                              ↓
add_comm            add(x, y) = add(y, x)            （对 x 归纳 + 内层对 y 归纳）
```

证法是一条线：先对 `y` 归纳证 `add(y,zero) = y`，再对 `w` 归纳证 `add(u,succ(w)) = succ(add(u,w))`，最后对 `x` 归纳得交换律。

正文逐步注释在 [`examples/comm_add.fml`](examples/comm_add.fml)（88 步）。

另外 [`examples/add_cancel.fml`](examples/add_cancel.fml) 证了**加法消去律**
`add(x, y) = add(x, z) -> y = z`：多一条公理 `succ_injective`（`succ` 不撞车），
只对 `x` 归纳一次，两个下标变量的 `∀` 靠「写在最前面」交给 `proof` 自动拆开。

## 支持的动作

| 动作 | 形式 | 说明 |
|---|---|---|
| 引用 / 实例化 | `h`、`h[x: zero]`、`h[y: zero][x: x]` | 多层实例化从左往右剥 |
| 蕴含消去 | `apply[A -> B, A]` | 前提可以是名字、实例化名或嵌套动作 |
| 等式重写 | `rw[eq, 步骤]`、`rw[eq, 步骤][2, 4]` | 默认替换全部出现，可指定第几个 |
| 等式对调 / 反射 | `sym[eq]`、`refl[项]` | 不用前提 |
| 合取 | `left[..]`、`right[..]`、`and[.., ..]` | 拆分与合并 |
| 或引入 | `or[h1, h2]` | 两个都是名字；至少一个确实为真 ⇒ `h1 \| h2`（顺序按参数） |
| 或消去 | `c: C cases[h] { left: l { …; qed x; }; right: r { …; qed y; }; };` | 两支各假设一边、各自 `qed` 到 `C` ⇒ `C` |
| 否定引入 | `n: not_intro[h]` | `h : A -> false` ⇒ `~A` |
| 否定消去 | `f: absurd[a, na]` | `A` 与 `~A` 互为否定 ⇒ `false` |
| 爆炸律 | `e: efq[A]` | 不用前提，得 `false -> A` |
| 排中律 | `c: lem[A]` | 得 `A \| ~A` |
| 双重否定 | `n: dni[h]`、`d: dne[h]` | `A` ⇒ `~~A`；`~~A` ⇒ `A` |
| 变量改名 | `rename[命题, x, y]` | 任意一层的绑定变量都能改，主动避开变量捕获 |
| 蕴含引入 | `assume A { … };` → `块.步骤` | 整块等于 `A -> 步骤` |
| 归纳 | `ind[x] { base: …; step: … };` | 结果 `any x { belong(x,Nat) -> P(x) }` |
| 存在引入 | `ex_intro[x: 项, 步骤]` | `P(t)` ⇒ `exists x { P(x) }` |
| 存在消去 | `c: C ex_elim[e, y, hy] { …; qed z; };` | `exists x { P(x) }` ⇒ `C`（块内假设 `P(y)`） |
| 收尾 | `qed 名字;` | 与目标结构比对 |

详细规则（含边界情况与理由）见 [`FML_GRAMMAR.md`](FML_GRAMMAR.md) 第 5 节。

## 定义 `def`

`def` 是**保守扩张**：只是给符号一个可完全展开的缩写，不需要证明，也不能当公理。

```fml
def one = succ(zero);              // 0 元函数定义
def double(x) = add(x, x);         // 带参数函数定义
def True <=> zero = zero;          // 0 元谓词定义
def Alias(x) <=> belong(x, Nat);   // 带参数谓词定义
```

- 检查器在检查项/公式前把定义展开，`qed` / `rw` / `rename` / 实例化 / `ind` 都在展开后的公式上工作。
- 只能非递归定义（右边只能引用参数和之前已声明/定义的符号）；`add` 这类递归函数仍用 `func` + 公理。
- `def` 可写在顶层，也可写在 `proof` 体或 `assume` / `ind` / `cases` 块内作局部定义（出块失效）。
- 定义名不能进 `axiom:`，也不能当 `proof` 的目标。

## 文件引入 `#include`

用一行 `#include "文件.fml"` 把另一个文件的代码放到当前位置，由独立的 `preprocess.py` 负责展开：

```fml
#include "axioms.fml"
```

- 相对路径按**当前文件所在目录**解析，也支持绝对路径；被引入文件里还可以继续 `#include`（支持嵌套）。
- 被 include 文件里的 `proof` 声明会被删掉，其目标命题自动加入 `axiom:`，主文件可直接当公理使用；**这一步不校验被删掉的 proof**，顶层主文件自己的 proof 仍照常检查。
- 展开后的源码再交给原来的检查流程，其余检查规则不变。
- 循环 include（包括文件引入自己）会报错并给出引用链；文件不存在、非 UTF-8、指令格式不对都有明确报错。
- 想先看展开结果，可单独运行：`python preprocess.py examples/include_demo/main.fml`。

标准库目录 `std/` 存放可复用的标准文件：`std/nat.fml` 给出自然数的声明（`Nat` / `zero` / `succ` / `add` / `belong`）、定义（`one`、`two`）、公理（`zero_is_nat`、`succ_closes_nat`、`add_zero_left`、`add_succ_left`、`succ_injective`）以及常用定理的证明（`one_is_nat`、`two_is_nat`、`add_zero_right`、`add_succ_right`、`add_comm`），在证明开头写 `#include "../../std/nat.fml"` 即可引入；单独检查该文件时会逐条验证这些证明，被 include 时则按上面的规则转成公理。

## 报错长什么样

错误一律带位置和「期望 / 实际」，方便直接定位：

```
第 19 行第 5 列: [demo.fml] rw 的第一个参数最外层必须是等式，实际是 belong(succ(zero), Nat)

第 17 行第 5 列: [demo.fml] 前提对不上：需要 belong(zero, Nat)，给的是 succ(zero) = one

第 20 行第 5 列: [demo.fml] qed 对不上目标：
  目标   belong(one, Nat)
  实际   belong(succ(zero), Nat)

第 9 行第 5 列: [capture.fml] 变量捕获：代入项里的 y 会被 any y 捕获；请先用 rename 把名字错开

第 8 行第 28 列: [or_demo.fml] cases 的 left 分支和声明的目标对不上：
  目标     R
  这一支   P | Q

第 7 行第 5 列: [or_demo.fml] cases 的 left 分支没有 qed 收尾，没法说明这一支证到了 R
```

## 已知限制

诚实列一下，全部对应 `FML_GRAMMAR.md` 第 7 节：

- **定义只支持非递归**：`def` 是宏展开，递归函数（如 `add`）仍需 `func` + 公理
- **`ex_intro` 只能替换见证项的全部出现**：`P(zero, zero)` 得 `exists x { P(x, x) }`，暂不能只替换其中一部分出现
- **`|` 没有交换律**：`or[h1, h2]` 得的就是 `h1 | h2`，而 `qed` 逐字比对，所以 `P | Q` 和 `Q | P` 不算同一条
- **`or` 的另一边也得写成名字**：想得 `A | B`，就得有一个装着 `B` 的名字（`prop hB B;` 声明即可，不用是公理）
- **`ind` 只认 `Nat`**：归纳固定用 `belong` / `zero` / `succ` / `Nat` 这套名字，扩到别的类型要先加结构声明
- **`exists` 目标不自动拆开**：与 `any` 不同，证 `exists x { ... }` 必须显式用 `ex_intro` 给出见证
- **没有自动化**：没有等式传递动作、没有 `simp`，`rw` 要人算「第几个出现」，所以证明偏长
- **实例化只在连续的 `any` 链里找**：量词藏在 `->` 后面时，要先 `apply` 剥一层再实例化
- **不支持前向引用**：只能引用前面已经声明/证完的东西

## 项目结构

```
parser.py                   # 前端：词法 → 语法 → AST（项/公式、声明、动作）
preprocess.py               # 预处理器：展开 #include（可单独运行查看展开结果）
checker.py                  # 检查器：名字检查 → 作用域 → 动作求值 → qed 比对 + 命令行入口
FML_GRAMMAR.md              # 语言规范 v1.0（规则、边界、完整例子、待定项）
CHANGELOG.md                # 更新记录（检查器版本 0.4.0）
tests.py                    # 129 条自测，按功能分组，含各种应当报错的用例
examples/
  doc_section6.fml           # 文档 §6 的归纳例子
  comm_add.fml               # 加法交换律
  add_cancel.fml             # 加法消去律
  or_demo.fml                # 或的引入（or）与消去（cases）
  neg_demo.fml               # 否定与经典逻辑：矛盾律、逆否、爆炸、DNE、德摩根律
  group_demo.fml             # 群论：单位元唯一与左右消去律
  nonzero_shift.fml          # 归纳 + 否定：非零自然数加在右边会改变原数
  include_demo/main.fml      # #include 演示：引入 std/nat.fml 标准库
  quantifier_duality.fml     # 量词对偶：any x { P(x) } 与 ~exists x { ~P(x) }
std/
  nat.fml                    # 自然数标准库：声明、定义 one/two、五条公理、五条定理（含 add_comm）
```

`parser.py` + `checker.py` 内部：

| 部分 | 作用 |
|---|---|
| `lex` | 切 token，每个 token 带行列号，报错全靠它 |
| `Parser` | 声明层 + 项 / 公式的递归下降，`->` 右结合 |
| `Term` / `FAtom` / `FEq` / `FAnd` / `FOr` / `FImp` / `FNot` / `FAny` / `FSome` | 不可变数据类，直接结构比较 |
| `check_term` / `check_formula` | 谓词元数、函数元数、未声明名字 |
| `Scope` / `AssumeBlock` | 步骤名、假设块、量词变量，内层遮蔽外层 |
| `Checker` | 每个动作算出一条公式，`qed` 与目标比对 |

## 测试

```console
$ python tests.py
通过 129 / 129
```

129 条用例按功能分成 16 组，每条只验证一件独立的事：示例文件整体回归；`#include` 预处理（标准库、嵌套、proof 体内展开、被 include 文件的 proof 转公理并删除、循环引用、缺失文件、格式错误）；声明与名字；
未证的 prop 不能当已证事实（直接引用、用于 `and`、用于 `qed`、用作 `cases` 前提）；
量词不得遮蔽外层变量（含 `rw` 不捕获）；
量词实例化（含两种变量捕获）；`apply`；`rw` / `sym` / `refl`；合取；`assume` 与 `h.a`；
`rename`；`ind` / 目标带 `any` / `qed`；或的引入 `or`；或的消去 `cases`；
否定与经典逻辑（`not_intro` / `absurd` / `efq` / `lem` / `dni` / `dne`）；
存在量词 `exists`（`ex_intro` / `ex_elim`、`rename`、捕获与作用域约束）。
为了确认不是「凑数」，往 `checker.py` 里逐个注入过 13 种缺陷（判据恒通过、分支不比对目标、
分支共用作用域、捕获不报错、`qed` 不比对、关键字失效…），每一种都至少让一条用例变红。

## 版本

| | 版本 | 说明 |
|---|---|---|
| 检查器 | **v0.4.0** | 新增存在量词 `exists` 及 `ex_intro` / `ex_elim`、量词对偶示例；自测 129 条 |
| 检查器（旧） | v0.3.0 | 否定与经典逻辑规则、`def` 定义、`#include` 预处理与标准库 `std/nat.fml`；自测 108 条 |
| 检查器（旧） | v0.2.1 | 修健全性漏洞：未证的 prop 不能当已证事实、禁止量词遮蔽外层变量、`rw` 补捕获检查；自测 48 条 |
| 检查器（旧） | v0.2.0 | 新增「或」的引入与消去；修掉关键字遮蔽与 GBK 崩溃；自测 40 条按功能分组 |
| 检查器（旧） | v0.1.0 | 首个可用版本：等式与归纳都能查 |
| FML 语言规范 | **v1.0** | 见 [`FML_GRAMMAR.md`](FML_GRAMMAR.md)，与检查器版本独立演进 |

两者的关系：`checker.py` 实现的是「语言规范 v1.0 的一个构造性片段」；检查器自己的版本号（语义化版本）记在 [`CHANGELOG.md`](CHANGELOG.md)，带 `v0.1.0`、`v0.2.1`、`v0.3.0`、`v0.4.0` 的 tag 见 [Releases](https://github.com/sh2009wpy/math_proof/releases)。

## 许可

尚未选择开源许可。想复用或引用的话，先开个 issue 说一声。
