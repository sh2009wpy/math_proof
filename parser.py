#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""FML 前端：词法、AST 与语法分析。

从 checker.py 拆出的前端部分：词法分析、项与公式 AST 及其运算、
声明与动作节点、Parser。由 checker.py 导入使用。
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional


# ============================================================
# 错误
# ============================================================

class FmlError(Exception):
    """带位置的检查错误。"""

    def __init__(self, msg, line=None, col=None):
        self.msg = msg
        self.line = line
        self.col = col
        super().__init__(str(self))

    def __str__(self):
        if self.line is None:
            return self.msg
        return "第 %d 行第 %d 列: %s" % (self.line, self.col, self.msg)


# ============================================================
# 词法
# ============================================================

PUNCTS = ["->", "<=>", "&", "|", "~", "=", ";", "{", "}", "(", ")", "[", "]", ":", ".", ","]


@dataclass
class Tok:
    kind: str          # 'id' | 'num' | 'punc' | 'eof'
    value: str
    line: int
    col: int


def lex(src):
    toks = []
    i = 0
    line = 1
    col = 1
    n = len(src)
    while i < n:
        c = src[i]
        if c == "\n":
            i += 1
            line += 1
            col = 1
            continue
        if c in " \t\r":
            i += 1
            col += 1
            continue
        if src.startswith("//", i):
            while i < n and src[i] != "\n":
                i += 1
                col += 1
            continue
        if c.isdigit():
            j = i
            while j < n and src[j].isdigit():
                j += 1
            toks.append(Tok("num", src[i:j], line, col))
            col += j - i
            i = j
            continue
        if c.isalpha() or c == "_":
            j = i
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            toks.append(Tok("id", src[i:j], line, col))
            col += j - i
            i = j
            continue
        hit = None
        for p in PUNCTS:
            if src.startswith(p, i):
                hit = p
                break
        if hit is None:
            raise FmlError("无法识别的字符 %r" % c, line, col)
        toks.append(Tok("punc", hit, line, col))
        i += len(hit)
        col += len(hit)
    toks.append(Tok("eof", "", line, col))
    return toks


# ============================================================
# AST：项与公式
# ============================================================

@dataclass(frozen=True)
class Term:
    """项：常量/函数作用，或（未绑定的）变量名。

    变量与 0 元常量在语法上同形，靠作用域区分——变量只在
    「任何位置都不带参数」时成立。
    """
    name: str
    args: tuple = ()


@dataclass(frozen=True)
class FAtom:
    name: str
    args: tuple


@dataclass(frozen=True)
class FEq:
    lhs: Term
    rhs: Term


@dataclass(frozen=True)
class FNot:
    sub: object


@dataclass(frozen=True)
class FFalse:
    """恒假命题 `false`：矛盾消去（absurd）的结论、爆炸律（efq）的前提。"""


@dataclass(frozen=True)
class FAnd:
    a: object
    b: object


@dataclass(frozen=True)
class FOr:
    a: object
    b: object


@dataclass(frozen=True)
class FImp:
    a: object
    b: object


@dataclass(frozen=True)
class FAny:
    var: str
    body: object


@dataclass(frozen=True)
class FSome:
    var: str
    body: object


def render_term(t):
    if not t.args:
        return t.name
    return "%s(%s)" % (t.name, ", ".join(render_term(a) for a in t.args))


def render(f, min_prec=0):
    """把公式渲染成文本（只用于报错信息）。"""
    if isinstance(f, FAtom):
        s = f.name if not f.args else "%s(%s)" % (
            f.name, ", ".join(render_term(a) for a in f.args))
        p = 5
    elif isinstance(f, FEq):
        s = "%s = %s" % (render_term(f.lhs), render_term(f.rhs))
        p = 5
    elif isinstance(f, FNot):
        s = "~" + render(f.sub, 4)
        p = 4
    elif isinstance(f, FFalse):
        s = "false"
        p = 5
    elif isinstance(f, FAnd):
        s = "%s & %s" % (render(f.a, 3), render(f.b, 3))
        p = 3
    elif isinstance(f, FOr):
        s = "%s | %s" % (render(f.a, 3), render(f.b, 2))
        p = 2
    elif isinstance(f, FImp):
        s = "%s -> %s" % (render(f.a, 2), render(f.b, 1))
        p = 1
    elif isinstance(f, FAny):
        s = "any %s { %s }" % (f.var, render(f.body))
        p = 0
    elif isinstance(f, FSome):
        s = "exists %s { %s }" % (f.var, render(f.body))
        p = 0
    else:
        s = "<?>"
        p = 5
    if p < min_prec:
        s = "(%s)" % s
    return s


def quantifier_vars(f, acc=None):
    """公式里所有量词（any / exists）绑定的变量名。"""
    acc = set() if acc is None else acc
    if isinstance(f, (FAny, FSome)):
        acc.add(f.var)
        quantifier_vars(f.body, acc)
    elif isinstance(f, FNot):
        quantifier_vars(f.sub, acc)
    elif isinstance(f, (FAnd, FOr, FImp)):
        quantifier_vars(f.a, acc)
        quantifier_vars(f.b, acc)
    return acc


def free_vars_term(t, acc=None):
    acc = set() if acc is None else acc
    if not t.args:
        acc.add(t.name)
    for a in t.args:
        free_vars_term(a, acc)
    return acc


def subst_term(t, var, repl):
    if not t.args and t.name == var:
        return repl
    if not t.args:
        return t
    return Term(t.name, tuple(subst_term(a, var, repl) for a in t.args))


def subst_term_map(t, mapping):
    """同时把多个变量名换成项（定义展开用；避免逐个代入时互相污染）。"""
    if not t.args:
        return mapping.get(t.name, t)
    return Term(t.name, tuple(subst_term_map(a, mapping) for a in t.args))


def subst_formula_map(f, mapping, line=None, col=None):
    """同时把公式里的多个变量名换成项，带捕获检查（定义展开用）。"""
    if isinstance(f, FAtom):
        return FAtom(f.name, tuple(subst_term_map(t, mapping) for t in f.args))
    if isinstance(f, FEq):
        return FEq(subst_term_map(f.lhs, mapping), subst_term_map(f.rhs, mapping))
    if isinstance(f, FNot):
        return FNot(subst_formula_map(f.sub, mapping, line, col))
    if isinstance(f, FFalse):
        return f
    if isinstance(f, FAnd):
        return FAnd(subst_formula_map(f.a, mapping, line, col),
                    subst_formula_map(f.b, mapping, line, col))
    if isinstance(f, FOr):
        return FOr(subst_formula_map(f.a, mapping, line, col),
                   subst_formula_map(f.b, mapping, line, col))
    if isinstance(f, FImp):
        return FImp(subst_formula_map(f.a, mapping, line, col),
                    subst_formula_map(f.b, mapping, line, col))
    if isinstance(f, (FAny, FSome)):
        kw = "any" if isinstance(f, FAny) else "exists"
        for repl in mapping.values():
            if f.var in free_vars_term(repl):
                raise FmlError(
                    "变量捕获：代入项里的 %s 会被 %s %s 捕获；"
                    "请改定义里的量词名，或先用 rename 把名字错开"
                    % (f.var, kw, f.var), line, col)
        return type(f)(f.var, subst_formula_map(f.body, mapping, line, col))
    raise FmlError("内部错误：未知公式节点 %r" % (f,), line, col)


def subst(f, var, repl, line=None, col=None):
    """把公式里自由的 var 换成项 repl（捕获检查，撞上就报错）。"""
    if isinstance(f, FAtom):
        return FAtom(f.name, tuple(subst_term(t, var, repl) for t in f.args))
    if isinstance(f, FEq):
        return FEq(subst_term(f.lhs, var, repl), subst_term(f.rhs, var, repl))
    if isinstance(f, FNot):
        return FNot(subst(f.sub, var, repl, line, col))
    if isinstance(f, FFalse):
        return f
    if isinstance(f, FAnd):
        return FAnd(subst(f.a, var, repl, line, col), subst(f.b, var, repl, line, col))
    if isinstance(f, FOr):
        return FOr(subst(f.a, var, repl, line, col), subst(f.b, var, repl, line, col))
    if isinstance(f, FImp):
        return FImp(subst(f.a, var, repl, line, col), subst(f.b, var, repl, line, col))
    if isinstance(f, (FAny, FSome)):
        if f.var == var:
            return f          # 该绑定遮蔽了外层同名变量
        if f.var in free_vars_term(repl):
            kw = "any" if isinstance(f, FAny) else "exists"
            raise FmlError(
                "变量捕获：代入项里的 %s 会被 %s %s 捕获；"
                "请先用 rename 把名字错开" % (f.var, kw, f.var), line, col)
        return type(f)(f.var, subst(f.body, var, repl, line, col))
    raise FmlError("内部错误：未知公式节点 %r" % (f,), line, col)


def free_vars_formula(f, acc=None):
    """公式里自由出现的项名（常量 / 自由变量）。"""
    acc = set() if acc is None else acc
    if isinstance(f, FAtom):
        for t in f.args:
            free_vars_term(t, acc)
    elif isinstance(f, FEq):
        free_vars_term(f.lhs, acc)
        free_vars_term(f.rhs, acc)
    elif isinstance(f, FNot):
        free_vars_formula(f.sub, acc)
    elif isinstance(f, (FAnd, FOr, FImp)):
        free_vars_formula(f.a, acc)
        free_vars_formula(f.b, acc)
    elif isinstance(f, (FAny, FSome)):
        inner = set()
        free_vars_formula(f.body, inner)
        inner.discard(f.var)
        acc |= inner
    return acc


def names_in_formula(f, acc=None):
    """公式里出现过的所有名字：项名（常量 / 函数）、量词变量名。

    用来判断 rename 的新名字会不会撞车。故意取「出现过」的宽口径——
    只要名字露过面就拒绝，比精确判断「自由出现」更保守，但用户一眼能看懂。
    """
    acc = set() if acc is None else acc
    if isinstance(f, FAtom):
        for t in f.args:
            free_vars_term(t, acc)
    elif isinstance(f, FEq):
        free_vars_term(f.lhs, acc)
        free_vars_term(f.rhs, acc)
    elif isinstance(f, FNot):
        names_in_formula(f.sub, acc)
    elif isinstance(f, (FAnd, FOr, FImp)):
        names_in_formula(f.a, acc)
        names_in_formula(f.b, acc)
    elif isinstance(f, (FAny, FSome)):
        acc.add(f.var)
        names_in_formula(f.body, acc)
    return acc


def rename_bound_variable(f, old, new, line, col):
    """把公式里**第一处** `any old` / `exists old` 的绑定变量改名为 `new`。

    返回 (新公式, 是否找到)。找到的位置按「从外到内、从左到右」算，
    遇到 `any old` / `exists old` 就是它（内层同名的会被外层遮蔽，不去动）。
    """
    if isinstance(f, (FAny, FSome)):
        if f.var == old:
            if new in names_in_formula(f.body):
                raise FmlError(
                    "改名会撞车：%s 已经出现在 %s 里面，"
                    "换过去要么捕获变量、要么和里面那层重名；请另挑一个名字"
                    % (new, render(f)), line, col)
            return type(f)(new, subst(f.body, old, Term(new), line, col)), True
        body, found = rename_bound_variable(f.body, old, new, line, col)
        if not found:
            return f, False
        return type(f)(f.var, body), True
    if isinstance(f, FNot):
        sub, found = rename_bound_variable(f.sub, old, new, line, col)
        if not found:
            return f, False
        return FNot(sub), True
    if isinstance(f, (FAnd, FOr, FImp)):
        left, found = rename_bound_variable(f.a, old, new, line, col)
        if found:
            return type(f)(left, f.b), True
        right, found = rename_bound_variable(f.b, old, new, line, col)
        if not found:
            return f, False
        return type(f)(f.a, right), True
    return f, False


# ============================================================
# AST：声明与步骤
# ============================================================

@dataclass
class DFunc:
    name: str
    arity: int
    line: int
    col: int


@dataclass
class DPred:
    name: str
    arity: int
    line: int
    col: int


@dataclass
class DProp:
    name: str
    formula: object
    line: int
    col: int


@dataclass
class DDef:
    """定义声明（顶层或步骤位置）：`def f(x) = 项;` / `def P(x) <=> 公式;`。

    定义是保守扩张：检查时把符号展开成右边，不需要证明，也不能当公理。
    """
    name: str
    params: tuple
    kind: str           # "func" | "pred"
    body: object        # 已展开的项或公式
    line: int
    col: int


@dataclass
class DAxiom:
    names: list
    line: int
    col: int


@dataclass
class DProof:
    name: str
    steps: list
    line: int
    col: int


@dataclass
class ArgName:
    """参数是一个名字（可带实例化后缀）。"""
    name: str
    insts: list = field(default_factory=list)


@dataclass
class ArgTerm:
    """参数是一个项（给 refl 用）。"""
    term: Term


@dataclass
class ArgFormula:
    """参数是一条直接写出的公式（给 or 的目标用）。"""
    formula: object


@dataclass
class Action:
    kind: str                       # ref / apply / rw / sym / refl / left / right
                                    # and / or / rename / assume / ind / qed
    ref: Optional[str] = None
    insts: list = field(default_factory=list)
    args: list = field(default_factory=list)
    indices: Optional[list] = None
    hyp: object = None
    body: Optional[list] = None
    var: Optional[str] = None
    #: cases 用：[(label, 假设名, 分支步骤)]，顺序固定为 左(A) / 右(B)
    branches: Optional[list] = None
    #: cases / ex_elim 要证的目标（写在步骤名后面：`c: R cases[h] { … };`）
    goal: object = None
    #: ex_intro 的见证项（`ex_intro[x: 项, 步骤]`）
    witness: object = None
    #: ex_elim 块内的假设名（`y: hy { … }` 里的 hy）
    assume_name: Optional[str] = None


@dataclass
class Step:
    name: Optional[str]
    action: Action
    line: int
    col: int


# ============================================================
# 语法分析
# ============================================================

KEYWORD_ACTIONS = {"rename", "apply", "rw", "sym", "refl", "left", "right",
                   "and", "or", "absurd", "not_intro", "efq", "lem",
                   "dni", "dne", "ex_intro"}
#: 带 `{ ... }` 分支体的动作（分情况讨论）。
BRANCH_ACTIONS = {"cases"}
ALL_ACTIONS = (KEYWORD_ACTIONS | BRANCH_ACTIONS
               | {"assume", "ind", "qed", "ex_elim"})

#: 出现在动作参数位置时，说明这是一条内联公式而不是名字或项。
#: 「或」的另一边是随便哪个公式，写不出名字来，只能直接把它写进参数。
FORMULA_KEYWORDS = {"any", "exists", "false"}

#: 只用「名字 + [ ... ]」的简写动作。其余动作（or、assume、ind…）关键字后面
#: 直接跟参数字面量或 `{`，不靠 [` 和名字区分。
BRACKET_ACTIONS = {"rename", "apply", "rw", "sym", "refl", "left", "right", "and",
                   "absurd", "not_intro", "efq", "lem", "dni", "dne",
                   "ex_intro"}


def is_keyword_action(t, next_tok):
    """这个 token 是不是「用关键字写的动作」。用在动作位置（步骤开头）。

    必须独立成词：`or[h1, h2];` 的动作关键字 or 后面跟的是 `[`；
    而 `or(x) = y` 这种把 or 当函数名的写法，后面跟的就不是 `[`。
    """
    if t.kind != "id":
        return False
    if t.value in BRACKET_ACTIONS:
        return next_tok.kind == "punc" and next_tok.value == "["
    if t.value in ("or", "assume", "ind", "cases", "ex_elim"):
        return next_tok.kind == "punc" and next_tok.value in ("[", "{")
    return False



#: 参数位置里能接在名字后面的二元运算符。名字后面跟这些，说明那是内联公式。
BINARY_OPERATORS = {"&", "|", "->", "="}


class Parser:
    def __init__(self, toks):
        self.toks = toks
        self.i = 0

    # --- 基本工具 ---
    def peek(self, k=0):
        j = self.i + k
        return self.toks[j] if j < len(self.toks) else self.toks[-1]

    def at(self, value, k=0):
        return self.peek(k).value == value

    def advance(self):
        t = self.toks[self.i]
        if self.i < len(self.toks) - 1:
            self.i += 1
        return t

    def expect(self, value):
        t = self.peek()
        if t.value != value:
            got = t.value if t.kind != "eof" else "文件结尾"
            raise FmlError("期望 %r，实际是 %r" % (value, got), t.line, t.col)
        return self.advance()

    def expect_id(self):
        t = self.peek()
        if t.kind != "id":
            got = t.value if t.kind != "eof" else "文件结尾"
            raise FmlError("期望名字，实际是 %r" % (got,), t.line, t.col)
        return self.advance()

    def expect_num(self):
        t = self.peek()
        if t.kind != "num":
            raise FmlError("期望数字，实际是 %r" % (t.value,), t.line, t.col)
        return int(self.advance().value)

    def parse_dotted(self):
        parts = [self.expect_id().value]
        while self.at("."):
            self.advance()
            parts.append(self.expect_id().value)
        return ".".join(parts)

    # --- 顶层 ---
    def parse_file(self):
        decls = []
        while self.peek().kind != "eof":
            t = self.peek()
            kw = self.expect_id().value
            if kw == "func":
                name = self.expect_id().value
                self.expect(":")
                ar = self.expect_num()
                self.expect(";")
                decls.append(DFunc(name, ar, t.line, t.col))
            elif kw == "pred":
                name = self.expect_id().value
                self.expect(":")
                ar = self.expect_num()
                self.expect(";")
                decls.append(DPred(name, ar, t.line, t.col))
            elif kw == "prop":
                name = self.expect_id().value
                f = self.parse_formula()
                self.expect(";")
                decls.append(DProp(name, f, t.line, t.col))
            elif kw == "axiom":
                self.expect(":")
                names = [self.expect_id().value]
                while self.at(","):
                    self.advance()
                    names.append(self.expect_id().value)
                self.expect(";")
                decls.append(DAxiom(names, t.line, t.col))
            elif kw == "proof":
                name = self.expect_id().value
                self.expect("{")
                steps = self.parse_steps()
                self.expect("}")
                if self.at(";"):
                    self.advance()
                decls.append(DProof(name, steps, t.line, t.col))
            elif kw == "def":
                decls.append(self.parse_def(t.line, t.col))
            else:
                raise FmlError("未知的声明关键字 %r" % kw, t.line, t.col)
        return decls

    # --- 步骤 ---
    def parse_steps(self):
        steps = []
        while not self.at("}") and self.peek().kind != "eof":
            t = self.peek()
            # `def 名字 ...`：局部定义（`def: ...` 这种步骤名不算）
            if (t.kind == "id" and t.value == "def"
                    and self.peek(1).kind == "id" and not self.at(":", 1)):
                self.advance()
                steps.append(self.parse_def(t.line, t.col))
                continue
            steps.append(self.parse_step())
        return steps

    def parse_def(self, line, col):
        """解析 `def 名字[(参数, ...)] = 项;` 或 `<=> 公式;`（`def` 已读掉）。"""
        name = self.expect_id().value
        params = []
        if self.at("("):
            self.advance()
            if not self.at(")"):
                while True:
                    params.append(self.expect_id().value)
                    if self.at(","):
                        self.advance()
                        continue
                    break
            self.expect(")")
        if self.at("="):
            self.advance()
            body = self.parse_term()
            self.expect(";")
            return DDef(name, tuple(params), "func", body, line, col)
        if self.at("<=>"):
            self.advance()
            body = self.parse_formula()
            self.expect(";")
            return DDef(name, tuple(params), "pred", body, line, col)
        raise FmlError("def 后面要写 `= 项`（函数定义）或 `<=> 公式`（谓词定义）",
                       line, col)

    def parse_step(self):
        t = self.peek()
        # 裸 qed：`qed 名字;`
        if t.kind == "id" and t.value == "qed" and not self.at(":", 1):
            self.advance()
            ref = self.parse_dotted()
            self.expect(";")
            return Step(None, Action("qed", ref=ref), t.line, t.col)

        # `or[h1, h2];`：没有步骤名的动作。关键字必须独立成词（见 is_keyword_action），
        # 否则 `or(x) = y` 这种用同名函数写的步骤会被误认成动作。
        if is_keyword_action(t, self.peek(1)) and not self.at(":", 1):
            act = self.parse_action()
            self.expect(";")
            return Step(None, act, t.line, t.col)

        name_tok = self.expect_id()
        self.expect(":")
        # `c: 目标公式 cases[h] { … };`：分情况讨论要先说明证的是什么。
        goal, act = self.parse_cases_with_goal()
        if act is None:
            act = self.parse_action()
        self.expect(";")
        return Step(name_tok.value, act, name_tok.line, name_tok.col)

    def parse_cases_with_goal(self):
        """试读「目标公式 + cases / ex_elim」。不是这种写法就退回原位置，返回 (None, None)。"""
        start = self.i
        try:
            formula = self.parse_formula()
        except FmlError:
            self.i = start
            return None, None
        t = self.peek()
        if (t.kind == "id" and t.value in ("cases", "ex_elim")
                and self.at("[", 1)):
            act = self.parse_action()
            act.goal = formula
            return formula, act
        self.i = start
        return None, None

    def parse_action(self):
        t = self.peek()
        if t.kind != "id":
            raise FmlError("期望证明动作，实际是 %r" % (t.value,), t.line, t.col)
        kw = t.value

        if kw == "assume":
            self.advance()
            hyp = self.parse_formula()
            self.expect("{")
            body = self.parse_steps()
            self.expect("}")
            return Action("assume", hyp=hyp, body=body)

        if kw == "ind":
            self.advance()
            self.expect("[")
            var = self.expect_id().value
            self.expect("]")
            self.expect("{")
            body = self.parse_steps()
            self.expect("}")
            return Action("ind", var=var, body=body)

        if kw in BRANCH_ACTIONS:
            self.advance()
            self.expect("[")
            ref = self.parse_dotted()
            self.expect("]")
            self.expect("{")
            branches = []
            for label in ("left", "right"):
                label_tok = self.expect_id()
                if label_tok.value != label:
                    raise FmlError(
                        "cases 的分支必须按顺序写 left: 和 right:，这里期望 %s，实际是 %s"
                        % (label, label_tok.value), label_tok.line, label_tok.col)
                self.expect(":")
                name_tok = self.expect_id()
                self.expect("{")
                steps = self.parse_steps()
                self.expect("}")
                self.expect(";")
                branches.append((label, name_tok.value, steps))
            self.expect("}")
            return Action("cases", ref=ref, branches=branches)

        if kw == "qed":
            self.advance()
            return Action("qed", ref=self.parse_dotted())

        if kw == "ex_intro" and self.at("[", 1):
            self.advance()
            self.expect("[")
            var = self.expect_id().value
            self.expect(":")
            witness = self.parse_term()
            self.expect(",")
            arg = self.parse_element()
            self.expect("]")
            return Action("ex_intro", var=var, witness=witness, args=[arg])

        if kw == "ex_elim" and self.at("[", 1):
            self.advance()
            self.expect("[")
            ref = self.parse_dotted()
            self.expect(",")
            var = self.expect_id().value
            self.expect(",")
            hname = self.expect_id().value
            self.expect("]")
            self.expect("{")
            body = self.parse_steps()
            self.expect("}")
            return Action("ex_elim", ref=ref, var=var,
                          assume_name=hname, body=body)

        if kw in KEYWORD_ACTIONS and self.at("[", 1):
            self.advance()
            args = self.parse_arglist()
            indices = None
            if self.at("[") and self.peek(1).kind == "num":
                indices = self.parse_indices()
            return Action(kw, args=args, indices=indices)

        # 普通引用，可带实例化后缀
        ref = self.parse_dotted()
        insts = []
        indices = None
        while self.at("["):
            if self.peek(1).kind == "num":
                indices = self.parse_indices()
            else:
                self.advance()
                v = self.expect_id().value
                self.expect(":")
                term = self.parse_term()
                self.expect("]")
                insts.append((v, term))
        return Action("ref", ref=ref, insts=insts, indices=indices)

    def parse_arglist(self):
        self.expect("[")
        args = []
        if not self.at("]"):
            while True:
                args.append(self.parse_element())
                if self.at(","):
                    self.advance()
                    continue
                break
        self.expect("]")
        return args

    def parse_element(self):
        t = self.peek()
        if t.kind == "id" and t.value in ALL_ACTIONS and self.at("[", 1):
            return self.parse_action()
        if t.kind == "id" and t.value in FORMULA_KEYWORDS:
            return ArgFormula(self.parse_formula())
        if t.kind == "id":
            # 先按名字读：后面可能是项参数、实例化后缀，也可能是一条内联公式。
            name = self.parse_dotted()
            if self.at("("):
                args = self.parse_term_args()
                if self.at_operator():
                    # belong(zero, Nat) | even(zero)：读成了项，其实是公式
                    return ArgFormula(self.parse_formula_from(name, args))
                return ArgTerm(Term(name, tuple(args)))
            insts = []
            while self.at("[") and self.peek(1).kind != "num":
                self.advance()
                v = self.expect_id().value
                self.expect(":")
                term = self.parse_term()
                self.expect("]")
                insts.append((v, term))
            if not insts and self.at_operator():
                # belong(zero, Nat) | even(zero) / any 之类：内联公式
                return ArgFormula(self.parse_formula_from(name, ()))
            return ArgName(name, insts)
        if self.at("(") or self.at("~"):
            return ArgFormula(self.parse_formula())
        raise FmlError("期望名字或动作，实际是 %r" % (t.value,), t.line, t.col)

    def at_operator(self):
        """当前位置是不是公式里的二元运算符（用于认出内联公式）。"""
        t = self.peek()
        return t.kind == "punc" and t.value in BINARY_OPERATORS

    def parse_formula_from(self, name, args=()):
        """已经读掉名字（和它的项参数），把它当公式原子，接着解析其余运算符。

        只在参数位置用：那里第一个名字已经被当名字读掉了，不能再退回 parse_atom。
        优先级与 parse_formula 一致：`=` 原子 < `~` < `&` < `|` < `->`。
        """
        if self.at("="):
            self.advance()
            left = FEq(Term(name, tuple(args)), self.parse_term())
        else:
            left = FAtom(name, tuple(args))
        while self.at("&"):
            self.advance()
            left = FAnd(left, self.parse_not())
        while self.at("|"):
            self.advance()
            left = FOr(left, self.parse_and())
        if self.at("->"):
            self.advance()
            left = FImp(left, self.parse_imp())
        return left

    def parse_indices(self):
        self.expect("[")
        nums = [self.expect_num()]
        while self.at(","):
            self.advance()
            nums.append(self.expect_num())
        self.expect("]")
        return nums

    # --- 项与公式 ---
    def parse_term(self):
        name = self.expect_id().value
        args = self.parse_term_args()
        return Term(name, tuple(args))

    def parse_term_args(self):
        if not self.at("("):
            return []
        self.advance()
        args = []
        if not self.at(")"):
            while True:
                args.append(self.parse_term())
                if self.at(","):
                    self.advance()
                    continue
                break
        self.expect(")")
        return args

    def parse_formula(self):
        return self.parse_imp()

    def parse_imp(self):
        left = self.parse_or()
        if self.at("->"):
            self.advance()
            right = self.parse_imp()
            return FImp(left, right)
        return left

    def parse_or(self):
        left = self.parse_and()
        while self.at("|"):
            self.advance()
            left = FOr(left, self.parse_and())
        return left

    def parse_and(self):
        left = self.parse_not()
        while self.at("&"):
            self.advance()
            left = FAnd(left, self.parse_not())
        return left

    def parse_not(self):
        if self.at("~"):
            self.advance()
            return FNot(self.parse_not())
        return self.parse_atom()

    def parse_atom(self):
        t = self.peek()
        if t.kind == "id" and t.value == "any":
            self.advance()
            var = self.expect_id().value
            self.expect("{")
            body = self.parse_formula()
            self.expect("}")
            return FAny(var, body)
        if t.kind == "id" and t.value == "exists":
            self.advance()
            var = self.expect_id().value
            self.expect("{")
            body = self.parse_formula()
            self.expect("}")
            return FSome(var, body)
        if t.kind == "id" and t.value == "false":
            self.advance()
            return FFalse()
        if t.value == "(":
            self.advance()
            f = self.parse_formula()
            self.expect(")")
            return f
        if t.kind != "id":
            got = t.value if t.kind != "eof" else "文件结尾"
            raise FmlError("期望公式，实际是 %r" % (got,), t.line, t.col)
        name = self.expect_id().value
        args = self.parse_term_args()
        if self.at("="):
            self.advance()
            rhs = self.parse_term()
            return FEq(Term(name, tuple(args)), rhs)
        return FAtom(name, tuple(args))


