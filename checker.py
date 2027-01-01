#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""FML 证明检查器

按 FML_GRAMMAR.md 实现：一阶证明语言（带等式与归纳）。
词法、AST 与语法分析在 parser.py 中。

用法:
    python checker.py <文件.fml>        # 检查，成功返回 0，报错返回 1
    python checker.py --version         # 打印版本号

实现说明见 README.md。
"""

from __future__ import annotations

import os
import sys
from dataclasses import dataclass, field
from typing import Optional

from preprocess import expand_includes
from parser import (
    FmlError, PUNCTS, Tok, lex,
    Term, FAtom, FEq, FNot, FFalse, FAnd, FOr, FImp, FAny, FSome,
    render_term, render, quantifier_vars, free_vars_term,
    subst_term, subst_term_map, subst_formula_map, subst,
    names_in_formula, free_vars_formula, rename_bound_variable,
    DFunc, DPred, DProp, DDef, DAxiom, DProof,
    ArgName, ArgTerm, ArgFormula, Action, Step,
    KEYWORD_ACTIONS, BRANCH_ACTIONS, ALL_ACTIONS, FORMULA_KEYWORDS,
    BRACKET_ACTIONS, BINARY_OPERATORS, is_keyword_action, Parser,
)

#: 检查器自身的版本（语义化版本号，见 CHANGELOG.md）
__version__ = "0.4.0"

#: 实现的 FML 语言规范版本（见 FML_GRAMMAR.md）
__language_version__ = "1.0"


# ============================================================
# 名字检查
# ============================================================

class Program:
    def __init__(self):
        self.funcs = {}       # 名字 -> 元数
        self.preds = {}       # 名字 -> 元数
        self.props = {}       # 名字 -> 公式
        self.axioms = set()
        self.defs = {}        # 名字 -> DDef（顶层定义）


def check_term(t, bound, prog, line, col):
    if not t.args:
        if t.name in bound:
            return
        if t.name in prog.funcs:
            if prog.funcs[t.name] != 0:
                raise FmlError(
                    "函数 %s 需要 %d 个参数，这里没给"
                    % (t.name, prog.funcs[t.name]), line, col)
            return
        if t.name in prog.preds:
            raise FmlError("%s 是谓词，不能当项用" % t.name, line, col)
        raise FmlError("未声明的名字 %s" % t.name, line, col)
    if t.name in bound:
        raise FmlError("变量 %s 不能带参数" % t.name, line, col)
    if t.name not in prog.funcs:
        if t.name in prog.preds:
            raise FmlError("%s 是谓词，不能当函数用" % t.name, line, col)
        raise FmlError("未声明的函数 %s" % t.name, line, col)
    if prog.funcs[t.name] != len(t.args):
        raise FmlError(
            "函数 %s 需要 %d 个参数，实际给了 %d 个"
            % (t.name, prog.funcs[t.name], len(t.args)), line, col)
    for a in t.args:
        check_term(a, bound, prog, line, col)


def check_formula(f, bound, prog, line, col):
    if isinstance(f, FAtom):
        if f.name not in prog.preds:
            if f.name in prog.funcs:
                raise FmlError("%s 是函数，不能当谓词用" % f.name, line, col)
            raise FmlError("未声明的谓词 %s" % f.name, line, col)
        if prog.preds[f.name] != len(f.args):
            raise FmlError(
                "谓词 %s 需要 %d 个参数，实际给了 %d 个"
                % (f.name, prog.preds[f.name], len(f.args)), line, col)
        for t in f.args:
            check_term(t, bound, prog, line, col)
    elif isinstance(f, FEq):
        check_term(f.lhs, bound, prog, line, col)
        check_term(f.rhs, bound, prog, line, col)
    elif isinstance(f, FNot):
        check_formula(f.sub, bound, prog, line, col)
    elif isinstance(f, FFalse):
        pass
    elif isinstance(f, (FAnd, FOr, FImp)):
        check_formula(f.a, bound, prog, line, col)
        check_formula(f.b, bound, prog, line, col)
    elif isinstance(f, (FAny, FSome)):
        if f.var in bound:
            raise FmlError(
                "量词变量 %s 和外层已有的变量重名：不允许遮蔽外层变量，请换一个名字"
                % f.var, line, col)
        if f.var == "false":
            raise FmlError("量词变量 false 是保留字，请换一个", line, col)
        if f.var in prog.funcs or f.var in prog.preds or f.var in prog.props:
            raise FmlError(
                "量词变量 %s 和已声明的名字重名，请换一个" % f.var, line, col)
        check_formula(f.body, bound | {f.var}, prog, line, col)
    else:
        raise FmlError("内部错误：未知公式节点 %r" % (f,), line, col)


# ============================================================
# 作用域
# ============================================================

@dataclass
class AssumeBlock:
    name: str
    hyp: object
    line: int = 0
    col: int = 0
    steps: dict = field(default_factory=dict)
    blocks: dict = field(default_factory=dict)


class Scope:
    def __init__(self, parent=None):
        self.parent = parent
        self.steps = {}     # 名字 -> 公式
        self.blocks = {}    # 名字 -> AssumeBlock
        self.vars = set()   # 量词变量 / 归纳变量
        self.defs = {}      # 名字 -> DDef（本块的局部定义）

    def add_var(self, v):
        self.vars.add(v)

    def find_step(self, n):
        s = self
        while s is not None:
            if n in s.steps:
                return s.steps[n]
            s = s.parent
        return None

    def find_block(self, n):
        s = self
        while s is not None:
            if n in s.blocks:
                return s.blocks[n]
            s = s.parent
        return None

    def find_def(self, n):
        s = self
        while s is not None:
            if n in s.defs:
                return s.defs[n]
            s = s.parent
        return None

    def var_names(self):
        out = set()
        s = self
        while s is not None:
            out |= s.vars
            s = s.parent
        return out

    def local_names(self):
        out = set()
        s = self
        while s is not None:
            out |= set(s.steps) | set(s.blocks) | s.vars | set(s.defs)
            s = s.parent
        return out


# ============================================================
# 等式重写
# ============================================================

def rewrite(formula, lhs, rhs, indices, line, col):
    """把 formula 里的 lhs（项）换成 rhs。

    indices 为 None 时全换；否则只换指定序号（从 1 开始，按从左往右、
    先外层后内层的顺序数，匹配上就不再往里面钻）。
    """
    count = [0]
    want = None if indices is None else set(indices)

    def do_term(t):
        if t == lhs:
            count[0] += 1
            if want is None or count[0] in want:
                return rhs
            return t
        if not t.args:
            return t
        return Term(t.name, tuple(do_term(a) for a in t.args))

    def do(f):
        if isinstance(f, FAtom):
            return FAtom(f.name, tuple(do_term(t) for t in f.args))
        if isinstance(f, FEq):
            return FEq(do_term(f.lhs), do_term(f.rhs))
        if isinstance(f, FNot):
            return FNot(do(f.sub))
        if isinstance(f, FFalse):
            return f
        if isinstance(f, FAnd):
            return FAnd(do(f.a), do(f.b))
        if isinstance(f, FOr):
            return FOr(do(f.a), do(f.b))
        if isinstance(f, FImp):
            return FImp(do(f.a), do(f.b))
        if isinstance(f, (FAny, FSome)):
            if f.var in free_vars_term(rhs):
                kw = "any" if isinstance(f, FAny) else "exists"
                raise FmlError(
                    "变量捕获：等式右边的 %s 会被 %s %s 捕获；"
                    "请先用 rename 把名字错开" % (f.var, kw, f.var), line, col)
            return type(f)(f.var, do(f.body))
        raise FmlError("内部错误：未知公式节点 %r" % (f,), line, col)

    out = do(formula)
    if count[0] == 0:
        raise FmlError(
            "等式左边 %s 在目标公式里一次都没出现，这条等式用不上"
            % render_term(lhs), line, col)
    if want is not None:
        over = [i for i in sorted(want) if i < 1 or i > count[0]]
        if over:
            raise FmlError(
                "下标 %s 超出范围：%s 在公式里只出现 %d 次"
                % (", ".join(str(i) for i in over), render_term(lhs), count[0]),
                line, col)
    return out


def replace_term_occurrences(formula, old, new):
    """把公式里项 old 的所有出现换成项 new，返回 (新公式, 替换次数)。

    不进入「绑定了 old 中自由变量」的量词内部，避免把约束变量和自由变量搞混。
    """
    count = [0]

    def do_term(t):
        if t == old:
            count[0] += 1
            return new
        if not t.args:
            return t
        return Term(t.name, tuple(do_term(a) for a in t.args))

    def do(f):
        if isinstance(f, FAtom):
            return FAtom(f.name, tuple(do_term(t) for t in f.args))
        if isinstance(f, FEq):
            return FEq(do_term(f.lhs), do_term(f.rhs))
        if isinstance(f, FNot):
            return FNot(do(f.sub))
        if isinstance(f, FFalse):
            return f
        if isinstance(f, FAnd):
            return FAnd(do(f.a), do(f.b))
        if isinstance(f, FOr):
            return FOr(do(f.a), do(f.b))
        if isinstance(f, FImp):
            return FImp(do(f.a), do(f.b))
        if isinstance(f, (FAny, FSome)):
            if f.var in free_vars_term(old):
                return f
            return type(f)(f.var, do(f.body))
        raise FmlError("内部错误：未知公式节点 %r" % (f,))

    return do(formula), count[0]


# ============================================================
# 检查器
# ============================================================

class Checker:
    def __init__(self):
        self.prog = Program()
        self.goal_inner = None       # 去掉最外层 any 之后的目标
        self.goal_vars = set()       # 目标里被 any 绑住的变量名
        self.qed_seen = False
        self.proven = set()          # 已经证完的 prop，可以当前提用
        self.branch_stack = []      # cases 分支的 qed 记账（可嵌套）
        self.current_branch = None  # 当前在哪个分支里

    def flat_true_props(self):
        """当前能直接当「真」用的名字：已知公理 + 本证明里证出来的。

        只认**平铺**的名字——藏在 assume 块 / ind 块里的步骤带前提，
        或者说跟当前作用域绑定，不能算无条件成立。
        """
        return set(self.prog.axioms) | self.proven

    def is_established(self, name, scope):
        """这个名字是不是「实实在在握在手里」的命题。

        平铺的步骤 / 公理 / 已证 prop 算；带点号的（藏在 assume、ind 里）不算，
        因为它身上包着前提，不能当无条件事实用。
        """
        if name in self.flat_true_props():
            return True
        return "." not in name and name in scope.steps

    # ---------- 定义展开 ----------

    def lookup_def(self, name, scope):
        if scope is not None:
            d = scope.find_def(name)
            if d is not None:
                return d
        return self.prog.defs.get(name)

    def expand_term(self, t, scope, line, col):
        """把项里的定义符号展开成右边的项（保守扩张，纯语法替换）。"""
        d = self.lookup_def(t.name, scope)
        if d is not None and d.kind == "pred":
            raise FmlError("%s 是谓词，不能当项用" % d.name, line, col)
        if d is not None and d.kind == "func":
            if len(t.args) != len(d.params):
                raise FmlError(
                    "函数 %s 需要 %d 个参数，实际给了 %d 个"
                    % (d.name, len(d.params), len(t.args)), line, col)
            args = [self.expand_term(a, scope, line, col) for a in t.args]
            return subst_term_map(d.body, dict(zip(d.params, args)))
        if not t.args:
            return t
        return Term(t.name, tuple(self.expand_term(a, scope, line, col)
                                  for a in t.args))

    def expand_formula(self, f, scope, line, col):
        """把公式里的定义符号展开成右边的公式（带捕获检查）。"""
        if isinstance(f, FAtom):
            d = self.lookup_def(f.name, scope)
            if d is not None and d.kind == "func":
                raise FmlError("%s 是函数，不能当谓词用" % d.name, line, col)
            if d is not None and d.kind == "pred":
                if len(f.args) != len(d.params):
                    raise FmlError(
                        "谓词 %s 需要 %d 个参数，实际给了 %d 个"
                        % (d.name, len(d.params), len(f.args)), line, col)
                args = [self.expand_term(t, scope, line, col) for t in f.args]
                return subst_formula_map(d.body, dict(zip(d.params, args)),
                                         line, col)
            return FAtom(f.name, tuple(self.expand_term(t, scope, line, col)
                                       for t in f.args))
        if isinstance(f, FEq):
            return FEq(self.expand_term(f.lhs, scope, line, col),
                       self.expand_term(f.rhs, scope, line, col))
        if isinstance(f, FNot):
            return FNot(self.expand_formula(f.sub, scope, line, col))
        if isinstance(f, FFalse):
            return f
        if isinstance(f, FAnd):
            return FAnd(self.expand_formula(f.a, scope, line, col),
                        self.expand_formula(f.b, scope, line, col))
        if isinstance(f, FOr):
            return FOr(self.expand_formula(f.a, scope, line, col),
                       self.expand_formula(f.b, scope, line, col))
        if isinstance(f, FImp):
            return FImp(self.expand_formula(f.a, scope, line, col),
                        self.expand_formula(f.b, scope, line, col))
        if isinstance(f, (FAny, FSome)):
            return type(f)(f.var, self.expand_formula(f.body, scope, line, col))
        raise FmlError("内部错误：未知公式节点 %r" % (f,), line, col)

    def _check_def(self, d, scope):
        """检查并展开一条定义声明，返回 body 已展开的 DDef。"""
        prog = self.prog
        line, col = d.line, d.col
        if d.name == "false":
            raise FmlError("false 是内置的恒假命题，不能当定义的名字", line, col)
        if (d.name in prog.funcs or d.name in prog.preds
                or d.name in prog.props or d.name in prog.defs):
            raise FmlError("名字 %s 已经声明过了" % d.name, line, col)
        if scope is not None and d.name in scope.local_names():
            raise FmlError("名字 %s 在本作用域里已经用了" % d.name, line, col)
        seen = set()
        for p in d.params:
            if p == "false":
                raise FmlError("定义 %s 的参数不能叫 false" % d.name, line, col)
            if p in seen:
                raise FmlError("定义 %s 的参数 %s 重复了" % (d.name, p),
                               line, col)
            seen.add(p)
            if (p in prog.funcs or p in prog.preds
                    or p in prog.props or p in prog.defs):
                raise FmlError(
                    "定义 %s 的参数 %s 和已声明的名字重名" % (d.name, p),
                    line, col)
            if scope is not None and p in scope.local_names():
                raise FmlError(
                    "定义 %s 的参数 %s 和外层已有的名字重名" % (d.name, p),
                    line, col)
        if d.kind == "func":
            body = self.expand_term(d.body, scope, line, col)
            check_term(body, set(d.params), prog, line, col)
        else:
            body = self.expand_formula(d.body, scope, line, col)
            check_formula(body, set(d.params), prog, line, col)
        return DDef(d.name, d.params, d.kind, body, line, col)

    # ---------- 声明 ----------

    def do_decl(self, d):
        prog = self.prog
        if isinstance(d, DFunc):
            self._declare(d.name, "函数", d.line, d.col)
            prog.funcs[d.name] = d.arity
        elif isinstance(d, DPred):
            self._declare(d.name, "谓词", d.line, d.col)
            prog.preds[d.name] = d.arity
        elif isinstance(d, DDef):
            checked = self._check_def(d, None)
            if checked.kind == "func":
                prog.funcs[checked.name] = len(checked.params)
            else:
                prog.preds[checked.name] = len(checked.params)
            prog.defs[checked.name] = checked
        elif isinstance(d, DProp):
            self._declare(d.name, "命题", d.line, d.col)
            f = self.expand_formula(d.formula, None, d.line, d.col)
            check_formula(f, set(), prog, d.line, d.col)
            prog.props[d.name] = f
        elif isinstance(d, DAxiom):
            for n in d.names:
                if n not in prog.props:
                    raise FmlError("axiom 里的 %s 还没有声明成 prop" % n,
                                   d.line, d.col)
                prog.axioms.add(n)
        elif isinstance(d, DProof):
            self.check_proof(d)
        else:
            raise FmlError("内部错误：未知声明 %r" % (d,))

    def _declare(self, name, what, line, col):
        prog = self.prog
        if name == "false":
            raise FmlError("false 是内置的恒假命题，不能当声明的名字", line, col)
        if (name in prog.funcs or name in prog.preds
                or name in prog.props or name in prog.defs):
            raise FmlError("名字 %s 已经声明过了" % name, line, col)

    def check_proof(self, d):
        prog = self.prog
        if d.name not in prog.props:
            raise FmlError("proof 的目标 %s 不是已声明的 prop" % d.name,
                           d.line, d.col)
        goal = prog.props[d.name]
        scope = Scope()
        inner = goal
        while isinstance(inner, FAny):
            v = inner.var
            if v in prog.funcs or v in prog.preds or v in prog.props:
                raise FmlError(
                    "目标里的量词变量 %s 和已声明的名字重名，请换一个" % v,
                    d.line, d.col)
            scope.add_var(v)
            inner = inner.body
        self.goal_inner = inner
        self.goal_vars = scope.var_names()
        self.qed_seen = False
        self.run_steps(d.steps, scope, allow_qed=True)
        if not self.qed_seen:
            raise FmlError("证明 %s 里没有 qed，没法收尾" % d.name, d.line, d.col)
        self.proven.add(d.name)

    # ---------- 步骤 ----------

    def run_steps(self, steps, scope, allow_qed=False, branch_goal=None):
        """逐条执行步骤。

        `branch_goal` 非空时表示正处在 cases 的某个分支里：这时 `qed 名字;`
        不是给整条 proof 收尾，而是**对着 cases 目标**交代「这一支证到了」。
        """
        for st in steps:
            if isinstance(st, DDef):
                checked = self._check_def(st, scope)
                scope.defs[checked.name] = checked
                continue
            act = st.action
            if act.kind == "assume":
                self.eval_assume(st, scope)
            elif act.kind == "ind":
                self._fresh_step_name(st, scope)
                scope.steps[st.name] = self.eval_ind(st, scope)
            elif act.kind == "cases":
                self._fresh_step_name(st, scope)
                scope.steps[st.name] = self.eval_cases(st, scope)
            elif act.kind == "ex_elim":
                self._fresh_step_name(st, scope)
                scope.steps[st.name] = self.eval_ex_elim(st, scope)
            elif act.kind == "qed":
                if branch_goal is not None:
                    self.do_branch_qed(st, scope, branch_goal)
                elif not allow_qed:
                    raise FmlError(
                        "qed 只能出现在 proof 的最外层或 cases 的分支里",
                        st.line, st.col)
                else:
                    self.do_qed(st, scope)
            elif act.kind == "or" and st.name is None:
                # `or[h1, h2];` 像 qed 一样不占步骤名：这行只确认「有一个为真」。
                # 想拿结果当公式用，得写成 `c: or[h1, h2];`。
                self.eval_action(act, scope, st.line, st.col)
            else:
                self._fresh_step_name(st, scope)
                f = self.eval_action(act, scope, st.line, st.col)
                scope.steps[st.name] = f

    def _fresh_step_name(self, st, scope):
        if st.name is None:
            raise FmlError("这一步没有名字", st.line, st.col)
        if st.name in KEYWORD_ACTIONS:
            raise FmlError(
                "步骤名 %s 和动作关键字重名，换一个（否则会分不清这是名字还是动作）"
                % st.name, st.line, st.col)
        if st.name == "false":
            raise FmlError("步骤名 false 是保留字，换一个", st.line, st.col)
        if st.name in self.prog.defs or scope.find_def(st.name) is not None:
            raise FmlError("步骤名 %s 和定义名重名，换一个" % st.name,
                           st.line, st.col)
        if st.name in scope.steps or st.name in scope.blocks:
            raise FmlError("名字 %s 在本作用域里已经用了" % st.name,
                           st.line, st.col)

    # ---------- 名字解析 ----------

    def resolve(self, dotted, scope, line, col):
        """返回 (类别, 公式)。类别：axiom / prop / step / assumption。"""
        parts = dotted.split(".")
        if len(parts) == 1:
            n = parts[0]
            f = scope.find_step(n)
            if f is not None:
                return ("step", f)
            b = scope.find_block(n)
            if b is not None:
                return ("assumption", b.hyp)
            if n in self.prog.props:
                if n in self.prog.axioms:
                    return ("axiom", self.prog.props[n])
                if n in self.proven:
                    return ("proven", self.prog.props[n])
                return ("prop", self.prog.props[n])
            raise FmlError("未声明的命题或步骤 %s" % n, line, col)

        blk = scope.find_block(parts[0])
        if blk is None:
            raise FmlError("找不到假设块 %s" % parts[0], line, col)
        path = [blk]
        cur = blk
        for mid in parts[1:-1]:
            if mid not in cur.blocks:
                raise FmlError(
                    "假设块 %s 里没有子假设块 %s" % (cur.name, mid), line, col)
            cur = cur.blocks[mid]
            path.append(cur)
        last = parts[-1]
        if last not in cur.steps:
            if last in cur.blocks:
                raise FmlError("%s 是假设块，不是步骤，不能直接引用" % last,
                               line, col)
            raise FmlError(
                "假设块 %s 里没有步骤 %s（或者还没证到它，不支持前向引用）"
                % (cur.name, last), line, col)
        f = cur.steps[last]
        for b in reversed(path):
            f = FImp(b.hyp, f)
        return ("step", f)

    def resolve_formula(self, dotted, scope, line, col):
        """取一条「手里确实有」的公式：未证的 prop 声明不算。"""
        kind, f = self.resolve(dotted, scope, line, col)
        if kind == "prop":
            raise FmlError(
                "%s 只是 prop 声明，还没证过，不能当已证命题用" % dotted,
                line, col)
        return f

    # ---------- 参数求值 ----------

    def eval_arg(self, arg, scope, line, col):
        if isinstance(arg, Action):
            return self.eval_action(arg, scope, line, col)
        if isinstance(arg, ArgFormula):
            # 内联公式没有经过任何证明，不能当已证前提用。
            # 只有 efq / lem 的参数是公式，走 eval_formula_arg。
            raise FmlError(
                "这里要的是一个已证的步骤名（或嵌套动作），不能直接写公式 %s；"
                "只有 efq / lem 的参数才直接写公式" % render(arg.formula),
                line, col)
        if isinstance(arg, ArgTerm):
            raise FmlError("这里要的是名字，不是项 %s" % render_term(arg.term),
                           line, col)
        f = self.resolve_formula(arg.name, scope, line, col)
        for v, t in arg.insts:
            f = self.do_inst(f, v, t, scope, line, col)
        return f

    def apply_premise(self, arg, scope, line, col):
        """apply 的第二个参数：名字、带实例化的名字，或嵌套动作都行。

        名字要能查到「一条证过的公式」（公理/步骤/假设）；
        纯 prop 声明不给当前提。
        """
        if isinstance(arg, ArgTerm):
            raise FmlError("apply 的前提不能是项 %s" % render_term(arg.term),
                           line, col)
        return self.eval_arg(arg, scope, line, col)

    def arg_term(self, arg, scope, line, col):
        if isinstance(arg, ArgTerm):
            t = arg.term
        elif isinstance(arg, ArgName) and not arg.insts:
            t = Term(arg.name)
        elif isinstance(arg, ArgName):
            raise FmlError("这里要的是一个项", line, col)
        else:
            raise FmlError("这里要的是一个项（不能是动作）", line, col)
        t = self.expand_term(t, scope, line, col)
        check_term(t, scope.var_names(), self.prog, line, col)
        return t

    def arg_name(self, arg, line, col, what="名字"):
        if isinstance(arg, ArgName) and not arg.insts:
            return arg.name
        if isinstance(arg, Action):
            raise FmlError("%s 必须是名字，不能再叠动作" % what, line, col)
        raise FmlError("%s 必须是名字" % what, line, col)

    def eval_formula_arg(self, arg, scope, line, col):
        """efq / lem 的公式参数：直接写公式，如 P、P & Q、~P、any x { ... }。

        0 元谓词（`lem[P]`）或带参数的谓词（`lem[belong(x, Nat)]`）在参数位置
        会被先读成名字 / 项，这里统一转回公式再检查。
        """
        if isinstance(arg, Action):
            raise FmlError("这里要的是公式，不能是动作", line, col)
        if isinstance(arg, ArgFormula):
            f = arg.formula
        elif isinstance(arg, ArgName) and not arg.insts:
            if arg.name in self.prog.props:
                raise FmlError(
                    "%s 是命题名，这里要写公式本身（如 P、P & Q），不能写名字"
                    % arg.name, line, col)
            f = FAtom(arg.name, ())
        elif isinstance(arg, ArgTerm):
            f = FAtom(arg.term.name, arg.term.args)
        else:
            raise FmlError("这里要的是一个公式", line, col)
        f = self.expand_formula(f, scope, line, col)
        check_formula(f, scope.var_names(), self.prog, line, col)
        return f

    # ---------- 动作求值 ----------

    def eval_action(self, act, scope, line, col):
        k = act.kind

        if k == "ref":
            f = self.resolve_formula(act.ref, scope, line, col)
            if act.indices is not None:
                raise FmlError("下标只能跟在 rw 后面", line, col)
            for v, t in act.insts:
                f = self.do_inst(f, v, t, scope, line, col)
            return f

        if k == "apply":
            if len(act.args) != 2:
                raise FmlError("apply 需要两个参数：apply[步骤, 前提]", line, col)
            src = self.eval_arg(act.args[0], scope, line, col)
            prem = self.apply_premise(act.args[1], scope, line, col)
            if not isinstance(src, FImp):
                raise FmlError(
                    "apply 的第一个参数最外层必须是蕴含，实际是 %s" % render(src),
                    line, col)
            if src.a != prem:
                raise FmlError(
                    "前提对不上：需要 %s，给的是 %s"
                    % (render(src.a), render(prem)), line, col)
            return src.b

        if k == "rw":
            if len(act.args) != 2:
                raise FmlError("rw 需要两个参数：rw[等式, 步骤]", line, col)
            eq = self.eval_arg(act.args[0], scope, line, col)
            target = self.eval_arg(act.args[1], scope, line, col)
            if not isinstance(eq, FEq):
                raise FmlError(
                    "rw 的第一个参数最外层必须是等式，实际是 %s" % render(eq),
                    line, col)
            return rewrite(target, eq.lhs, eq.rhs, act.indices, line, col)

        if k == "sym":
            if len(act.args) != 1:
                raise FmlError("sym 需要一个参数：sym[等式]", line, col)
            eq = self.eval_arg(act.args[0], scope, line, col)
            if not isinstance(eq, FEq):
                raise FmlError(
                    "sym 的参数最外层必须是等式，实际是 %s" % render(eq), line, col)
            return FEq(eq.rhs, eq.lhs)

        if k == "refl":
            if len(act.args) != 1:
                raise FmlError("refl 需要一个参数：refl[项]", line, col)
            t = self.arg_term(act.args[0], scope, line, col)
            return FEq(t, t)

        if k in ("left", "right"):
            if len(act.args) != 1:
                raise FmlError("%s 需要一个参数：%s[步骤]" % (k, k), line, col)
            f = self.eval_arg(act.args[0], scope, line, col)
            if not isinstance(f, FAnd):
                raise FmlError(
                    "%s 的参数最外层必须是合取，实际是 %s" % (k, render(f)),
                    line, col)
            return f.a if k == "left" else f.b

        if k == "and":
            if len(act.args) != 2:
                raise FmlError("and 需要两个参数：and[左, 右]", line, col)
            a = self.eval_arg(act.args[0], scope, line, col)
            b = self.eval_arg(act.args[1], scope, line, col)
            return FAnd(a, b)

        if k == "or":
            # or[h1, h2]：两个参数都是名字；只要有一个是真命题，就得 h1 | h2。
            # 返回的公式左右顺序与参数一致，不因「哪个为真」而交换。
            if len(act.args) != 2:
                raise FmlError(
                    "or 需要两个参数：or[h1, h2]，例如 or[h1, h2]", line, col)
            # 判断「真」只认名字：公理、已证 prop、或本证明里带名字的步骤。
            # 公式本身相等不够——`prop h2 Q;` 没进 axiom 就不是前提。
            named = [self.arg_name(a, line, col, "or 的参数") for a in act.args]
            established = []
            for name in named:
                # 先确认名字确实可解析（未声明 / 前向引用照样报错）；
                # 这里允许指向未证的 prop 声明——它只是用来凑「或」的另一边。
                self.resolve(name, scope, line, col)
                established.append(self.is_established(name, scope))
            if not any(established):
                raise FmlError(
                    "or 的两个参数都还没有被证成真，不能用：\n"
                    "  左边   %s\n  右边   %s\n"
                    "需要至少一个公理、已证的 prop，或本证明里已证出的步骤"
                    % (named[0], named[1]), line, col)
            return FOr(self.resolve(named[0], scope, line, col)[1],
                       self.resolve(named[1], scope, line, col)[1])

        if k == "not_intro":
            # 否定引入：A -> false  ⇒  ~A
            if len(act.args) != 1:
                raise FmlError("not_intro 需要一个参数：not_intro[A -> false]", line, col)
            f = self.eval_arg(act.args[0], scope, line, col)
            if not (isinstance(f, FImp) and isinstance(f.b, FFalse)):
                raise FmlError(
                    "not_intro 的参数最外层必须是 A -> false，实际是 %s" % render(f),
                    line, col)
            return FNot(f.a)

        if k == "absurd":
            # 否定消去：A 与 ~A  ⇒  false
            if len(act.args) != 2:
                raise FmlError("absurd 需要两个参数：absurd[A, ~A]", line, col)
            x = self.eval_arg(act.args[0], scope, line, col)
            y = self.eval_arg(act.args[1], scope, line, col)
            if not ((isinstance(y, FNot) and y.sub == x) or
                    (isinstance(x, FNot) and x.sub == y)):
                raise FmlError(
                    "absurd 的两个参数必须互为否定：A 和 ~A，实际是 %s 和 %s"
                    % (render(x), render(y)), line, col)
            return FFalse()

        if k == "efq":
            # 爆炸律：false -> A，A 任意公式
            if len(act.args) != 1:
                raise FmlError("efq 需要一个参数：efq[公式]", line, col)
            a = self.eval_formula_arg(act.args[0], scope, line, col)
            return FImp(FFalse(), a)

        if k == "lem":
            # 排中律：A | ~A
            if len(act.args) != 1:
                raise FmlError("lem 需要一个参数：lem[公式]", line, col)
            a = self.eval_formula_arg(act.args[0], scope, line, col)
            return FOr(a, FNot(a))

        if k == "dni":
            # 双重否定引入：A  ⇒  ~~A
            if len(act.args) != 1:
                raise FmlError("dni 需要一个参数：dni[步骤]", line, col)
            f = self.eval_arg(act.args[0], scope, line, col)
            return FNot(FNot(f))

        if k == "dne":
            # 双重否定消去：~~A  ⇒  A
            if len(act.args) != 1:
                raise FmlError("dne 需要一个参数：dne[步骤]", line, col)
            f = self.eval_arg(act.args[0], scope, line, col)
            if not (isinstance(f, FNot) and isinstance(f.sub, FNot)):
                raise FmlError(
                    "dne 的参数最外层必须是 ~~A，实际是 %s" % render(f), line, col)
            return f.sub.sub

        if k == "rename":
            if len(act.args) != 3:
                raise FmlError("rename 需要三个参数：rename[命题, x, y]", line, col)
            f = self.eval_arg(act.args[0], scope, line, col)
            x = self.arg_name(act.args[1], line, col, "rename 的旧变量名")
            y = self.arg_name(act.args[2], line, col, "rename 的新变量名")
            if x == y:
                raise FmlError("rename 的新旧名字相同，等于没改", line, col)
            if y == "false":
                raise FmlError("rename 的新名字 false 是保留字，换一个", line, col)
            prog = self.prog
            if (y in prog.funcs or y in prog.preds or y in prog.props
                    or scope.find_def(y) is not None):
                raise FmlError(
                    "rename 的新名字 %s 和已声明的名字重了" % y, line, col)
            renamed, found = rename_bound_variable(f, x, y, line, col)
            if not found:
                raise FmlError(
                    "rename 找不到绑定变量 %s：%s 里没有用 any / exists 绑住它的量词"
                    % (x, render(f)), line, col)
            return renamed

        if k == "ex_intro":
            if act.var is None or act.witness is None or len(act.args) != 1:
                raise FmlError("内部错误：ex_intro 参数不完整", line, col)
            var = act.var
            if var == "false":
                raise FmlError(
                    "存在引入的变量 false 是保留字，请换一个", line, col)
            if (var in scope.var_names() or var in self.prog.funcs
                    or var in self.prog.preds or var in self.prog.props
                    or var in scope.local_names()):
                raise FmlError(
                    "存在引入的变量 %s 必须是新名字：不能和外层变量、局部名或已声明名字重名"
                    % var, line, col)
            term = self.expand_term(act.witness, scope, line, col)
            check_term(term, scope.var_names(), self.prog, line, col)
            f = self.eval_arg(act.args[0], scope, line, col)
            if var in names_in_formula(f):
                raise FmlError(
                    "存在引入的变量 %s 已经出现在 %s 里，请换一个名字"
                    % (var, render(f)), line, col)
            body, cnt = replace_term_occurrences(f, term, Term(var))
            if cnt == 0:
                raise FmlError(
                    "见证项 %s 在 %s 里一次都没出现，ex_intro 用不上"
                    % (render_term(term), render(f)), line, col)
            return FSome(var, body)

        raise FmlError("动作 %s 不能出现在这里" % k, line, col)

    def do_inst(self, f, var, term, scope, line, col):
        term = self.expand_term(term, scope, line, col)
        check_term(term, scope.var_names(), self.prog, line, col)
        if not isinstance(f, FAny):
            raise FmlError(
                "无法实例化：当前公式最外层不是 any，实际是 %s" % render(f),
                line, col)
        # 剥到绑定 var 的那层为止；中间还有别的量词就先留着
        return self._inst_walk(f, var, term, line, col)

    def _inst_walk(self, f, var, term, line, col):
        if isinstance(f, FAny) and f.var == var:
            return subst(f.body, var, term, line, col)
        if isinstance(f, FAny):
            if var not in quantifier_vars(f):
                raise FmlError(
                    "无法实例化：公式里没有量词变量 %s（最外层是 any %s）"
                    % (var, f.var), line, col)
            if f.var in free_vars_term(term):
                raise FmlError(
                    "变量捕获：代入项里的 %s 会被 any %s 捕获；"
                    "请先用 rename 把名字错开" % (f.var, f.var), line, col)
            return FAny(f.var, self._inst_walk(f.body, var, term, line, col))
        raise FmlError("无法实例化：找不到量词变量 %s" % var, line, col)

    # ---------- assume / ind / qed ----------

    def eval_assume(self, st, scope):
        if st.name is None:
            raise FmlError("assume 必须有名字", st.line, st.col)
        self._fresh_step_name(st, scope)
        hyp = self.expand_formula(st.action.hyp, scope, st.line, st.col)
        check_formula(hyp, scope.var_names(), self.prog, st.line, st.col)
        blk = AssumeBlock(st.name, hyp, st.line, st.col)
        body = Scope(parent=scope)
        body.blocks[st.name] = blk
        self.run_steps(st.action.body, body, allow_qed=False)
        blk.steps = body.steps
        blk.blocks = body.blocks
        scope.blocks[st.name] = blk

    def eval_cases(self, st, scope):
        """`c: C cases[h] { left: l { …; qed 名字; }; right: r { …; qed 名字; }; };`

        「或」的消去（分情况讨论）。h 的最外层必须是 `A | B`：
        左支假设 A（名字 l）、右支假设 B（名字 r），**每一支各自用 qed 交代证到了 C**，
        两支都对上，整块就得到 C。

        分支各用独立作用域：看得见外层名字，但互相看不见，分支里证出的东西也不外传
        ——这正是它和 assume（结果是 `A -> a`）的区别。
        """
        line, col = st.line, st.col
        act = st.action
        goal = act.goal
        if goal is None:
            raise FmlError(
                "cases 前面要写清要证明什么，例如 `c: R cases[h] { … };`", line, col)
        goal = self.expand_formula(goal, scope, line, col)
        check_formula(goal, scope.var_names(), self.prog, line, col)

        disjunction = self.resolve_formula(act.ref, scope, line, col)
        if not isinstance(disjunction, FOr):
            raise FmlError(
                "cases 的参数最外层必须是「或」，实际是 %s" % render(disjunction),
                line, col)

        self.branch_stack.append({"left": False, "right": False})
        outer_branch = self.current_branch    # 嵌套时退出后要还原，别把外层弄丢
        try:
            for (label, name, steps), assumption in zip(
                    act.branches, (disjunction.a, disjunction.b)):
                if name in ALL_ACTIONS:
                    raise FmlError(
                        "cases 分支的假设名 %s 和动作关键字重名，换一个" % name,
                        line, col)
                if name == "false":
                    raise FmlError(
                        "cases 分支的假设名 false 是保留字，换一个", line, col)
                if name in self.prog.defs:
                    raise FmlError(
                        "cases 分支的假设名 %s 和定义名重名，换一个" % name,
                        line, col)
                if name in scope.local_names():
                    raise FmlError(
                        "cases 分支的假设名 %s 和外层已有的名字重了，换一个" % name,
                        line, col)
                self.current_branch = label
                branch_scope = Scope(parent=scope)
                branch_scope.steps[name] = assumption    # 分支里 l : A
                self.run_steps(steps, branch_scope,
                               allow_qed=False, branch_goal=goal)
                if not self.branch_stack[-1][label]:
                    raise FmlError(
                        "cases 的 %s 分支没有 qed 收尾，没法说明这一支证到了 %s"
                        % (label, render(goal)), line, col)
        finally:
            self.branch_stack.pop()
            self.current_branch = outer_branch

        return goal

    def eval_ex_elim(self, st, scope):
        """`c: C ex_elim[e, y, hy] { …; qed z; };`

        「存在」的消去：e 最外层必须是 `exists x { P(x) }`；
        y 是全新变量，块内 hy 是假设 P(y)，块内必须用 qed 证到 C；
        整块结果就是 C，y / hy / 块内步骤都不外传。
        """
        line, col = st.line, st.col
        act = st.action
        goal = act.goal
        if goal is None:
            raise FmlError(
                "ex_elim 前面要写清要证明什么，"
                "例如 `c: R ex_elim[e, y, hy] { … };`", line, col)
        goal = self.expand_formula(goal, scope, line, col)
        check_formula(goal, scope.var_names(), self.prog, line, col)

        exists = self.resolve_formula(act.ref, scope, line, col)
        if not isinstance(exists, FSome):
            raise FmlError(
                "ex_elim 的参数最外层必须是存在量词，实际是 %s"
                % render(exists), line, col)

        y = act.var
        hy = act.assume_name
        if y == "false":
            raise FmlError(
                "存在消去引入的变量 false 是保留字，请换一个", line, col)
        if (y in scope.var_names() or y in self.prog.funcs
                or y in self.prog.preds or y in self.prog.props
                or y in scope.local_names()):
            raise FmlError(
                "存在消去引入的变量 %s 必须是新名字：不能和外层变量、局部名或已声明名字重名"
                % y, line, col)
        if y in free_vars_formula(goal):
            raise FmlError(
                "存在消去引入的变量 %s 在结论里自由出现，请换一个名字" % y,
                line, col)
        if y != exists.var and y in names_in_formula(exists):
            raise FmlError(
                "存在消去引入的变量 %s 已经出现在公式里，请换一个名字" % y,
                line, col)
        if hy in ALL_ACTIONS:
            raise FmlError(
                "ex_elim 的假设名 %s 和动作关键字重名，换一个" % hy,
                line, col)
        if hy == "false":
            raise FmlError(
                "ex_elim 的假设名 false 是保留字，换一个", line, col)
        if hy == y:
            raise FmlError(
                "ex_elim 的假设名不能和引入的变量同名，换一个", line, col)
        if hy in self.prog.defs or scope.find_def(hy) is not None:
            raise FmlError(
                "ex_elim 的假设名 %s 和定义名重名，换一个" % hy, line, col)
        if hy in scope.local_names():
            raise FmlError(
                "ex_elim 的假设名 %s 和外层已有的名字重了，换一个" % hy,
                line, col)

        witness_formula = subst(exists.body, exists.var, Term(y), line, col)

        self.branch_stack.append({"witness": False})
        outer_branch = self.current_branch
        self.current_branch = "witness"
        try:
            branch_scope = Scope(parent=scope)
            branch_scope.add_var(y)
            branch_scope.steps[hy] = witness_formula
            self.run_steps(act.body, branch_scope,
                           allow_qed=False, branch_goal=goal)
            if not self.branch_stack[-1]["witness"]:
                raise FmlError(
                    "ex_elim 块没有 qed 收尾，没法说明证到了 %s"
                    % render(goal), line, col)
        finally:
            self.branch_stack.pop()
            self.current_branch = outer_branch
        return goal

    def do_branch_qed(self, st, scope, goal):
        """分支里的 `qed 名字;`：和 cases / ex_elim 声明的目标逐字比对。"""
        line, col = st.line, st.col
        label = self.current_branch
        where = ("cases 的 %s 分支" % label
                 if label in ("left", "right") else "ex_elim 块")
        if self.branch_stack[-1][label]:
            raise FmlError(
                "%s里出现了两个 qed" % where, line, col)
        kind, f = self.resolve(st.action.ref, scope, line, col)
        if kind == "prop":
            raise FmlError(
                "%s 只是 prop 声明，还没证过，不能拿来 qed" % st.action.ref,
                line, col)
        if f != goal:
            raise FmlError(
                "%s和声明的目标对不上：\n  目标     %s\n  证到的   %s"
                % (where, render(goal), render(f)), line, col)
        self.branch_stack[-1][label] = True
    def eval_ind(self, st, scope):
        prog = self.prog
        var = st.action.var
        line, col = st.line, st.col

        for need, table, human in (
                ("belong", prog.preds, "谓词"),
                ("zero", prog.funcs, "函数"),
                ("succ", prog.funcs, "函数"),
                ("Nat", prog.funcs, "函数")):
            if need not in table:
                raise FmlError(
                    "ind 需要先声明%s %s（归纳固定用 belong/zero/succ/Nat）"
                    % (human, need), line, col)

        shadowing_goal = var in self.goal_vars
        if not shadowing_goal and (
                var == "false"
                or var in scope.var_names() or var in prog.funcs
                or var in prog.preds or var in prog.props
                or var in scope.local_names()):
            raise FmlError("归纳变量 %s 不是新名字" % var, line, col)

        body = Scope(parent=scope)
        body.add_var(var)
        self.run_steps(st.action.body, body, allow_qed=False)

        for need in ("base", "step"):
            if need not in body.steps:
                raise FmlError("ind 里缺少名为 %s 的步骤" % need, line, col)
        base_f = body.steps["base"]
        step_f = body.steps["step"]

        nat = Term("Nat")
        belong_x = FAtom("belong", (Term(var), nat))

        if not isinstance(step_f, FImp):
            raise FmlError(
                "归纳的 step 最外层必须是蕴含（belong(x,Nat) & P(x) -> P(succ(x))），"
                "实际是 %s" % render(step_f), line, col)
        lhs, rhs = step_f.a, step_f.b
        if not isinstance(lhs, FAnd) or lhs.a != belong_x:
            raise FmlError(
                "归纳的 step 左边必须是 belong(%s, Nat) & P(%s)，实际是 %s"
                % (var, var, render(lhs)), line, col)
        px = lhs.b
        succ_x = Term("succ", (Term(var),))
        expected_rhs = subst(px, var, succ_x, line, col)
        if rhs != expected_rhs:
            raise FmlError(
                "归纳的 step 右边应该是 %s，实际是 %s"
                % (render(expected_rhs), render(rhs)), line, col)

        p_zero = subst(px, var, Term("zero"), line, col)
        expected_base = FImp(FAtom("belong", (Term("zero"), nat)), p_zero)
        if base_f != expected_base:
            raise FmlError(
                "归纳的 base 应该是 %s，实际是 %s"
                % (render(expected_base), render(base_f)), line, col)

        return FAny(var, FImp(belong_x, px))

    def do_qed(self, st, scope):
        line, col = st.line, st.col
        kind, f = self.resolve(st.action.ref, scope, line, col)
        if kind == "assumption":
            raise FmlError(
                "qed 不能指向单个假设 %s，要指向整条蕴含（如 h.a）"
                % st.action.ref, line, col)
        if kind == "prop":
            raise FmlError(
                "%s 只是 prop 声明，还没证过，不能拿来 qed" % st.action.ref,
                line, col)
        if self.qed_seen:
            raise FmlError("同一个证明里出现了两个 qed", line, col)
        if not self.matches_goal(f):
            raise FmlError(
                "qed 对不上目标：\n  目标   %s\n  实际   %s"
                % (render(self.goal_inner), render(f)), line, col)
        self.qed_seen = True

    def matches_goal(self, f):
        target = self.goal_inner
        if f == target:
            return True
        # 目标本来就是 any x { ... }：引用的命题也带同一层 any x 时，
        # 把这一层剥掉再比（§6 里 `qed i` 的写法）。
        while isinstance(f, FAny) and f.var in self.goal_vars:
            f = f.body
        return f == target


# ============================================================
# 入口
# ============================================================

def check_source(src, filename="<字符串>"):
    try:
        # 先由 preprocess.py 展开 #include（相对路径按当前文件所在目录解析），
        # 再把展开后的源码交给原来的词法/语法/检查流程。
        base_dir = (None if filename == "<字符串>"
                    else os.path.dirname(os.path.abspath(filename)))
        src = expand_includes(src, base_dir=base_dir, filename=filename)
        decls = Parser(lex(src)).parse_file()
        ck = Checker()
        for d in decls:
            ck.do_decl(d)
        return ck
    except FmlError as e:
        raise FmlError("[%s] %s" % (filename, e.msg), e.line, e.col)


def use_utf8_console_streams(streams=(sys.stdout, sys.stderr)):
    """把控制台输出改成 UTF-8，避免 GBK 终端编不出「✓」这类字符而崩溃。

    Windows 默认控制台编码是 GBK（cp936），打印中文提示里的 ✓ 会抛
    UnicodeEncodeError——偏偏这行只在「全部通过」时才执行。这里只动编码，
    不换流对象；不支持 reconfigure 的老解释器/被重定向的流就原样跳过。
    """
    for stream in streams:
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is None:
            continue
        try:
            reconfigure(encoding="utf-8", errors="backslashreplace")
        except (ValueError, OSError):
            pass


def main(argv):
    use_utf8_console_streams()
    if len(argv) == 2 and argv[1] in ("--version", "-V"):
        print("fml-checker %s（FML 语言规范 v%s）"
              % (__version__, __language_version__))
        return 0
    if len(argv) != 2:
        print("用法: python checker.py <文件.fml>")
        print("      python checker.py --version")
        return 2
    path = argv[1]
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    try:
        check_source(src, path)
    except FmlError as e:
        print(str(e), file=sys.stderr)
        return 1
    print("✓ 全部通过：%s" % path)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
