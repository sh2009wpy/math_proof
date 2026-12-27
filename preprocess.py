#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""FML 预处理器：展开 #include 指令。

用法:
    python preprocess.py <文件.fml>     # 打印展开 #include 之后的源码

语法:
    #include "文件.fml"

- 被引用文件的文本放到指令所在位置（相当于复制粘贴到这里）；
- 被 include 的文件里的 `proof` 声明会被删掉，对应命题自动变成 `axiom`；
  这一步不校验被删掉的 proof（按用户要求直接转换），顶层主文件自己的 proof 仍照常检查；
- 相对路径按「当前文件所在目录」解析，也支持绝对路径；
- 支持嵌套 include，禁止循环 include（自引用也算循环）；
- 展开后的源码再交给 checker.py 的词法/语法/检查器验证，检查器本身不做任何 include 处理。
"""

from __future__ import annotations

import os
import re
import sys

from parser import FmlError, lex

#: 指令行（已去掉首尾空白）：#include "路径" 后面只允许跟 // 注释
_INCLUDE_RE = re.compile(r'^#include\s+"([^"]+)"\s*(?://.*)?$')


def _is_include_directive(stripped):
    """这一行是不是 #include 指令（避免把 #included 之类误认成指令）。"""
    if not stripped.startswith("#include"):
        return False
    rest = stripped[len("#include"):]
    return rest == "" or not (rest[0].isalnum() or rest[0] == "_")


def _line_offsets(text):
    """每一行行首在 text 里的字符偏移（下标 0 对应第 1 行）。"""
    starts = [0]
    for i, c in enumerate(text):
        if c == "\n":
            starts.append(i + 1)
    return starts


def _strip_proofs(text):
    """删掉 text 里所有顶层 proof 声明，并把它们的命题追加进 axiom。"""
    toks = lex(text)
    starts = _line_offsets(text)
    spans = []
    names = []
    depth = 0
    i = 0
    while i < len(toks):
        t = toks[i]
        if t.kind == "punc":
            if t.value == "{":
                depth += 1
            elif t.value == "}":
                depth -= 1
            i += 1
            continue
        # 只认顶层 `proof 名字 { ... };`：后面紧跟 id 和 `{` 才算，
        # 避免把名为 proof 的普通标识符误认成 proof 声明。
        is_proof = (
            t.kind == "id" and t.value == "proof" and depth == 0
            and i + 2 < len(toks)
            and toks[i + 1].kind == "id"
            and toks[i + 2].kind == "punc" and toks[i + 2].value == "{")
        if not is_proof:
            i += 1
            continue
        name_tok = toks[i + 1]
        j = i + 3
        d = 1
        while j < len(toks) and d > 0:
            if toks[j].kind == "punc" and toks[j].value == "{":
                d += 1
            elif toks[j].kind == "punc" and toks[j].value == "}":
                d -= 1
            j += 1
        if d != 0:
            raise FmlError("proof 的括号没有闭合", t.line, t.col)
        if not (j < len(toks) and toks[j].kind == "punc"
                and toks[j].value == ";"):
            raise FmlError("proof 声明末尾缺少分号", t.line, t.col)
        semi = toks[j]
        start = starts[t.line - 1] + (t.col - 1)
        end = starts[semi.line - 1] + (semi.col - 1) + 1
        spans.append((start, end))
        names.append(name_tok.value)
        i = j + 1
    if not spans:
        return text
    for start, end in sorted(spans, reverse=True):
        text = text[:start] + text[end:]
    if not text.endswith("\n"):
        text += "\n"
    text += "axiom: %s;\n" % ", ".join(names)
    return text


def _expand(src, base_dir, stack, included=False):
    out = []
    for lineno, raw in enumerate(src.splitlines(keepends=True), 1):
        stripped = raw.strip()
        if not _is_include_directive(stripped):
            out.append(raw)
            continue
        m = _INCLUDE_RE.match(stripped)
        if not m:
            raise FmlError(
                'include 指令格式不对，应当写成 #include "文件.fml"', lineno, 1)
        rel = m.group(1)
        target = rel if os.path.isabs(rel) else os.path.join(base_dir, rel)
        target = os.path.abspath(target)
        if target in stack:
            chain = " -> ".join(stack + [target])
            raise FmlError("循环 include：%s" % chain, lineno, 1)
        try:
            with open(target, "r", encoding="utf-8") as fh:
                child = fh.read()
        except FileNotFoundError:
            raise FmlError("找不到被 include 的文件 %s" % rel, lineno, 1)
        except UnicodeDecodeError:
            raise FmlError(
                "被 include 的文件 %s 不是合法的 UTF-8 编码" % rel, lineno, 1)
        except OSError as e:
            raise FmlError(
                "读取被 include 的文件 %s 失败：%s" % (rel, e), lineno, 1)
        try:
            expanded = _expand(child, os.path.dirname(target),
                               stack + [target], included=True)
        except FmlError as e:
            raise FmlError(
                "被 include 的文件 %s 里出错（第 %s 行第 %s 列）：%s"
                % (rel, e.line, e.col, e.msg), lineno, 1)
        out.append(expanded)
        if expanded and not expanded.endswith("\n"):
            out.append("\n")
    text = "".join(out)
    if included:
        text = _strip_proofs(text)
    return text


def expand_includes(src, base_dir=None, filename="<字符串>"):
    """把 src 里的 #include 指令就地展开，返回展开后的源码。

    base_dir 为相对路径的基准目录（默认当前工作目录）；
    filename 非占位名时也放入 include 栈，用于检测文件 include 自己。
    """
    if base_dir is None:
        base_dir = os.getcwd()
    else:
        base_dir = os.path.abspath(base_dir)
    stack = []
    if filename and filename != "<字符串>":
        stack.append(os.path.abspath(filename))
    return _expand(src, base_dir, stack)


def expand_file(path):
    """读取并展开一个 .fml 文件。"""
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    return expand_includes(src, os.path.dirname(os.path.abspath(path)), path)


def main(argv):
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            try:
                reconfigure(encoding="utf-8", errors="backslashreplace")
            except (ValueError, OSError):
                pass
    if len(argv) != 2:
        print("用法: python preprocess.py <文件.fml>")
        return 2
    path = argv[1]
    try:
        expanded = expand_file(path)
    except FileNotFoundError:
        print("找不到文件：%s" % path, file=sys.stderr)
        return 1
    except UnicodeDecodeError:
        print("文件不是合法的 UTF-8 编码：%s" % path, file=sys.stderr)
        return 1
    except OSError as e:
        print("读取文件 %s 失败：%s" % (path, e), file=sys.stderr)
        return 1
    except FmlError as e:
        print(str(e), file=sys.stderr)
        return 1
    sys.stdout.write(expanded)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
