# -*- coding: utf-8 -*-
"""checker.py 的自测用例。

用法：python tests.py
全部通过返回 0，否则返回 1 并列出失败项。
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from checker import check_source, FmlError  # noqa: E402


NAT = """
func Nat: 0;
func zero: 0;
func succ: 1;
pred belong: 2;
"""


def case(name, src, ok, fragment=""):
    return (name, src, ok, fragment)


CASES = [
    # ---------------- 文档里的两个完整例子 ----------------
    ("文档 §2 例子", None, True, ""),
    ("文档 §6 例子（归纳）", None, True, ""),
    ("加法交换律（三层归纳 + 两条引理）", None, True, ""),
    ("加法交换律（压缩版，全靠嵌套）", None, True, ""),
    ("加法消去律（∀ 前置 + succ 单射）", None, True, ""),
    ("或的引入与消去（or_demo）", None, True, ""),

    # ---------------- 正例 ----------------
    case("嵌套动作 apply[apply[...], ...]", NAT + """
prop h1 belong(zero, Nat);
prop h2 any x { belong(x, Nat) -> belong(succ(x), Nat) };
axiom: h1, h2;
prop p belong(succ(succ(zero)), Nat);
proof p {
    a: h2[x: zero];
    b: apply[a, h1];
    d: h2[x: succ(zero)];
    c: apply[d, apply[a, h1]];
    qed c;
};
""", True),

    case("apply 的前提带实例化 apply[a, h[x: zero]]", NAT + """
prop h1 belong(zero, Nat);
prop h2 any x { belong(x, Nat) -> belong(succ(x), Nat) };
axiom: h1, h2;
prop p belong(succ(zero), Nat);
proof p {
    c: apply[h2[x: zero], h1];
    qed c;
};
""", True),

    case("apply 的前提不能是纯 prop 声明", NAT + """
prop h1 belong(zero, Nat);
prop h2 any x { belong(x, Nat) -> belong(succ(x), Nat) };
axiom: h2;
prop p belong(succ(zero), Nat);
proof p {
    c: apply[h2[x: zero], h1];
    qed c;
};
""", False, "只是 prop 声明"),

    case("多层实例化 [y: zero][x: x]（外层是 any x）", """
func Nat: 0;
func zero: 0;
func succ: 1;
func add: 2;
pred belong: 2;
prop h4 any x { any y { add(succ(x), y) = succ(add(x, y)) } };
axiom: h4;
prop g add(succ(zero), zero) = succ(add(zero, zero));
proof g {
    e: h4[y: zero][x: zero];
    qed e;
};
""", True),

    case("rw 指定下标 [2]", """
func a: 0;
func b: 0;
func f: 1;
prop e a = b;
axiom: e;
prop g f(a) = f(b);
proof g {
    p: refl[f(a)];
    q: rw[e, p][2];
    qed q;
};
""", True),

    case("rw 默认全换", """
func a: 0;
func b: 0;
func f: 1;
prop e a = b;
axiom: e;
prop g f(b) = f(b);
proof g {
    p: refl[f(a)];
    q: rw[e, p];
    qed q;
};
""", True),

    case("sym 对调", """
func a: 0;
func b: 0;
prop e a = b;
axiom: e;
prop g b = a;
proof g {
    s: sym[e];
    qed s;
};
""", True),

    case("refl", """
func a: 0;
func f: 1;
prop g f(a) = f(a);
proof g {
    p: refl[f(a)];
    qed p;
};
""", True),

    case("assume + and + h.a", """
pred P: 0;
prop c P -> P & P;
proof c {
    h: assume P {
        a: and[h, h];
    };
    qed h.a;
};
""", True),

    case("嵌套 assume 的跨层点号 h.g.r", """
pred P: 0;
pred Q: 0;
prop c (P -> Q) -> (P -> Q);
proof c {
    h: assume P -> Q {
        g: assume P {
            r: apply[h, g];
        };
    };
    qed h.g.r;
};
""", True),

    case("h.a 按名字取（取的不是最后一步）", """
pred P: 0;
prop c P -> P;
proof c {
    h: assume P {
        a1: h;
        a2: h;
    };
    qed h.a1;
};
""", True),

    case("rename 改成新名字再实例化", """
pred P: 2;
func zero: 0;
prop h any x { any y { P(x, y) } };
axiom: h;
prop g any y { P(zero, y) };
proof g {
    a: rename[h, x, w];
    b: a[w: zero];
    qed b;
};
""", True),

    case("rename 改内层量词（不是最外层那个）", """
pred P: 2;
prop h any x { any y { P(x, y) } };
prop g any x { any w { P(x, w) } };
proof g {
    a: rename[h, y, w];
    qed a;
};
""", True),

    case("rename 改中间层的量词", """
pred P: 3;
prop h any x { any y { any z { P(x, y, z) } } };
prop g any x { any w { any z { P(x, w, z) } } };
proof g {
    a: rename[h, y, w];
    qed a;
};
""", True),

    case("rename 配合实例化避开变量捕获", """
pred P: 2;
prop h any x { any y { P(x, y) } };
prop g any y { any w { P(y, w) } };
proof g {
    r: rename[h, y, w];
    a: r[x: y];
    qed a;
};
""", True),

    case("rename 的新名字可以正是目标拆出来的变量名", """
pred P: 1;
prop h any x { P(x) };
prop g any y { P(y) };
proof g {
    a: rename[h, x, y];
    qed a;
};
""", True),

    case("rename 允许改 -> 右边的量词", """
func a: 0;
pred P: 1;
pred Q: 1;
prop h P(a) -> any x { Q(x) };
axiom: h;
prop g P(a) -> any w { Q(w) };
proof g {
    a1: rename[h, x, w];
    qed a1;
};
""", True),

    case("目标带 any 时直接证（§5.12）", NAT + """
prop h2 any x { belong(x, Nat) -> belong(succ(x), Nat) };
axiom: h2;
prop p2 any x { belong(x, Nat) -> belong(succ(x), Nat) };
proof p2 {
    h: assume belong(x, Nat) {
        a: h2[x: x];
        b: apply[a, h];
    };
    qed h.b;
};
""", True),

    case("left / right 不吃掉原件", """
pred P: 0;
pred Q: 0;
prop c P & Q -> Q;
proof c {
    h: assume P & Q {
        l: left[h];
        r: right[h];
        r2: right[h];
    };
    qed h.r;
};
""", True),

    # ---------------- 反例 ----------------
    case("报错：qed 对不上目标", NAT + """
prop h1 belong(zero, Nat);
prop h3 succ(zero) = zero;
axiom: h1, h3;
prop p belong(succ(zero), Nat);
proof p {
    a: h1;
    qed a;
};
""", False, "qed 对不上目标"),

    case("报错：证明里没有 qed", """
pred P: 0;
prop c P -> P;
proof c {
    h: assume P {
        a: h;
    };
};
""", False, "没有 qed"),

    case("报错：qed 指向单个假设", """
pred P: 0;
prop c P -> P;
proof c {
    h: assume P {
        a: h;
    };
    qed h;
};
""", False, "不能指向单个假设"),

    case("报错：前提不是公理", """
pred P: 0;
pred Q: 0;
prop p P;
prop pq P -> Q;
prop q Q;
proof q {
    a: apply[pq, p];
    qed a;
};
""", False, "只是 prop 声明"),

    case("报错：apply 的作用对象不是蕴含", """
pred P: 0;
prop p P;
axiom: p;
prop q P;
proof q {
    a: apply[p, p];
    qed a;
};
""", False, "最外层必须是蕴含"),

    case("报错：rw 第一个参数不是等式", NAT + """
prop h1 belong(zero, Nat);
axiom: h1;
prop g belong(succ(zero), Nat);
proof g {
    a: h1;
    b: rw[h1, a];
    qed b;
};
""", False, "最外层必须是等式"),

    case("报错：rw 的 t1 没出现", """
func a: 0;
func b: 0;
func f: 1;
prop e a = b;
axiom: e;
prop g f(b) = f(b);
proof g {
    p: refl[f(b)];
    q: rw[e, p];
    qed q;
};
""", False, "一次都没出现"),

    case("报错：rw 下标越界", """
func a: 0;
func b: 0;
func f: 1;
prop e a = b;
axiom: e;
prop g f(b) = f(b);
proof g {
    p: refl[f(a)];
    q: rw[e, p][3];
    qed q;
};
""", False, "超出范围"),

    case("报错：实例化一个没有 any 的公式", NAT + """
prop h1 belong(zero, Nat);
axiom: h1;
prop p belong(zero, Nat);
proof p {
    a: h1[x: zero];
    qed a;
};
""", False, "最外层不是 any"),

    case("报错：变量捕获", NAT + """
prop h any x { any y { belong(x, y) } };
axiom: h;
prop g any y { belong(y, y) };
proof g {
    a: h[x: y];
    qed a;
};
""", False, "变量捕获"),

    case("报错：rename 的新名字会撞车", """
pred P: 2;
prop h any x { any z { P(x, z) } };
prop g any q { any z { P(q, z) } };
proof g {
    a: rename[h, x, z];
    qed a;
};
""", False, "改名会撞车"),

    case("报错：rename 的新名字和声明重名", NAT + """
prop h any x { belong(x, Nat) };
prop g any z { belong(z, Nat) };
proof g {
    a: rename[h, x, succ];
    qed a;
};
""", False, "和已声明的名字重了"),

    case("报错：rename 找不到绑定变量", """
pred P: 1;
func a: 0;
prop h P(a);
prop g P(a);
proof g {
    b: rename[h, x, y];
    qed b;
};
""", False, "找不到绑定变量"),

    case("报错：rename 新旧名字相同", """
pred P: 1;
prop h any x { P(x) };
prop g any x { P(x) };
proof g {
    a: rename[h, x, x];
    qed a;
};
""", False, "新旧名字相同"),

    case("报错：rename 会造成和里层重名", """
pred P: 2;
prop h any x { any y { P(x, y) } };
prop g any y { any y { P(y, y) } };
proof g {
    a: rename[h, x, y];
    qed a;
};
""", False, "改名会撞车"),

    case("报错：谓词元数不对", NAT + """
prop p belong(zero);
""", False, "需要 2 个参数"),

    case("报错：归纳缺 base", NAT + """
prop g any x { belong(x, Nat) -> belong(x, Nat) };
proof g {
    i: ind[x] {
    };
    qed i;
};
""", False, "缺少名为 base"),

    case("报错：重名声明", NAT + """
func zero: 0;
""", False, "已经声明过了"),

    case("报错：未声明的名字", """
pred P: 0;
prop c Q;
""", False, "未声明的谓词"),

    # ---------------- 或的引入 `or` ----------------
    case("or：左边是公理，得 h1 | h2", """
pred P: 0;
pred Q: 0;
prop h1 P;
prop h2 Q;
axiom: h1;
prop g P | Q;
proof g {
    c: or[h1, h2];
    qed c;
};
""", True),

    case("or：右边是公理，同样能过", """
pred P: 0;
pred Q: 0;
prop h1 P;
prop h2 Q;
axiom: h2;
prop g P | Q;
proof g {
    c: or[h1, h2];
    qed c;
};
""", True),

    case("or：参数是证明里证出的步骤也算真", """
pred P: 0;
pred Q: 0;
prop h1 P;
prop h2 Q;
axiom: h1;
prop g P | Q;
proof g {
    a: h1;
    c: or[a, h2];
    qed c;
};
""", True),

    case("or 不带步骤名也能写（只做行尾检查）", """
pred P: 0;
pred Q: 0;
prop h1 P;
prop h2 Q;
axiom: h1;
prop g P | Q;
proof g {
    c: or[h1, h2];
    d: or[h2, h1];
    qed c;
};
""", True),

    case("or 结果的左右顺序按参数，不自动交换", """
pred P: 0;
pred Q: 0;
prop h1 P;
prop h2 Q;
axiom: h1;
prop g Q | P;
proof g {
    c: or[h1, h2];
    qed c;
};
""", False, "qed 对不上目标"),

    case("报错：or 两个参数都不是真命题", """
pred P: 0;
pred Q: 0;
prop h1 P;
prop h2 Q;
prop g P | Q;
proof g {
    c: or[h1, h2];
    qed c;
};
""", False, "都还没有被证成真"),

    case("报错：or 少写一个参数", """
pred P: 0;
pred Q: 0;
prop h1 P;
prop h2 Q;
axiom: h1;
prop g P | Q;
proof g {
    c: or[h1];
    qed c;
};
""", False, "or 需要两个参数"),

    case("报错：or 的参数要名字，不能直接写公式", """
pred P: 0;
pred Q: 0;
prop h1 P;
prop h2 Q;
axiom: h1;
prop g P | Q;
proof g {
    c: or[h1, P | Q];
    qed c;
};
""", False, "必须是名字"),

    case("报错：or 指向没声明的名字", """
pred P: 0;
pred Q: 0;
prop h1 P;
axiom: h1;
prop g P | Q;
proof g {
    c: or[h1, h9];
    qed c;
};
""", False, "未声明"),
    # ---------------- 或的消去 `cases` ----------------
    case("cases：目标写在前面，两支各自 qed", """
pred P: 0;
pred Q: 0;
pred R: 0;
prop hPQ P | Q;
prop hPR P -> R;
prop hQR Q -> R;
axiom: hPQ, hPR, hQR;
prop g R;
proof g {
    c: R cases[hPQ] {
        left: lp {
            a: apply[hPR, lp];
            qed a;
        };
        right: rq {
            b: apply[hQR, rq];
            qed b;
        };
    };
    qed c;
};
""", True),

    case("cases：嵌套 cases（内层各支也各自 qed）", """
pred P: 0; pred Q: 0; pred R: 0; pred S: 0; pred T: 0;
prop h1 P | Q;
prop h2 R | S;
prop hT T;
axiom: h1, h2, hT;
prop g T;
proof g {
    c: T cases[h1] {
        left: lp {
            m: T cases[h2] {
                left: lr { x: hT; qed x; };
                right: rs { y: hT; qed y; };
            };
            qed m;
        };
        right: rq {
            z: hT;
            qed z;
        };
    };
    qed c;
};
""", True),

    case("cases：放进 assume 里、用点号取出", """
pred P: 0; pred Q: 0; pred R: 0;
prop hPQ P | Q;
prop hPR P -> R;
prop hQR Q -> R;
axiom: hPQ, hPR, hQR;
prop g R -> R;
proof g {
    z: assume R {
        c: R cases[hPQ] {
            left: lp { a: apply[hPR, lp]; qed a; };
            right: rq { b: apply[hQR, rq]; qed b; };
        };
    };
    qed z.c;
};
""", True),

    case("报错：cases 前面没写目标", """
pred P: 0; pred Q: 0; pred R: 0;
prop hPQ P | Q;
prop hR R;
axiom: hPQ, hR;
prop g R;
proof g {
    c: cases[hPQ] {
        left: lp { a: hR; qed a; };
        right: rq { b: hR; qed b; };
    };
    qed c;
};
""", False, "要写清要证明什么"),

    case("报错：分支和声明的目标对不上", """
pred P: 0; pred Q: 0; pred R: 0;
prop hPQ P | Q;
prop hR R;
axiom: hPQ, hR;
prop g R;
proof g {
    c: R cases[hPQ] {
        left: lp { a: hPQ; qed a; };
        right: rq { b: hPQ; qed b; };
    };
    qed c;
};
""", False, "left 分支和声明的目标对不上"),

    case("报错：分支没有 qed 收尾", """
pred P: 0; pred Q: 0; pred R: 0;
prop hPQ P | Q;
prop hR R;
axiom: hPQ, hR;
prop g R;
proof g {
    c: R cases[hPQ] {
        left: lp { a: hR; };
        right: rq { b: hR; qed b; };
    };
    qed c;
};
""", False, "没有 qed 收尾"),

    case("报错：同一分支里两个 qed", """
pred P: 0; pred Q: 0; pred R: 0;
prop hPQ P | Q;
prop hR R;
axiom: hPQ, hR;
prop g R;
proof g {
    c: R cases[hPQ] {
        left: lp { a: hR; qed a; qed a; };
        right: rq { b: hR; qed b; };
    };
    qed c;
};
""", False, "出现了两个 qed"),

    case("报错：cases 的参数不是「或」", """
pred P: 0; pred R: 0;
prop h P;
prop hR R;
axiom: h, hR;
prop g R;
proof g {
    c: R cases[h] {
        left: lp { a: hR; qed a; };
        right: rq { b: hR; qed b; };
    };
    qed c;
};
""", False, "最外层必须是「或」"),

    case("报错：分支之间的名字互相看不见", """
pred P: 0; pred Q: 0; pred R: 0;
prop hPQ P | Q;
prop hR R;
axiom: hPQ, hR;
prop g R;
proof g {
    c: R cases[hPQ] {
        left: lp { a: hR; qed a; };
        right: rq { b: apply[a, hR]; qed b; };
    };
    qed c;
};
""", False, "未声明的命题或步骤 a"),

    case("报错：cases 分支顺序必须是 left 再 right", """
pred P: 0; pred Q: 0; pred R: 0;
prop hPQ P | Q;
prop hR R;
axiom: hPQ, hR;
prop g R;
proof g {
    c: R cases[hPQ] {
        right: lp { a: hR; qed a; };
        left: rq { b: hR; qed b; };
    };
    qed c;
};
""", False, "必须按顺序写 left"),

    case("报错：分支的 qed 指向不存在的名字", """
pred P: 0; pred Q: 0; pred R: 0;
prop hPQ P | Q;
prop hR R;
axiom: hPQ, hR;
prop g R;
proof g {
    c: R cases[hPQ] {
        left: lp { a: hR; qed zz; };
        right: rq { b: hR; qed b; };
    };
    qed c;
};
""", False, "未声明"),
]


def run(src):
    try:
        check_source(src)
        return True, ""
    except FmlError as e:
        return False, str(e)


def mark(symbol, fallback):
    """控制台编码装不下这个符号时（比如 Windows 的 GBK）退回纯 ASCII。"""
    enc = getattr(sys.stdout, "encoding", None) or "utf-8"
    try:
        symbol.encode(enc)
    except (UnicodeEncodeError, LookupError):
        return fallback
    return symbol


def main():
    passed = 0
    failed = []

    for name, src, ok, fragment in CASES:
        if src is None:
            # 文档例子：直接读 examples/ 下的文件
            for tag, fname in (("§2", "doc_section2.fml"),
                               ("§6", "doc_section6.fml"),
                               ("压缩", "comm_add_compact.fml"),
                               ("消去律", "add_cancel.fml"),
                               ("交换律", "comm_add.fml"),
                               ("or_demo", "or_demo.fml")):
                if tag in name:
                    break
            path = os.path.join(HERE, "examples", fname)
            with open(path, "r", encoding="utf-8") as fh:
                src = fh.read()

        got_ok, msg = run(src)
        if got_ok == ok and (ok or fragment in msg):
            passed += 1
        else:
            failed.append((name, ok, fragment, got_ok, msg))

    print("通过 %d / %d" % (passed, len(CASES)))
    for name, ok, fragment, got_ok, msg in failed:
        print("\n%s %s" % (mark("✗", "[FAIL]"), name))
        print("   期望：%s%s" % ("通过" if ok else "报错（含 %r）" % fragment,
                                "" if ok else ""))
        print("   实际：%s" % ("通过" if got_ok else "报错"))
        if msg:
            print("   信息：%s" % msg.replace("\n", "\n         "))
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
