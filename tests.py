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

#: 这些用例直接跑 examples/ 下的文件；src 写 None 时按名字查这张表。
EXAMPLE_FILES = {
    "文档 §6 例子（归纳）": "doc_section6.fml",
    "加法交换律（三层归纳 + 两条引理）": "comm_add.fml",
    "加法消去律（∀ 前置 + succ 单射）": "add_cancel.fml",
    "或的引入与消去（or_demo）": "or_demo.fml",
    "否定与经典逻辑（neg_demo）": "neg_demo.fml",
}

def case(name, src, ok, fragment=""):
    return (name, src, ok, fragment)

CASES = [
    # ---------------- 示例文件（整体回归） ----------------
    ("加法交换律（三层归纳 + 两条引理）", None, True, ""),
    ("或的引入与消去（or_demo）", None, True, ""),
    ("否定与经典逻辑（neg_demo）", None, True, ""),

    # ---------------- 声明与名字 ----------------
    case("报错：未声明的名字", """
pred P: 0;
prop c Q;
""", False, "未声明的谓词"),
    case("报错：重名声明", NAT + """
func zero: 0;
""", False, "已经声明过了"),
    case("报错：谓词元数不对", NAT + """
prop p belong(zero);
""", False, "需要 2 个参数"),

    # ---------------- 量词实例化 ----------------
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

    # ---------------- 未证的 prop 不能当已证事实 ----------------
    case("报错：未证的 prop 不能直接当步骤引用", """
pred P: 0;
prop p P;
prop g P;
proof g {
    a: p;
    qed a;
};
""", False, "只是 prop 声明"),
    case("报错：未证的 prop 不能用于 and", """
pred P: 0;
prop p P;
prop g P;
proof g {
    a: and[p, p];
    b: left[a];
    qed b;
};
""", False, "只是 prop 声明"),
    case("报错：qed 不能指向未证的 prop", """
pred P: 0;
prop g P;
proof g {
    qed g;
};
""", False, "只是 prop 声明"),
    case("报错：cases 的前提不能是未证的 prop", """
pred P: 0; pred Q: 0; pred R: 0;
prop hPQ P | Q;
prop hR R;
axiom: hR;
prop g R;
proof g {
    c: R cases[hPQ] {
        left: lp { a: hR; qed a; };
        right: rq { b: hR; qed b; };
    };
    qed c;
};
""", False, "只是 prop 声明"),

    # ---------------- 量词不得遮蔽外层变量 ----------------
    case("报错：内层 any 不能和外层 any 重名", """
pred P: 1;
prop h any x { any x { P(x) } };
""", False, "不允许遮蔽外层变量"),
    case("报错：assume 里的 any 不能和目标拆出的变量重名", """
pred Q: 2;
prop g any y { any x { x = y -> any y { Q(x, y) } -> any y { Q(y, y) } } };
proof g {
    h1: assume x = y {
        h2: assume any y { Q(x, y) } {
            t: rw[h1, h2];
        };
    };
    qed h1.h2.t;
};
""", False, "不允许遮蔽外层变量"),
    case("报错：量词变量不能和已声明的名字重名", NAT + """
prop h any zero { belong(zero, Nat) };
""", False, "和已声明的名字重名"),
    case("报错：rw 不捕获量词变量（rename 出的同名绑定）", """
pred P: 2;
func a: 0;
prop h any z { any q { P(z, q) } };
axiom: h;
prop g any y { a = y -> P(y, y) };
proof g {
    h1: assume a = y {
        r: rename[h, q, y];
        s: r[z: a];
        t: rw[h1, s];
    };
    qed h1.t;
};
""", False, "变量捕获"),

    # ---------------- 否定与经典逻辑 ----------------
    case("否定引入 not_intro：P -> false ⇒ ~P", """
pred P: 0;
prop h P -> false;
axiom: h;
prop g ~P;
proof g {
    n: not_intro[h];
    qed n;
};
""", True),
    case("否定引入配合 assume：P -> ~~P", """
pred P: 0;
prop g P -> ~~P;
proof g {
    h: assume P {
        n: assume ~P {
            f: absurd[h, n];
        };
        ni: not_intro[n.f];
    };
    qed h.ni;
};
""", True),
    case("矛盾 + 爆炸：P 与 ~P ⇒ Q", """
pred P: 0; pred Q: 0;
prop hP P;
prop hNP ~P;
axiom: hP, hNP;
prop g Q;
proof g {
    f: absurd[hP, hNP];
    e: efq[Q];
    q: apply[e, f];
    qed q;
};
""", True),
    case("absurd 两个参数顺序可换", """
pred P: 0;
prop hP P;
prop hNP ~P;
axiom: hP, hNP;
prop g false;
proof g {
    f: absurd[hNP, hP];
    qed f;
};
""", True),
    case("排中律 lem[P]：得 P | ~P", """
pred P: 0;
prop g P | ~P;
proof g {
    c: lem[P];
    qed c;
};
""", True),
    case("排中律 + cases 证 ~~P -> P", """
pred P: 0;
prop g ~~P -> P;
proof g {
    h: assume ~~P {
        c: lem[P];
        d: P cases[c] {
            left: p { a: p; qed a; };
            right: np {
                f: absurd[h, np];
                e: efq[P];
                b: apply[e, f];
                qed b;
            };
        };
    };
    qed h.d;
};
""", True),
    case("双重否定引入 dni：P ⇒ ~~P", """
pred P: 0;
prop hP P;
axiom: hP;
prop g ~~P;
proof g {
    n: dni[hP];
    qed n;
};
""", True),
    case("双重否定消去 dne：~~P ⇒ P", """
pred P: 0;
prop g ~~P -> P;
proof g {
    h: assume ~~P {
        d: dne[h];
    };
    qed h.d;
};
""", True),
    case("rw 能重写 ~ 里面的项", """
func a: 0; func b: 0;
pred P: 1;
prop eq b = a;
prop hb ~P(b);
axiom: eq, hb;
prop g ~P(a);
proof g {
    r: rw[eq, hb];
    qed r;
};
""", True),
    case("报错：not_intro 参数不是 A -> false", """
pred P: 0; pred Q: 0;
prop h P -> Q;
axiom: h;
prop g ~P;
proof g {
    n: not_intro[h];
    qed n;
};
""", False, "必须是 A -> false"),
    case("报错：absurd 两个参数不互补", """
pred P: 0; pred Q: 0;
prop hP P;
prop hQ Q;
axiom: hP, hQ;
prop g false;
proof g {
    f: absurd[hP, hQ];
    qed f;
};
""", False, "必须互为否定"),
    case("报错：dne 参数不是 ~~A", """
pred P: 0;
prop hP P;
axiom: hP;
prop g P;
proof g {
    d: dne[hP];
    qed d;
};
""", False, "必须是 ~~A"),
    case("报错：false 是保留字，不能声明", """
pred P: 0;
prop false P;
""", False, "恒假命题"),
    case("报错：lem 的参数要写公式，不能写命题名", """
pred P: 0;
prop hP P;
prop g P | ~P;
proof g {
    c: lem[hP];
    qed c;
};
""", False, "要写公式本身"),

    # ---------------- 蕴含消去 apply ----------------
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

    # ---------------- 等式：rw / sym / refl ----------------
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
    case("报错：变量捕获（外层量词抓走代入项）", """
pred P: 2;
prop h any x { any y { P(x, y) } };
axiom: h;
prop g any x { P(x, x) };
proof g {
    a: h[y: x];          // 代入的 x 会被外面那层 any x 抓住
    qed a;
};
""", False, "变量捕获"),
    case("sym 对调 + refl 自反", """
func a: 0;
func f: 1;
prop h f(a) = a;
axiom: h;
prop g a = f(a);
proof g {
    r: refl[a];          // a = a
    s: sym[h];           // a = f(a)
    qed s;
};
""", True),

    # ---------------- 合取 ----------------
    case("合取：left / right / and（消去不吃掉原件）", """
pred P: 0;
pred Q: 0;
prop h P & Q;
axiom: h;
prop g P & Q;
proof g {
    c: and[left[h], right[h]];   // 取过 left 后 h 还在，才能再取 right
    qed c;
};
""", True),
    case("参数位置的内联公式含 & 和 =", """
pred P: 0; pred Q: 0;
func a: 0; func b: 0;
prop hP P; prop hQ Q;
axiom: hP, hQ;
prop g (P & Q) & P;
proof g {
    c: and[P & Q, hP];
    qed c;
};
""", True),

    # ---------------- 假设 assume 与 h.a ----------------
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

    # ---------------- 变量改名 rename ----------------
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

    # ---------------- 归纳 ind / 目标带 any / qed ----------------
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
    case("报错：归纳缺 base", NAT + """
prop g any x { belong(x, Nat) -> belong(x, Nat) };
proof g {
    i: ind[x] {
    };
    qed i;
};
""", False, "缺少名为 base"),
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

    # ---------------- 或的引入 or ----------------
    case("or：左边是公理，得 h1 | h2（含不带步骤名的写法）", """
pred P: 0;
pred Q: 0;
prop h1 P;
prop h2 Q;
axiom: h1;
prop g P | Q;
proof g {
    or[h1, h2];          // 不带步骤名：只检查这一行，关键字识别走的就是这条路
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

    # ---------------- 或的消去 cases ----------------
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
            # 整份 examples 文件：按名字查表，不做子串猜测
            if name not in EXAMPLE_FILES:
                raise SystemExit("用例 %r 没在 EXAMPLE_FILES 里登记对应文件" % name)
            path = os.path.join(HERE, "examples", EXAMPLE_FILES[name])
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
