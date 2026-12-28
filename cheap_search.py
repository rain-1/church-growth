"""Finite checks for the two 82-bit brackets. Optional C++ search replay via stdin."""
import argparse
from collections import Counter
import sys

from cg_independent87 import App, Lam, parse, encode, evaluate, require, wiki


def apps(x, *args):
    for arg in args:
        x = App(x, arg)
    return x


H = Lam(Lam(Lam(Lam(apps(1, 4, 4, 3, 2, 1)))))
M = Lam(Lam(App(2, App(2, 1))))
RIGHT = "0100010110011000011001101100000000001010101011011110111101110110100000011100111010"


def source(right):
    body = App(1, App(1, 2)) if right else App(App(1, 1), 2)
    return apps(Lam(apps(1, App(1, Lam(body)), H)), M)


def unroll(t):
    args = []
    while isinstance(t, App):
        args.append(t.arg)
        t = t.op
    return t, args[::-1]


def step(t):
    head, args = unroll(t)
    if head == "M":
        f, x, *rest = args
        return apps(f, App(f, x), *rest)
    require(head == "H", "unexpected head")
    g, a, b, y, *rest = args
    return apps(y, g, g, a, b, y, *rest)


def substitute(t, arg, index=1):
    """Contract only at a closed head redex. The argument has no free indices."""
    if isinstance(t, Lam):
        return Lam(substitute(t.body, arg, index + 1))
    if isinstance(t, App):
        return App(substitute(t.op, arg, index), substitute(t.arg, arg, index))
    require(t <= index, "open abstraction")
    return arg if t == index else t


def head_steps(term, n):
    for _ in range(n):
        head, args = unroll(term)
        require(isinstance(head, Lam) and args, "unexpected WHNF")
        term = apps(substitute(head.body, args[0]), *args[1:])
    return term


def expand(t):
    if isinstance(t, App):
        return App(expand(t.op), expand(t.arg))
    if t == "H":
        return t
    require(callable(t) and t("f")("x") == App("f", App("f", "x")), "wrong residual seed")
    return "M"


def audit():
    require(encode(source(True)) == RIGHT, "winner literal")
    # Also test the actual weak-head sequence from the closed source,
    # without any preliminary reduction inside an argument.
    prefix = head_steps(source(False), 72)
    head, args = unroll(prefix)
    require(head == H and args[:4] == [H] * 4, "direct prefix missing")
    require(head_steps(prefix, 4) == apps(H, H, *args), "direct prefix fails to grow")
    launches = []
    for right in [True, False]:
        bits = encode(source(right))
        require(len(bits) == 82 and parse(bits) == source(right), "closure or size")
        result = expand(evaluate(parse(bits), opaque=H))
        # Independently build F^4 H and G^4 H.
        t = "H"
        for j in range(4):
            t = App(t, App(t, "M")) if right else apps(t, t, "M")
            if j == 1 and not right:
                run = t
                for _ in range(17):
                    run = step(run)
                head, args = unroll(run)
                require(head == "H" and args[:4] == ["H"] * 4, "missing infinite prefix")
                require(step(run) == apps("H", "H", *args), "prefix fails to grow")
        require(result == t, "wrong iteration or grouping")
        launches.append(t)
        print("right" if right else "left", bits, wiki(parse(bits)))
    return launches


def read_tree(s):
    """Prefix applications. Require both marks and at least four left turns per H."""
    depth = [0]
    trees = []
    keep = "H" in s and "M" in s
    for ch in s:
        d = depth.pop()
        if ch == "*":
            depth.extend([d, d + 1])
        else:
            require(ch in "HM", "unexpected tree symbol")
            if ch == "H" and d < 4:
                keep = False
    require(not depth, "incomplete tree")
    if keep:
        for ch in reversed(s):
            trees.append(App(trees.pop(), trees.pop()) if ch == "*" else ch)
        return trees[0]


def check_search(lines, launches):
    hits = {}
    for line in lines:
        mode, s, bits = line.strip().split("\t")
        require(mode in ("0", "1") and len(bits) <= 82 and encode(parse(bits)) == bits,
                "malformed output")
        tree = read_tree(s)
        if tree is not None:
            hits[tree] = min(hits.get(tree, bits), bits, key=len)
    sizes = Counter(map(len, hits.values()))
    require(sizes == {75: 1, 79: 14, 81: 1, 82: 3}, "different search output")
    for tree, right in zip(launches, (True, False)):
        require(hits[tree] == encode(source(right)), "missing witness")
    print("Distinct filtered trees by shortest size", dict(sorted(sizes.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="read cheap_search stdout")
    if parser.parse_args().search:
        check_search(sys.stdin, audit())
    else:
        audit()
