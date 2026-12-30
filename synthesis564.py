"""Report 564. Ordered application trees and the obstruction at a fixed root.

Run with Python 3.10+ and no dependencies. The parenthesization compiler
uses *additional* information. It does not evaluate the original fold.
"""
from functools import cache
from importlib import import_module

lc = import_module("paper.93.check")
sk = import_module("paper.93.address")
lam, app, nf = lc.lam, lc.app, lc.nf
K, S, I = lc.K, lc.S, lc.I
Y = lam(3, app(1, 0, (2, 0)))
G = Y, K
ENV = {"Y": Y, "G": G, "I": I, "K": K, "X": "x"}
DIRECT = "0001010101100000000101111001011110110000000010111010011110100110000011000101010"
REVERSE = "0001010101100000000101111001011110110011000001100000000101110100111101000101010"


def source(reverse):
    l, r = Y, (0, K)
    if reverse:
        l, r = r, l
    step = lam(3, app(2, app(2, 1, l), r))
    return lam(1, app(0, step, I, 0, 0))


def leaf(n, i, reverse=False):
    x = lc.church(n)
    for digit in format(i, f"0{n}b"):
        x = (x, K) if (digit == "1") != reverse else Y
    return x


def tree(code, leaves):
    """Prefix A for application. Consume leaves in order, ignoring labels."""
    def read():
        return (read(), read()) if next(code) == "A" else next(leaves)

    term = read()
    assert next(code, None) is None and next(leaves, None) is None
    return term


def prefix(s):
    # A fully parenthesized two-child tree has one '(' for each application.
    return s.replace("(", "A").replace(")", "")


def symbols(code):
    return code.replace("A", "")


def expression(pattern):
    word = prefix(pattern)
    return tree(iter(word), iter(ENV[c] for c in symbols(word)))


P = "((Y((GY)K))Y)"
Q = "((G((YI)Y))G)"
PAT = {
    "K": "((Y((GY)(IK)))(K(YX)))",
    "S": "(((YG)Y)(((IK)(KY))X))",
    "I": "(((YG)(YI))((KK)(YX)))",
}


def block(letter):
    compressed = PAT[letter]
    assert symbols(prefix(compressed)) == "YGYIKKYX"
    return prefix(compressed.replace("K", "P", 1)
                  .replace("K", "Q").replace("P", P).replace("Q", Q))


def compile_tree(program, n):
    """Return one prefix parse for the ROOT numeral and all 2^n leaves."""
    sk.validate(program)
    copies = (1 << n) // 16
    m = program.count("K") + program.count("S")
    if copies < m+1:
        raise ValueError("need a block per leaf and one identity block")
    body = "".join("A" if ch == "A" else block(ch) for ch in program)
    return "AAH" + block("I") + ("A" + block("I")) * (copies-m-1) + body


def bounded_nf(t):
    """A search cutoff only. All certificates replay with lc.nf separately."""
    gas = 60

    def go(t):
        nonlocal gas
        stack = []
        while isinstance(t, tuple):
            if len(t) == 2:
                t, a = t
                stack.append(a)
            elif not stack:
                return (go(t[0]),)
            else:
                if gas == 0:
                    raise ValueError
                gas -= 1
                t = lc.subst(t[0], stack.pop())
        while stack:
            t = t, go(stack.pop())
        return t

    return go(t)


@cache
def search(word):
    if len(word) == 1:
        return {nf(ENV[word]): word}
    out = {}
    for i in range(1, len(word)):
        for f, u in search(word[:i]).items():
            for a, v in search(word[i:]).items():
                try:
                    value = bounded_nf((f, a))
                except (ValueError, RecursionError):
                    continue
                out.setdefault(value, f"({u}{v})")
    return out


def shorter():
    # Every interval of length <=4 has at most one multiple-of-four slot.
    # Enumerate even unrealizable windows, e.g. one after the final F.
    env = dict(ENV, E=(K, K), F=lam(2, K))

    def trees(chars):
        if len(chars) == 1:
            yield env[chars]
        for j in range(1, len(chars)):
            for f in trees(chars[:j]):
                for a in trees(chars[j:]):
                    yield f, a

    windows = set()
    for c in "IKEF":
        period = "YGY" + c
        for start in range(4):
            for width in range(1, 5):
                windows.add((period * 2)[start:start+width])
    tests = 0
    for chars in sorted(windows):
        values = [nf(t) for t in trees(chars)]
        tests += len(values)
        assert not (K in values and S in values)
    print("Short windows and full normalizations", len(windows), tests)


def divergence():
    # Full beta normalization below the exact threshold.
    for n, expected in enumerate((I, (Y,), (Y,), lam(2, app(1, 0, Y[0], Y[0])))):
        assert nf((source(True), lc.church(n))) == expected
    # The unrolled reversed tape begins with C_n, K(K K), Y, G, Y, I.
    for n in range(4, 9):
        early = [nf(leaf(n, i, True)) for i in range(15)]
        assert nf(app(lc.church(n), *early[:5])) == Y
        assert early[5:] == [nf(ENV[k]) for k in "YGYKYGYIYG"]

    # Y a b c -> b c (a c), K a b -> a.
    t = app("Y", "Y", "Y")
    p = t, "I"
    stack = ["Y"] + [("Y", "K") if k == "G" else k for k in "YGYKYGYIYG"]
    for _ in range(14):
        while isinstance(stack[0], tuple):
            stack[:1] = stack[0]
        if stack[0] == "Y":
            a, b, c = stack[1:4]
            stack[:4] = [b, c, (a, c)]
        else:
            assert stack[0] == "K"
            stack[:3] = [stack[1]]
    assert stack == ["Y", (p, "Y"), (p, (p, "Y")), ("Y", "K")]
    t = app(Y, Y, Y)
    assert nf((t, I)) == lam(1, app(0, 0, 0))
    assert nf(app(t, "a", "b")) == app("b", ("a", "b"), ("a", ("a", "b")))


def main():
    for rev, bits in enumerate((DIRECT, REVERSE)):
        assert lc.blc(source(rev)) == bits and len(bits) == 79
        print("Source", bits)
    selector = G, (Y, G)
    assert nf((selector, Y)) == S and nf((selector, G)) == K
    for target, word in [(K, "YGYKY"), (K, "GYIYG"),
                         (K, "YGYIKKYX"), (S, "YGYIKKYX"), (I, "YGYIKKYX")]:
        found = search(word)[target]
        assert nf(expression(found)) == target
        print(word, {K: "K", S: "S", I: "I"}[target], found)
    assert nf(expression(P)) == nf(expression(Q)) == K
    assert nf(expression("(((YG)Y)(KY))")) == S
    shorter()
    for letter, expected in (("K", K), ("S", S), ("I", I)):
        code = block(letter)
        assert symbols(code) == "YGYIYGYKYGYIYGYX"
        assert nf(expression(code)) == expected
        print(letter, code)
    for n in range(4, 9):
        tape = [leaf(n, i) for i in range(1 << n)]
        for j in range(0, len(tape), 16):
            assert list(map(nf, tape[j:j+15])) == [nf(ENV[k]) for k in "YGYIYGYKYGYIYGY"]
        for word, goal in (("K", K), ("S", S), ("AASKK", I)):
            if (1 << n) < 16*(len(word)//2+2):
                continue
            code = compile_tree(word, n)
            assert nf(tree(iter(code), iter([lc.church(n)]+tape))) == goal
    divergence()
    print("Full ordered replays and reversed divergence identities passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
