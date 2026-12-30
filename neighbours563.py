"""Report 563. A 79-bit fold and a separate compiler for its parentheses.

Plans are application pairs. A positive integer occupies that many consecutive
leaves in a balanced tree, 0 denotes the initial Church input, and "tail" uses
all remaining leaves. The plan is external information, not a beta reduction.
"""
from importlib import import_module

from fold552 import BITS, sk

lc = import_module("paper.93.check")
app, lam, nf = lc.app, lc.lam, lc.nf
K, S, Z, I = lc.K, lc.S, lc.Z, lc.I
STEP = lam(3, app(2, app(2, 1, (0, K)), S))
SOURCE = lam(1, app(0, STEP, I, 0, 0))


def leaf(n, i):
    """Literal spine leaf after unfolding the fold, before normalizing."""
    if not 0 <= i < 1 << n:
        raise ValueError("outside the stack")
    zeros = n if not i else (i & -i).bit_length() - 1
    return app(S if i else lc.church(n), *([K] * zeros))


# The common prefix of each block uses the first eight consecutive leaves.
# The eraser at position 2 consumes the three-leaf group at positions 3..5.
FIRST = app(1, (1, 3), (1, 1), 1)
BLOCK = {"K": (FIRST, 8), "S": app(FIRST, (1, 1), 1, 5)}


# Positions 9..31 bridge two observations spaced 32 leaves apart.
BRIDGE = app(1, (1, 15), 1, (1, (1, 1)), 1, 1)
PARITY = app(1, FIRST, app((BRIDGE, 1), FIRST, 1, 1), 5)


def blocks(word):
    """Compile a prefix SK tree without changing the order of its leaves."""
    sk.validate(word)
    stack = []
    for c in reversed(word):
        stack.append((stack.pop(), stack.pop()) if c == "A" else BLOCK[c])
    return stack[0]


def direct(word):
    """The entire source spine, regrouped for the SK target."""
    return app(0, 1, 1, 15, blocks(word), "tail")


def uniform(word):
    """One finite prefix plan computing the SK function on every large input."""
    # The accumulator passes a numeral to the supplied continuation.
    succ = sk.lam("vfx", ("f", app("v", "f", "x")))
    step = sk.lam("pc", ("p", sk.lam("v", ("c", (succ, "v")))))
    seed = sk.lam("c", ("c", sk.ZERO))
    compose = sk.lam("fgx", ("f", ("g", "x")))
    # R = B K P absorbs the tail after getting the numerical argument.
    receiver = "AA" + sk.emit(compose) + "K" + word
    head = app(1, 1, 15, blocks(sk.emit(step)), 16)
    return app(0, head, blocks(sk.emit(seed)), blocks(receiver), "tail")


def extend_last(t, delta):
    if type(t) is tuple:
        return t[0], extend_last(t[1], delta)
    if t + delta <= 0:
        raise ValueError("empty filler")
    return t + delta


# Each step consumes K or S as a control letter and a previous state.
JOT_STEP = sk.emit(sk.lam("px", app(
    "p", ("K", "K"), ("K", ("K", sk.lam("ab", ("x", ("a", "b"))))),
    sk.I, app("x", "S", "K"), sk.I)))


def jot_plan(n):
    if n < 84:
        raise ValueError("use n >= 84")
    step = extend_last(blocks(JOT_STEP), -1)
    assert width(step) == 16*84-1
    m = n.bit_length() - 1
    body = blocks("AASKK")
    start = 16*(4*m*n+2+(n >> m))+1
    for i in reversed(range(m)):
        bit = 16*(4*i*n+2+(n >> i))
        window = extend_last(PARITY, start-bit-48)
        body = app(step, window, body)
        start = bit - width(step)
    return app(0, 1, 1, start-2, body, "tail")


def width(plan):
    """Count leaves before the final nonempty tail. Excludes the leading C_n."""
    if type(plan) is tuple:
        return width(plan[0]) + width(plan[1])
    return 0 if plan == "tail" else plan


def instantiate(plan, n, start=-1, stop=None, *, opaque=False):
    """Build the indicated interval. Index -1 denotes the leading numeral."""
    if stop is None:
        stop = 1 << n
    if not -1 <= start < stop <= 1 << n:
        raise ValueError("invalid interval")

    def span(i, count):
        if count == 1:
            return leaf(n, i)
        k = count // 2
        return span(i, k), span(i + k, count - k)

    pos = start

    def go(t):
        nonlocal pos
        if type(t) is tuple:
            return go(t[0]), go(t[1])
        if pos == -1:
            if t != 0:
                raise ValueError("expected C_n")
            pos = 0
            return lc.church(n)
        size = stop - pos if t == "tail" else t
        if not 1 <= size <= stop - pos:
            raise ValueError("insufficient leaves or empty tail")
        pos += size
        if opaque and size > 32:
            return f"gap{pos}"
        return span(pos - size, size)

    result = go(plan)
    if pos != stop:
        raise ValueError("missing leaves")
    return result


def main():
    bits = lc.blc(SOURCE)
    assert len(bits) == 79
    print(len(bits), bits)
    for n, result in enumerate([I, (K, S), (K, S), app(S, S, I)]):
        assert nf((SOURCE, lc.church(n))) == nf(result)
    for n in range(4, 8):
        stack = [leaf(n, i) for i in range(1 << n)]
        assert nf(stack[0]) == ((K,),)
        assert nf(app(lc.church(n), *stack[:9])) == I
        assert nf(app(lc.church(n), *stack)) == S
        assert nf((SOURCE, lc.church(n))) == S
    # All local entry offsets, both possible terminal letters, and all
    # subsequent states. The unknown next block boundary is an open atom.
    head = [S, Z, S, I, S, Z, S]
    states = {K, (K,), Z, nf((S, (K,)))}
    for last in [K, (K,)]:
        row = head + [last]
        for j in range(8):
            assert nf(app(*row[j:])) == (last if j in (5, 7) else nf((S, last)))
    for q in states | {I}:
        assert nf(app(q, *head)) == S
    assert nf(app(S, (Z, "ignored"), (Z, S), K)) == (K,)
    assert nf(app(S, (Z, "gap"), Z, (S, (I, S)), Z, S)) == I
    assert width(PARITY) == 48
    for j in range(1, 254):
        start = 16*j
        window = instantiate(PARITY, 12, start, start + 48)
        assert nf(window) == (S if j % 2 else K)
    print("48-leaf parity decoder, all 253 windows at n = 12")
    for target in [K, S, I, lc.church(2)]:
        word = sk.from_blc(lc.blc(target))
        plan = direct(word)
        n = width(plan).bit_length()
        assert width(plan) == 17 + 16 * (len(word) // 2 + 1)
        assert nf(instantiate(plan, n)) == target
        print("direct", lc.blc(target), "from n =", n)
    for t in [I, K, S, lc.church(2)]:
        plan = uniform(sk.from_blc(lc.blc(t)))
        n = width(plan).bit_length()
        for i in (n, n+1):
            # Normalize the three fixed operands before iterating the first.
            (((numeral, step), seed), receiver), tail = instantiate(plan, i)
            compressed = app(numeral, nf(step), nf(seed), nf(receiver), tail)
            assert nf(compressed) == nf((t, lc.church(i)))
        print("uniform", lc.blc(t), "from n =", n)
    for digits, target in [("11100", K), ("11111000", S)]:
        t = "x"
        for d in digits:
            t = app(t, S, K) if d == "0" else (lam(3, (2, (1, 0))), t)
        assert nf(t) == ("x", target)
    for n in (84, 99, 123, 160, 204, 248):
        # Normalize each fixed step and observation before assembling the chain.
        top, tail = instantiate(jot_plan(n), n, opaque=True)
        head0, chain = top
        expected = I
        def compress(t, k):
            if k == 0:
                return nf(t)
            (step, bit), rest = t
            return app(nf(step), nf(bit), compress(rest, k-1))
        for d in bin(n)[3:]:
            expected = app(expected, S, K) if d == "0" else (lam(3, (2, (1, 0))), expected)
        assert nf(app(head0, compress(chain, n.bit_length()-1), tail)) == nf(expected)
    print("Fixed Jot scheme, six symbolic checks from n = 84")
    plan = uniform(sk.from_blc(BITS))
    print("90-bit function, prefix leaves", width(plan), "from n =", width(plan).bit_length())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
