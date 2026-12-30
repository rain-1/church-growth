"""Finite checks for report 576. No search limit is treated as divergence."""
from collections import Counter
import argparse

from front562 import ATOM, flow
from observe565 import head
from tree570 import D, I, K, M, S, Z, app, lam, lc, nf, walk

SELF_STEP = lam(3, app(2, app(2, 1, app(0, S, K)), (0, 0)))
SELF = lam(1, app(0, SELF_STEP, I, 0, 0))
TRANSPOSE_STEP = lam(3, app(2, app(1, S, K), app(2, lam(1, (0, 2)), 0)))
TRANSPOSE = lam(1, app(0, TRANSPOSE_STEP, 0, 0, 0))
POWER_STEP = lam(3, app(2, app(2, 1, app(0, S, K)), lam(1, (0, 1))))
POWER = lam(1, app(0, POWER_STEP, 0, 0, 0))


def left(t):
    return app(t, S, K)


def right(t):
    return (t, t)


def check_syntax():
    for size, source in enumerate((SELF, POWER, TRANSPOSE), 87):
        bits = lc.blc(source)
        assert len(bits) == size
        print(size, bits)
    x, g, t = "x", "g", "t"
    assert nf(app(SELF_STEP, g, t, x)) == app(g, app(g, t, left(x)), right(x))
    assert nf(app(POWER_STEP, g, t, x)) == nf(app(g, app(g, t, left(x)), (D, x)))
    assert nf(app(TRANSPOSE_STEP, g, x, t)) == nf(app(g, left(x), app(g, (D, x), t)))
    # S^j K evaluated at S,K and the subsequent cycle on the left edge.
    a = [S, K, Z, (K, Z), I, Z, Z, I, I]
    for u, v, w in zip(a, a[1:], a[2:]):
        assert nf((u, v)) == nf(w)
    cycle = [I, Z, K, S, M, I]
    for u, v in zip(cycle, cycle[1:]):
        assert nf(left(u)) == v
    # When the first leaf is I, rewind three left steps to K.
    first = [I, (D, M), M, (D, (D, S)), Z]
    for i, y in enumerate(first):
        assert nf(walk(f"{i:03b}", K)) == nf(y)


# A single symbol _ denotes *any* closed term without a weak head.
RULE = dict(zip("IZKSMABCDEFGH_", "ZI KI SA MB IH AK IC ID E_ F_ ZG I_ Z_ __".split()))


def values():
    a, b = nf(right(K)), nf(right(S))
    c = nf(right(b))
    d = nf(right(c))
    e = nf(left(d))
    f = nf(left(e))
    g, h = right(f), right(M)
    return dict(zip(RULE, (I, Z, K, S, M, a, b, c, d, e, f, g, h, ATOM)))


def check_table(v):
    assert RULE["_"] == "__"
    assert len({nf(t) for t in v.values() if t != ATOM}) == 13
    for name, t in v.items():
        if name == "_":
            continue
        for u, target in zip((left(t), right(t)), RULE[name]):
            if target == "_":
                assert flow(u, 1)
            else:
                assert nf(u) == nf(v[target])


def grow(w, depth):
    for _ in range(depth):
        w = "".join(RULE[s] for s in w)
    return w


def pairs():
    possible = set(RULE.values())
    while True:
        enlarged = possible | {grow(p, 1)[1:3] for p in possible}
        if possible == enlarged:
            return possible
        possible = enlarged


def factors(size):
    """Cover every window by two adjacent blocks at a power-of-two scale."""
    h = (size - 1).bit_length()
    chunks = [grow(p, h) for p in pairs()]
    return {s[i:i+size] for s in chunks for i in range(1 << h)}


def classify_block(w):
    # A finite head trace reaching ATOM forces an unsolvable subterm.
    # Otherwise prove the shorter prefix never needs to examine any ATOM.
    result = head(*w)
    if result is not None:
        if result[0] == "lambda":
            return "lambda"
        assert result[0] == ATOM
        return "force"
    if flow(app(*w[:20]), 1):
        return "flow"
    return None


def discover(v, limit=256):
    """Find a sharp cutoff, stopping honestly on insufficient proofs."""
    seen = {"I"}
    while True:
        larger = seen | {b for a in seen for b in RULE[a]}
        if larger == seen:
            break
        seen = larger
    assert seen == set(RULE)

    def all_diverge(size):
        unknown = False
        for w in sorted(factors(size)):
            result = classify_block([v[c] for c in w])
            if result == "lambda":
                return False
            if result is None:
                unknown = True
        if unknown:
            raise RuntimeError(f"unresolved window at length {size}")
        return True

    low, high = 0, 1
    while not all_diverge(high):
        if high >= limit:
            raise RuntimeError(f"no uniform cutoff through {limit}")
        low, high = high, min(2 * high, limit)
    while low + 1 < high:
        mid = (low + high) // 2
        if all_diverge(mid):
            high = mid
        else:
            low = mid
    return high


def check_windows(v):
    assert len(pairs()) == 40
    assert {pair[0] for pair in pairs()} == set(RULE)
    counts = Counter(classify_block([v[c] for c in w]) for w in factors(204))
    assert counts == {"force": 6010, "flow": 262}
    # These are genuine leaves of the n=14 instance, indexed from zero.
    witness = grow("I", 12)[1941:1941+203]
    assert head(*(v[s] for s in witness)) == ("lambda", 0)
    print("204 leaves", counts, "and a weak head at 203")


def check_root(v):
    # n >= 10. C_n S A Z I = I, and M^[5] B A diverges.
    for r, prefix in enumerate(("SAZI", "MBA", "I", "Z", "KI")):
        assert grow("I", 8+r).startswith(prefix)
    assert nf((Z, I)) == nf((I, I)) == I
    m = v["B"]
    for _ in range(5):
        m = M, m
    assert flow((m, v["A"]), 1)
    assert (1 << 8) >= 10 + 2 + 204

    for n in (0, 1):
        assert nf((SELF, lc.church(n))) == I
    assert nf(left(left(lc.church(2)))) == Z
    assert nf(right(lc.church(2))) == lc.church(4)
    assert nf(app(left(lc.church(4)), "u", "v")) == (
        ("u", "v"), ("v", ("u", "v")))
    assert head(SELF, lc.church(2), "z", limit=10000) == ("z", 1)
    # Check n = 3..9, expanding only the necessary quarter(s).
    for n in range(3, 10):
        numeral = lc.church(n)
        op = nf(left(numeral))
        first = nf(left(op))
        if n == 3:
            leaves = [nf(left(first)), nf(right(first))]
        else:
            start = next(c for c in "IZKSM" if v[c] == first)
            leaves = [v[c] for c in grow(start, n-2)]
        if n in (3, 4):
            # In the second quarter the right half descends from R R L.
            assert flow(right(right(op)), 1)
            # Its first half is not examined. Use a distinct free symbol.
            leaves += ["unknown"] * (1 << (n-3)) + [ATOM]
        if n == 5:
            assert leaves[:3] == [M, v["B"], v["A"]]
            continue
        if n in (6, 7, 8):
            # The first leaf of the second quarter descends from L R L.
            assert flow(left(nf(right(op))), 1)
            leaves.append(ATOM)
        result = head(numeral, *leaves)
        assert result and result[0] == ATOM
    print("87 bits, weak heads exactly at 0, 1, 2")


def check_power():
    # Rewind four steps from the desired leftmost leaf. The phase repeats
    # after five steps, so we can equivalently advance one step.
    def row(x):
        return [nf(walk(f"{i:04b}", left(x))) for i in range(16)]

    def p(t):
        return nf((D, t))

    u = lam(1, app(0, (1,), 0))
    assert row(K)[:2] == [K, p(Z)]
    assert row(I)[:3] == [I, p(M), M]
    assert row(M)[:3] == [M, p(S), I]
    assert row(Z)[:4] == [Z, p(I), u, p(p(M))]
    assert flow(((M, (M, (M, p(S)))), I), 4) == 3474
    assert flow((u, (u, p(p(M)))), 1)

    # S residue. Check stabilization in the two-argument recurrence.
    xs = row(S)
    w = p(p(Z))
    assert xs[:4] == [S, p(K), K, w]
    for y in (w, Z):
        for z in (nf((K, y)), Z):
            a, b = y, z
            for _ in range(10):
                a, b = b, nf((a, b))
            assert a == b == I and nf(app(a, K, b)) == Z

    j = lam(1, (0, (1,)))
    eta = lam(2, (1, 0))
    for parity in (0, 1):
        expected = [I, p(j), j, p(p(p(I))), (p(p(I)), I)[parity],
                    (p(I), p(eta))[parity], (I, eta)[parity], p(p(u))]
        op = Z
        for seed, target in zip(xs[4:12], expected):
            # Compare iterates 2 with 4 or 3 with 5, proving the orbit
            # returns to the target after two applications.
            z = seed
            for _ in range(2 + parity):
                z = nf((op, z))
            assert z == target and nf((op, (op, z))) == target
            op = target
    assert xs[12] == S and op == p(p(u))
    b = p("u")
    assert nf(app(S, b, b, b)) == (("u", "u"), ("u", "u"))
    assert flow((u, u), 1)
    print("88 bits, checks for all five residues passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--discover", action="store_true", help="search for the window cutoff")
    args = parser.parse_args()
    check_syntax()
    table = values()
    check_table(table)
    if args.discover:
        print("Discovered cutoff", discover(table))
    check_windows(table)
    check_root(table)
    check_power()
