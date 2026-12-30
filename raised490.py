"""Repeated moving resets. Recognizer, exact tail depths and a small census.

See report 490. Depth counts complete calls of T=F_(omega^2+omega) from
the cutoff, not from the last successful input. No large numeral is expanded.
"""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from functools import cache

import blc
from blocks_bound import named
import partial_reset
import ranges
import reset37
from round_depth import field
from symbolic import app, lam
import towers


@dataclass(frozen=True)
class Raised:
    clock: int
    seed: int
    copies: int
    delay: bool
    hits: tuple[int, ...]

    def depth(self):
        """n denotes the most recent hit, computed separately for each residue."""
        calls = field(self.clock)
        if self.delay:
            calls = f"({calls}-1)"
        shift = "-1" if self.copies == towers.ONE and self.seed == towers.N else ""
        return f"{calls}/3{shift}"

    def gaps(self):
        return tuple(min((i - j) % 6 for j in self.hits) for i in range(6))


def tree_index(t, var):
    if t == var:
        return towers.N
    if app(t):
        a, b = (tree_index(x, var) for x in t)
        if a is not None and b is not None:
            return towers.power(b, a)


def recognize(f):
    """Prove the eventual profile on both delayed and direct seeds."""
    if not lam(f) or not app(f[0]):
        return
    step, v = f[0]
    delay = lam(v)
    seed = tree_index(v[0], 1) if delay else tree_index(v, 0)
    if seed is None:
        return
    h, bare = towers.ONE, 0
    while app(step):
        q, step = step
        p = tree_index(q, 0)
        if p is None:
            return
        h = towers.mul(h, p)
        bare += int(q == 0)
    if h == towers.ONE or not lam(step):
        return
    body, r = step[0], towers.ZERO
    while app(body):
        op, body = body
        exponent = towers.ONE
        while app(op):
            q, op = op
            p = tree_index(q, 1)
            if p is None:
                return
            exponent = towers.mul(exponent, p)
        if op != 0:
            return
        r = towers.plus(r, exponent)
    if r == towers.ZERO or body != partial_reset.STEP[0][1]:
        return
    hits = (0,) if not delay else ((4,) if bare % 2 else (2, 4))
    return Raised(h, seed, r, delay, hits)


@cache
def trees(leaves):
    if leaves == 1:
        return (0,)
    return tuple((a, b) for i in range(1, leaves)
                 for a in trees(i) for b in trees(leaves-i))


def operators(step, leaves):
    if leaves == 0:
        yield step
        return
    for i in range(1, leaves+1):
        for a in trees(i):
            for b in operators(step, leaves-i):
                yield a, b


def up(t):
    return 1 if t == 0 else (up(t[0]), up(t[1]))


def members41():
    """All literal sources of this grammar through 41, in rank order by size."""
    packet = partial_reset.STEP[0][1]
    result = []
    for op, extra in [
        ((0, packet), 0),
        ((0, (0, packet)), 4),
        (((1, 0), packet), 5),
        ((0, (0, (0, packet))), 8),
    ]:
        for l in range(1, 4):
            for a in range(1, 4):
                for delay in (False, True):
                    size = 33 + 4*(l+a-2) + extra + delay*(2+a)
                    if size > 41:
                        continue
                    for head in operators((op,), l):
                        for v in trees(a):
                            f = ((head, (up(v),) if delay else v),)
                            bits = blc.encode(f)
                            assert len(bits) == size
                            result.append((size, ranges.rank(bits), bits))
    return sorted(result)


def order_key(d, residue):
    """For recognized programs of at most 41 bits, note 490.

    First compare the effective clock at the last hit. Then compare the
    exponent of t = copies * seed**copies at the first reset.
    """
    n, one = towers.N, towers.ONE
    two = towers.const(2)
    nn = towers.power(n, n)
    gap = d.gaps()[residue]
    growth, degree = {
        n: (0, 1), towers.power(n, two): (0, 2),
        towers.power(n, towers.const(3)): (0, 3),
        nn: (1, -gap), towers.mul(n, nn): (1, 1-gap),
        towers.power(nn, n): (2, 0), towers.power(n, nn): (3, 0)
    }[d.clock]
    strength = [
        (n, one), (n, two), (n, towers.const(3)),
        (nn, one), (n, n), (nn, two),
        (towers.power(nn, n), one), (towers.power(n, nn), one),
    ].index((d.seed, d.copies))
    return growth, degree, -gap, -int(d.delay), strength


def signs(left, right):
    """Eventual running-record comparison by cutoff residue 0 through 5."""
    if max(len(left), len(right)) > 41:
        return "?"
    a, b = (recognize(blc.parse(bits)) for bits in (left, right))
    if a is None or b is None:
        return "?"
    out = ""
    for i in range(6):
        x, y = order_key(a, i), order_key(b, i)
        out += ">" if x > y else "<" if x < y else "="
    return out


SOURCES = {
    (37, 17240150): r"\m.m (\x.x (x (\a\b.b a x))) m",
    (38, 32144183): r"\m.m (\x.m x (\a\b.b a x)) m",
    (40, 101513046): r"\m.(m m) (\x.x (\a\b.b a x)) (\b.m)",
    (41, 207468131): r"\m.(m m) (\x.x (x (\a\b.b a x))) m",
    (41, 205469953): r"\m.m (\x.x (x (x (\a\b.b a x)))) m",
    (42, 387628546): r"\m.(m m) (\x.m x (\a\b.b a x)) m",
}


def check():
    from atlas import numeral
    from shortlist35 import nf

    partial_reset.identities()
    rows = members41()
    assert len({b for _, _, b in rows}) == len(rows)
    for size, rank, b in rows:
        assert ranges.program(size, rank) == b and recognize(blc.parse(b))
    for (size, rank), text in SOURCES.items():
        term = named(text)
        assert blc.encode(term) == ranges.program(size, rank)
        d = recognize(term)
        assert d and (size > 41 or (size, rank, blc.encode(term)) in rows)
        if not d.delay:
            z = numeral(0) if d.clock == towers.N else (0,) if size == 41 else ((((0, 1), numeral(0)),),)
            assert nf((term, numeral(0))) == z
            assert nf((term, numeral(1))) == nf((partial_reset.STEP, numeral(1)))
    assert recognize(blc.parse(reset37.CLOCK)).depth() == "n^(n)/3-1"
    assert recognize(named(SOURCES[41, 207468131])).depth() == "n^(n)/3"
    assert recognize(named(SOURCES[40, 101513046])).gaps() == (2, 3, 0, 1, 0, 1)
    assert recognize(named(SOURCES[38, 32144183])).copies == towers.N
    assert recognize(named(r"\m.m (\x.m x (x (\a\b.b a x))) m")).copies == towers.plus(towers.N, towers.ONE)
    inputs = {rank: b for _, rank, b in rows}
    assert signs(inputs[101513046], reset37.CLOCK) == "<<>>>>"
    assert signs(inputs[207468131], reset37.CLOCK) == ">>>>>>"
    assert signs(inputs[17240150], reset37.SEED) == "<<<<<<"
    assert signs(inputs[32144183], reset37.SEED) == ">>>>>>"
    assert signs(inputs[206167357], inputs[207513803]) == "======"
    for size, winners in [(37, [17419800]*6), (38, [17419800]*6),
                          (40, [17419800]*2+[101513046]*4), (41, [208094991]*6)]:
        candidates = [b for m, _, b in rows if m <= size]
        for j, r in enumerate(winners):
            assert all(signs(inputs[r], b)[j] != "<" for b in candidates)
    for bad in (r"\m.m (\x.x x (\a\b.b a x)) m",
                r"\m.m (\x.x (x (\a\b.b a m))) m", r"\m.m (\x.x x) m",
                r"\m.m (\x.x (x (\a\b.b a x))) (\a.a)"):
        assert recognize(named(bad)) is None

    # Verify both power laws while A, B and the test variable stay rigid.
    for s in range(2, 5):
        for r in range(1, 4):
            u = 0
            for _ in range(r):
                u = numeral(s), u
            action = 1
            for _ in range(s**r):
                action = 0, action
            assert nf((u, 1)) == action
            k = s**r
            v = 1
            for _ in range(r):
                v = (numeral(k), 0), v
            for _ in range((r-1)*k):
                action = 0, action
            assert nf(v) == action
    for s in range(6, 40):
        for r in range(2, 20):
            t = r*s**r
            assert 2*(s+6)+3 <= t and s+r+1 < 4*t
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    args = ArgumentParser(description=__doc__)
    args.add_argument("bits", nargs="*")
    args.add_argument("--compare", nargs=2, metavar=("LEFT", "RIGHT"))
    options = args.parse_args()
    if options.compare:
        print(signs(*options.compare))
        raise SystemExit
    inputs = options.bits
    if not inputs:
        rows = check()
        print("sources by size:", dict(sorted(Counter(n for n, _, _ in rows).items())))
        inputs = [b for _, _, b in rows]
    print("bits rank BLC | clock seed copies hit-residues depth")
    for b in inputs:
        d = recognize(blc.parse(b))
        if d is None:
            print(b, "unknown")
        else:
            print(len(b), ranges.rank(b), b, "|", field(d.clock), field(d.seed),
                  field(d.copies), d.hits, d.depth())
