"""Period discovery and affine product certificates for 13772261. Report 627."""
from functools import cache
from math import lcm
from typing import NamedTuple


class Block(NamedTuple):
    h: int
    upper: bool = False
    power: bool = False
    tag: str = ""

    def bare(self):
        return self._replace(power=False)

    def long(self):
        return self._replace(power=True) if self.h else self

    def shift(self, amount, tag=""):
        return self._replace(h=self.h + amount, tag=tag)


N = Block(0)


def lower(x, k):
    assert x.h > 0 and not x.power
    if x.upper and x.h == 1:
        return k.long()
    return x.shift(-1, x.tag)


def unfold(x, y, app, k):
    """Expand G a on y, using the numeral rule when possible."""
    a = lower(x, k)
    return a.long() if y == N else app(y, app(app(y, N), a))


class Need(Exception):
    pass


def products(single, modulus, residue, minimum, limit=400):
    """Iterate until an exact abstract return. Ask for missing divisors."""
    periods = set()

    @cache
    def product(x, y):
        if x == N:
            return y.long()
        if not x.power:
            return single(x, y)
        hist = {}
        op = x.bare()
        for step in range(limit):
            if y in hist:
                start = hist[y]
                d = step - start
                if modulus % d or minimum < start:
                    raise Need(start, d)
                periods.add(d)
                return list(hist)[start + (residue-start) % d]
            hist[y] = step
            y = single(op, y)
        raise ValueError("no short cycle")

    return product, periods


def sampler(k, modulus, residue, minimum):
    """Untrusted finite-height samples, only used for guessing a table."""
    @cache
    def cell(x, y):
        return unfold(x, y, app, Block(k))

    app, _ = products(cell, modulus, residue, minimum)
    return cell


def proof(base, depth, width, cut, start, modulus, residue, minimum):
    """Verify all Y heights and the first depth rows of a second tower.

    K = base + width*c is common to the entire table.
    """
    assert base >= cut and start > cut >= 2 and width >= 1
    assert minimum >= 2 and modulus > 0 and 0 <= residue < modulus
    assert residue**2 % modulus == residue
    k = Block(base, tag="c")
    small = sampler(base, modulus, residue, minimum)
    larger = sampler(base+width, modulus, residue, minimum)

    def split(t):
        if t.upper or t.h < cut:
            assert not t.tag and (not t.upper or 1 <= t.h <= depth), t
            return t, None
        h = cut + (t.h-cut) % width
        return t.shift(h-t.h), t.h-h

    @cache
    def candidate(x, y):
        a, i = split(x)
        b, j = split(y)
        r = small(a, b)
        if i is not None and small(a.shift(width), b) != r:
            return r.shift(i, x.tag)
        if j is not None and small(a, b.shift(width)) != r:
            return r.shift(j, y.tag)
        if larger(a, b) != r:
            return r.shift(0, "c")
        return r

    app, periods = products(candidate, modulus, residue, minimum)

    def letters(tag):
        for i in range(1, start+width):
            yield Block(i, tag=tag if i >= start else "")
        for i in range(1, depth+1):
            yield Block(i, True)

    count = 0
    args = [N] + [v for op in letters("j") for v in (op, op.long())]
    for x in letters("i"):
        for y in args:
            lhs = candidate(x, y)
            rhs = unfold(x, y, app, k)
            assert lhs == rhs, (x, y, lhs, rhs)
            assert lhs == N or (lhs.h > 0 and lhs.power)
            split(lhs)
            count += 1
    return app, k, periods, count


def discover(n, base, depth, width=5, cut=24, start=51):
    """Refine the count modulus by exactly the missing periods."""
    modulus, minimum, history = 1, 2, []
    while True:
        r = n % modulus
        if r*r % modulus != r:
            raise ValueError(f"{n} needs more than one count class mod {modulus}")
        try:
            result = proof(base, depth, width, cut, start, modulus, r, minimum)
            return modulus, minimum, history, result
        except Need as e:
            a, d = e.args
            history.append((a, d))
            minimum = max(minimum, a)
            modulus = lcm(modulus, d)


def infer(n=385, base=61, depth=11, max_width=5):
    """Try constant-offset tables with successively longer height strides."""
    for width in range(1, max_width+1):
        try:
            result = discover(n, base, depth, width)
        except (ValueError, AssertionError, RecursionError):
            continue
        return width, result
    raise ValueError("no table verified within the search window")


def trace(f, x, steps):
    path = []
    for _ in range(steps):
        x = f(x)
        path.append(x)
    return path


def descent(f, width, limit=30):
    """Look for a repeated symbolic phase with a strictly lower height.

    Recheck with the common parameter c and the varying height independent.
    Require that every point of the descent avoids N until the last step.
    """
    seen = {}
    x = N
    for step in range(1, limit+1):
        x = f(x)
        if x == N:
            return step
        if not (x.tag == "c" and not x.upper and x.power):
            continue
        phase = x.h % width
        if phase not in seen:
            seen[phase] = step, x.h
            continue
        start, top = seen[phase]
        length = step-start
        if top-x.h != width:
            raise ValueError("need a different stride")
        # A step at any height top+width*i follows the same affine path.
        path = trace(f, Block(top, power=True, tag="i"), length)
        assert all(y.tag == "i" and y.power and not y.upper for y in path)
        offsets = tuple(y.h-top for y in path)
        assert offsets[-1] == -width
        # Continue with literal heights down to the first exceptional pass.
        for h in range(top-width, 0, -width):
            path = trace(f, Block(h, power=True), length)
            if path != [Block(h+d, power=True) for d in offsets]:
                assert path[-1] == N and N not in path[:-1]
                return start, top, offsets, h, tuple(path)
        raise ValueError("no base case")
    raise ValueError("no short return or affine descent")


def scan(n=385, limit=20):
    """Build only the lower levels required to probe each new row.

    Stop at a certified descending orbit or fail without a conclusion.
    """
    rows = []
    for level in range(1, limit+1):
        width, table = infer(n=n, depth=level-1)
        mod, minimum, history, (app, k, periods, cells) = table
        assert app(Block(1), k.shift(3, "c")) == k.long()

        def step(y):
            return unfold(Block(level, True), y, app, k)

        result = descent(step, width)
        rows.append((mod, minimum, cells, result))
        if not isinstance(result, int):
            return rows, width, table
    raise ValueError("no descending row within the search window")


def check():
    from blc import encode
    from blocks_bound import named
    from ranges import program
    assert encode(named(r"\m.m D (\a\b.b (b m a))")) == program(37, 13772261)
    scans, width, (mod, minimum, history, (app, k, periods, cells)) = scan()
    assert len(scans) == 12
    assert [r[0] for r in scans] == [60]*7 + [420]*5
    assert all(r[1] <= 25 for r in scans[:7])
    # Refine the compatible class 25 mod 60 in two ways. The period of
    # row seven forces different answers on the actual w-fold calls.
    extensions = [r for r in range(25, mod, 60) if (r*r-r) % mod == 0]
    assert extensions == [85, 385]
    w2, (m2, b2, _, (other, k2, _, cells2)) = infer(n=85, depth=10)
    assert (w2, m2) == (5, 420) and b2 <= 85
    assert other(Block(1), k2.shift(3, "c")) == k2.long()
    alt = [descent(lambda y: unfold(Block(i, True), y, other, k2), w2)
           for i in range(1, 12)]
    assert alt[:7] == [r[-1] for r in scans[:7]]
    assert alt[7:] == [3, 2, 6, 4]
    assert other(Block(7, True), N) == Block(6, True, True)
    print("85 mod 420:", cells2, "products, A1..11", alt)
    print("Probe A1..12, count moduli", [r[0] for r in scans])
    print(sum(r[2] for r in scans), "symbolic products over the 385 mod 420 scan")
    assert width == 5 and mod == 420 and minimum <= 385 and cells == 8778
    print(f"13772261: height stride {width}, count modulus {mod}, minimum {minimum}")
    print("Refinements (preperiod, period)", history)
    print(cells, "verified products, periods", sorted(periods))
    # K = w-4. Y_1 Y_(w-1) supplies the waiting power that starts A.
    assert app(Block(1), k.shift(3, "c")) == k.long()
    rows = [descent(lambda y: app(Block(i, True), y), width) for i in range(1, 12)]
    assert rows == [r[-1] for r in scans[:-1]] == [2, 6, 4, 6, 4, 3, 7, 2, 2, 7, 2]
    print("First returns from N at A1..11", rows)

    def f(y):
        return unfold(Block(12, True), y, app, k)

    result = descent(f, width)
    assert result == scans[-1][-1] == (3, 60, (-3, -4, -5), 15,
                      (Block(12).long(), Block(1).long(), N))
    assert trace(f, N, 3) == [Block(i, True, True) for i in (11, 10)] + [
        k.shift(-1, "c").long()]
    print("A12 reaches K-1 in 3 steps, offsets", result[2], "until height 15")
    print("A12 least shape period 3*w/5-6 on n = 385 mod 420")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
