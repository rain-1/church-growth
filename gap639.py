"""Two-variable tower products and the odd descent of rank 18675853. See report 639."""
from functools import cache

import blc
from gap635 import SOURCE, discover, unfold
from proof37 import homogeneous
from ranges import program
from symbolic import app as application, lam


RANK = 18675853
MINIMUM = 40
FLOOR = 14
TAG = 10_000
TOP = TAG*TAG  # independent +4k and +4m in minimum height and gap


def constant(h):
    """Check that the integer encodes a+b(4k)+c(4m) with b,c binary."""
    a, b, c = h % TAG, h//TAG % TAG, h//TOP
    assert a < 500 and b <= 1 and c in (0, 1)
    return a


def universal():
    """Propose and close the tower calculus on two independent heights."""
    _, finite = discover()
    cut, pad = 12, 8

    def normalize(h):
        n = constant(h)
        if n < cut:
            assert h == n
            return n, 0
        low = cut+(n-cut) % 4
        return low, h-low

    def at(l, d, flip, power):
        x, y = (l+d, l) if flip else (l, l+d)
        return x, -y if power else y

    @cache
    def coeff(l, d, flip, power):
        v = -finite(*at(l, d, flip, power))
        a = -finite(*at(l+4, d, flip, power))-v if l >= cut else 0
        b = -finite(*at(l, d+4, flip, power))-v if d >= cut else 0
        assert a in (0, 4) and b in (0, 4)
        assert v or not (a or b)
        return v, a//4, b//4

    def call(i, j):
        assert constant(i) > 0
        if not j:
            return -(i-1)
        if j == -2:
            # Only inside unfold, after T_i made this P_2. See report.
            return -(1-i % 2)
        assert constant(abs(j)) > 0
        flip = i > abs(j)
        l, x = normalize(min(i, abs(j)))
        d, y = normalize(abs(i-abs(j)))
        k, a, b = coeff(l, d, flip, j < 0)
        return -(k+a*x+b*y)

    def cases(lo, tag):
        yield from range(lo, cut+pad)
        yield from range(cut+pad+tag, cut+pad+tag+4)

    count = 0
    for l in cases(1, TAG):
        for d in cases(0, TOP):
            for flip in range(2 if d else 1):
                for power in range(2):
                    i, j = at(l, d, flip, power)
                    if j == -2:
                        continue
                    pred = call(i, j)
                    constant(-pred)
                    assert pred == unfold(i, j, call, MINIMUM)
                    count += 1

    def product(i, j, power_count=None):
        """Packed symbolic coordinates only. For literal heights use height_product."""
        if j == -2 and i-1 > 2*MINIMUM:
            if power_count is None:
                raise ValueError("P_2 needs a count at this height")
            assert MINIMUM <= power_count and i < TAG
            if i-1 > 2*power_count:
                return -(i-1-2*power_count)
        return call(i, j)

    return product, count


@cache
def checked_table():
    return universal()[0]


def height_product(i, j, power_count=None):
    """Literal T_i on T_j (or P_|j| for j < 0). Zero denotes N.

    Returns the height of the resulting power, zero for N. This evaluates
    the checked affine pieces without packing the caller's integers.
    """
    if not __debug__:
        raise ValueError("use assertions")
    if i < 1 or j == 0 or (power_count is not None and (power_count < MINIMUM or j > 0)):
        raise ValueError("expected positive heights and eligible count")
    if j == -2:
        if i-1 > 2*MINIMUM and power_count is None:
            raise ValueError("supply the power count at this height")
        return max((i-1) % 2, i-1-2*(power_count or MINIMUM))

    def pack(n, tag):
        if n < 20:
            return n, 0
        return tag+20+n % 4, n-20-n % 4

    small, dl = pack(min(i, abs(j)), TAG)
    gap, dg = pack(abs(i-abs(j)), TOP)
    x, y = (small, small+gap) if i <= abs(j) else (small+gap, small)
    v = -checked_table()(x, y if j > 0 else -y)
    return constant(v)+(v//TAG % TAG)*dl+(v//TOP)*dg


def verify(requests):
    call, count = universal()
    for (i, j), expected in requests.items():
        assert j != -2
        a = i+TAG if i >= FLOOR else i
        b = j if abs(j) < FLOOR else j+TAG if j > 0 else j-TAG
        target = expected-TAG if -expected >= FLOOR else expected
        assert call(a, b) == target
    # j = 1 mod 4, K-j = 3 mod 4 with independent parameters.
    j = TAG+37
    k = TOP+j+15
    assert call(k, -j) == 0
    return count


class Loop(Exception):
    """A pending product recurred before it could return."""


def evaluator(odd, requests):
    """d, h, p are D, H and a long power. X denotes D^[4k] M."""
    _, finite = discover()
    active = []

    def power(x):
        return x if x == 'M' or x.startswith('p') else 'p'+x

    @cache
    def app(x, y):
        if (x, y) in active:
            raise Loop(active[active.index((x, y)):])
        active.append((x, y))
        try:
            if x == 'M':
                return power(y)
            if x == 'H':
                return 'h'+y
            if x.startswith('p'):
                return repeat(x[1:], y)
            if (x.endswith('X') and y.endswith('X')
                    and not x[:-1].strip('d') and not y.lstrip('p')[:-1].strip('d')):
                i = x.count('d')
                j = y.count('d')*(-1 if y.startswith('p') else 1)
                assert i >= FLOOR and abs(j) >= FLOOR
                v = requests[i, j] = finite(i, j)
                assert not v or -v >= FLOOR
                return 'M' if not v else 'p'+'d'*(-v)+'X'
            if x.startswith('d'):
                return app(y, app(y, x[1:]))
            if x.startswith('h'):
                return app(app(x[1:], 'd'+y), x[1:])
            raise ValueError((x, y))
        finally:
            active.pop()

    def repeat(x, y):
        seen = {}
        for step in range(MINIMUM+1):
            if y in seen:
                lo = seen[y]
                d = step-lo
                assert 2 % d == 0
                return list(seen)[lo+(odd-lo) % d]
            seen[y] = step
            if step < MINIMUM:
                y = app(x, y)
        raise ValueError("unverified power")

    return app


def tail(start):
    """Return a cyclic obstruction on applying start to A_0,...,A_4."""
    app = evaluator(1, {})
    z = start
    for i in range(5):
        try:
            z = app(z, 'h'*i+'dddddM')
        except Loop as loop:
            return i, loop.args[0]
    raise ValueError("no loop")


def check():
    assert blc.encode(SOURCE) == program(37, RANK)
    requests = {(5, 40): 0, (5, 42): -2}
    app = evaluator(1, requests)
    assert app('dH', 'ddddM') == 'M'
    for i in range(5, 36, 2):
        x = 'd'*i+('X' if i >= 33 else 'M')
        assert app('dH', 'd'+x) == 'ph'+x
    app = evaluator(0, requests)
    x = 'd'*37+'X'
    assert app('hH', x[1:]) == 'p'+x
    z = 'H'
    for _ in range(4):
        z = app(x, z)
    assert z == 'M'
    assert app('dH', 'p'+x) == 'M'
    count = verify(requests)
    i, cycle = tail('M')
    assert tail('pddM') == (i, cycle)
    print(RANK, count, 'tower checks. Loop of length', len(cycle),
          'at argument', i, 'for odd n >= 40.')


def prove(t):
    bases = (SOURCE, (SOURCE[1], SOURCE[1]))
    if t in bases:
        return 'partial'
    if lam(t):
        t = t[0]
        while application(t) and homogeneous(t[1]):
            t = t[0]
            if t in bases:
                return 'partial'


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('use assertions')
    check()
