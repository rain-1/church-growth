"""Find commuting observations of a Church iteration. See report 504."""

import math
from functools import lru_cache

from shortlist35 import literal
from symbolic import app, free, lam, numeric, replace, small

N = numeric("input")
Z = numeric("fresh")


def join(t, args):
    for y in args:
        t = t, y
    return t


def split(t):
    xs = []
    while app(t):
        t, x = t
        xs.append(x)
    return t, tuple(reversed(xs))


class Stop(Exception):
    pass


class Split(Exception):
    pass


def absent(t):
    return t != Z and (not (app(t) or lam(t)) or all(map(absent, t)))


def factor(t, z):
    # Stay outside binders to avoid capturing variables of z.
    if t == z:
        return 0
    if not app(t):
        if not absent(t):
            raise Stop
        return replace(t, None, 0, 1)
    return factor(t[0], z), factor(t[1], z)


def run(b, residue, mod, budget=1400):
    fuel = budget

    def spend(u):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or not small(u, 200):
            raise Stop

    @lru_cache(maxsize=1024)
    def raw(t):
        spend(t)
        if app(t):
            f, x = t
            if lam(f):
                return raw(replace(f[0], x))
            f = raw(f)
            if lam(f):
                return raw(replace(f[0], x))
            x = raw(x)
            if f == N and lam(x) and (x == (0,) or not free(x[0])):
                return x
            return f, x
        if lam(t):
            x = raw(t[0])
            return N if x == (N, 0) else (x,)
        return t

    def descend(f, x, h):
        y = (f, x)
        if h == 0:
            return raw(y)
        return norm(y, h - 1)

    def orbit(y, f, h, k, p, offset=None):
        seen = {}
        vals = []
        for i in range(16):
            if y in seen:
                j = seen[y]
                if k + p * j > 32:
                    break
                # With a countdown, n - offset - floor((n-k)/p) steps remain.
                if offset is not None and 32 - offset - (32 - k) // p < j:
                    break
                d = p * (i - j)
                if mod % d:
                    raise Split(d)
                cnt = (residue - k) // p
                if offset is not None:
                    cnt = residue - offset - cnt
                return vals[j + (cnt - j) % (i - j)]
            seen[y] = i
            vals.append(y)
            y = descend(f, y, h)
        return None

    def transport(f, x, args, h):
        # Seek A(F^(k+p) z) = C(A(F^k z)), A(u) = u args.
        prev = []
        cur = Z
        for i in range(6):
            w = raw(join(cur, args))
            if absent(w):
                return w
            for k, v in enumerate(prev):
                try:
                    c = (factor(w, v),)
                except Stop:
                    continue
                p = i - k
                if mod % p:
                    raise Split(p)
                y = x
                for _ in range(k + (residue - k) % p):
                    y = raw((f, y))
                y = raw(join(y, args))
                if h:
                    y = norm(y, h - 1)
                if c == (0,):
                    return y
                a = orbit(y, c, h, k, p)
                if a is not None:
                    return a
            prev.append(w)
            cur = raw((f, cur))
        return None

    def countdown(f, x, h):
        # If F appends a block, try to expose a second numeral iterator.
        a, block = split(raw((f, Z)))
        if a != Z or not block or not all(map(absent, block)):
            return None
        y = x
        for offset in range(1, 6):
            a, xs = split(y)
            if a == N and len(xs) == 2:
                g, u = xs
                # G z t = z (T t).
                w = raw((g, Z))
                if lam(w) and app(w[0]) and w[0][0] == Z and absent(w[0][1]):
                    t = (w[0][1],)

                    def state(v, u=u):
                        return raw(join((u, v), block[1:]))

                    def power(v, d, t=t):
                        for _ in range(d):
                            v = raw((t, v))
                        return v

                    for k in range(3):
                        target = state(power(Z, k))
                        for d in range(2, 7):
                            if raw((f, state(power(Z, d + k)))) != target:
                                continue
                            if mod % d:
                                raise Split(d)
                            z = state(power(block[0], k + (residue - k) % d))
                            return orbit(z, f, h, k, d, offset)
            y = raw((f, y))
        return None

    @lru_cache(maxsize=1024)
    def norm(t, h):
        spend(t)
        t = raw(t)
        u, args = split(t)
        if u != N or len(args) < 2 or not lam(args[0]):
            return t
        f, x, *rest = args
        if h >= 3:
            try:
                a = countdown(f, x, h)
                if a is not None:
                    return norm(join(a, rest), h)
            except Stop:
                pass
        for j in range(len(rest) + 1):
            try:
                a = transport(f, x, rest[:j], h) if j else orbit(x, f, h, 0, 1)
            except Stop:
                continue
            if a is not None:
                return norm(join(a, rest[j:]), h)
        return t

    try:
        return norm((b, N), 3)
    finally:
        norm.cache_clear()
        raw.cache_clear()


def pure(t):
    return t != N and (not (lam(t) or app(t)) or all(map(pure, t)))


def power(t):
    if t == N:
        return "n"
    if app(t):
        a, b = map(power, t)
        if a and b:
            return "(" + b + "^" + a + ")"


def classify(t):
    if p := power(t):
        return p
    if pure(t):
        k = literal(t)
        return "miss" if k is None else str(k)
    if lam(t):
        head, args = split(t[0])
        if head == 0 or (head == N and len(args) == 2 and args[0] == 0):
            return "miss"
        if head == N and len(args) == 1 and lam(args[0]):
            f, block = split(args[0][0])
            if f == 0 and block:
                return "miss"
        if lam(t[0]) and lam(t[0][0]):
            return "miss"


def analyze(b):
    def go(r, m):
        try:
            t = run(b, r, m)
            x = classify(t)
            if not x:
                raise Stop
            return [(r, m, x)]
        except Split as e:
            d = math.lcm(m, e.args[0])
            if d > 24:
                raise Stop
            return [z for s in range(r, d, m) for z in go(s, d)]

    try:
        return go(0, 1)
    except (Stop, RecursionError):
        return None


def prove(b):
    if analyze(b):
        return "transport"


def check_countdowns():
    """Check the countdown identities and representative addresses on a family."""
    import blc
    from ranges import program
    from universal492 import nf

    flip = (((0, 1),),)
    for t in range(1, 7):

        def power(x, n):
            for _ in range(n):
                x = (flip, x)
            return x

        b = (((1, nf(power(0, t))),),)
        f = ((0, b),)
        source = ((((0, f), 0), 0),)
        assert len(blc.encode(source)) == 31 + 7 * t
        if t == 1:
            assert blc.encode(source) == program(38, 33137012)
        # 0 is an open variable here.
        assert nf(((b, power(0, t + 1)), b)) == nf((b, 0))
        for j in range(t + 1):
            e = (b, power(b, j))
            assert nf((e, b)) == nf((b, power(b, t - j)))
            assert nf((e, 0)) == nf(((1, power(0, j)),))
        for n in range(3 * (t + 1), 5 * (t + 1)):
            j = t * n
            for _ in range(n - 3):
                j = t - j if j <= t else j - t - 1
            assert (j == 0) == (n % (2 * t + 2) in (t + 1, t + 2))


def replay():
    import csv
    from pathlib import Path

    import blc
    from ait_replay import output
    from ranges import program

    checked = 0
    timed_out = 0
    found = {}
    path = Path(__file__).parent / "results/unrouted/remaining38.csv"
    with path.open() as f:
        rows = list(csv.DictReader(f))
    for row in rows:
        k = int(row["rank"])
        b = blc.parse(row["program"])
        tab = analyze(b)
        if not tab:
            continue
        assert program(38, k) == row["program"]
        period = math.lcm(*(d for _, d, _ in tab))

        def get_score(i, tab=tab):
            (score,) = (x for r, m, x in tab if i % m == r)
            return score

        scores = tuple(map(get_score, range(period)))
        found[k] = scores
        print(k, row["term"], scores)

        # Independent concrete check of one cycle, when tractable.
        for n in range(32, 32 + period):
            try:
                obs = output(b, n, limit=250000)
            except TimeoutError:
                timed_out += 1
                continue
            except ValueError:
                obs = None
            score = scores[n % period]
            expect = {"n": n, "(n^n)": n**n, "miss": None, "0": 0, "1": 1}[score]
            assert (None if obs == "I" else obs) == expect, (k, n, obs, expect)
            checked += 1
    assert (len(rows), len(found)) == (955, 13)
    for k, m, success, value in (
        (33137064, 12, (0, 5), "n"),
        (33137012, 4, (2, 3), "n"),
        (33136919, 5, (1,), "(n^n)"),
    ):
        assert found[k] == tuple(value if j in success else "miss" for j in range(m))
    b = blc.parse(program(38, 33136919))
    assert output(b, 6) == 6**6
    print(
        len(found), "certified tails;", checked, "finite checks;", timed_out, "timeouts"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check_countdowns()
    replay()
