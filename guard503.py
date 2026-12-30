"""Synthesize finite application grammars with guarded observations. Report 503."""
from functools import cache
from itertools import product

from candidates35_grammar import spine
from negative42 import free as open_term
from symbolic import app, free, lam, replace, small


def _nonerasing(t):
    return type(t) == int or ((not lam(t) or free(t[0])) and all(map(_nonerasing, t)))


def _count(t, i):
    if type(t) == int:
        return int(t == i)
    return sum(_count(v, i + lam(t)) for v in t)


def _sealed(t, i, depth=0):
    """No references to any of the i binders younger than our probe."""
    if type(t) == int:
        return t < depth or t >= depth + i
    return all(_sealed(v, i, depth + lam(t)) for v in t)


def _guard(t, i, some, inner, d):
    """Protect all free i's, or find just one protected i in lambda-I."""
    if type(t) == int:
        return not some and t != i
    if lam(t):
        return _guard(t[0], i + 1, some, inner, d + 1)
    if spine(t)[0] == i:
        if inner or _sealed(t, i):
            return True
        a = t
        while app(a) and a[0] == i:
            a = a[1]
        if lam(a) or spine(a)[0] == i or a == d:
            return True
    test = any if some else all
    return test(_guard(v, i, some, inner, d) for v in t)


def _obstruction(body, d, rigid):
    # The input m is the only free variable at the top level, at depth d here.
    if (spine(body)[0] == 0 or _guard(body, 0, False, False, d)
            or (rigid and _guard(body, 0, True, False, d))):
        return True
    if lam(body):
        q = body[0]
        if lam(q) or spine(q)[0] == 0 or _guard(q, 0, False, True, d + 1):
            return True
        if rigid and (_count(q, 0) != 1 or _guard(q, 0, True, True, d + 1)):
            return True
    if app(body) and body[0] == d:
        return ((app(body[1]) and spine(body[1])[0] == 0)
                or (lam(body[1]) and spine(body[1][0])[0] == 0))
    return False


def _stable(row, target):
    """Every specified cell of target agrees with row^j for every j >= 3."""
    n = len(row)
    for start, end in enumerate(target):
        if end == n:
            continue
        p = start
        for _ in range(3):
            if p == n:
                return False
            p = row[p]
        if p != end or row[end] != end:
            return False
    return True


def _tables(n):
    # 0 is the numerical grade, 1 the desired guard. n means unspecified.
    if n == 3:
        rows = list(product(range(n + 1), repeat=n))
        for g, a in product(rows, repeat=2):
            for x, y in product((1, 2, n), repeat=2):
                table = ((0, x, y), g, a)
                if ((x == n or _stable(g, table[x]))
                        and (y == n or _stable(a, table[y]))):
                    yield table
    elif n == 4:
        # A larger vocabulary but a narrower class of idempotent rows.
        first = tuple(range(n))
        rows = [r for r in product(first, repeat=n) if all(r[x] == x for x in r)]
        swap = 0, 1, 3, 2
        flip = {r: tuple(swap[r[j]] for j in swap) for r in rows}
        for g, a, b in product(rows, repeat=3):
            if (g, a, b) <= (flip[g], flip[b], flip[a]):
                yield first, g, a, b


@cache
def _pack(n):
    """A bit at offset i records a judgment in table i."""
    tables = list(_tables(n))
    mask = [[[0] * (n + 1) for _ in range(n)] for _ in range(n)]
    for k, table in enumerate(tables):
        bit = 1 << k
        for i, row in enumerate(table):
            for j, u in enumerate(row):
                mask[i][j][u] |= bit
    all_bits = (1 << len(tables)) - 1
    # Guard the inverse image of 1 along arbitrarily many N-actions.
    need = [0, all_bits] + [0] * (n - 2)
    for _ in range(n):
        for i in range(1, n):
            for j in range(1, n):
                need[i] |= mask[0][i][j] & need[j]
    return mask, all_bits, need, tables



def _search(f, n, rigid, fuel):
    mask, all_bits, need, tables = _pack(n)
    unit = [[all_bits if i == j else 0 for j in range(n)] for i in range(n)]
    empty = [0] * n

    @cache
    def kind(t, env, k):
        d = len(env)
        if type(t) == int:
            return unit[0 if t == d else env[t]]
        out = empty.copy()
        if lam(t):
            body = t[0]
            guarded = _obstruction(body, d + 1, rigid)
            for i in range(1, n):
                out[i] = all_bits if guarded else all_bits ^ need[i]
            for j in range(n):
                if not any(out):
                    break
                v = kind(body, (j,) + env, k)
                if n == 4 and not any(v):
                    return empty
                for i in range(1, n):
                    if out[i]:
                        m = mask[i][j]
                        matches = m[n]
                        for r in range(n):
                            matches |= m[r] & v[r]
                        out[i] &= matches
            return out
        a, b = t
        if k and lam(a):
            contracted = replace(a[0], b)
            if small(contracted, 192):
                out = kind(contracted, env, k - 1).copy()
        left = kind(a, env, k)
        if any(left):
            right = kind(b, env, k)
            for i, u in enumerate(left):
                if u:
                    for j, v in enumerate(right):
                        if (pair := u & v):
                            m = mask[i][j]
                            for r in range(n):
                                out[r] |= pair & m[r]
        if k and app(a) and lam(a[1]) and (num := kind(a[0], env, k)[0]):
            # A literal step need not itself have a grade. Its body can
            # send the seed to a stable grade within three calls.
            step = [kind(a[1][0], (j,) + env, k - 1) for j in range(n)]
            y = kind(b, env, k - 1)
            for _ in range(3):
                new = empty.copy()
                for j, v in enumerate(y):
                    if v:
                        for r in range(n):
                            new[r] |= v & step[j][r]
                y = new
                for j in range(n):
                    out[j] |= y[j] & step[j][j] & num
        return out

    try:
        accept = kind((f, 0), (), fuel)[1]
        if accept:
            table = tables[(accept & -accept).bit_length() - 1]
            return 'guard' + ''.join(str(v) for row in table for v in row)
    finally:
        kind.cache_clear()


def prove(f, sizes=(3, 4), fuel=2):
    """A label certifies absence of positive Church output for inputs >= 3."""
    if open_term(f) or fuel < 0:
        raise ValueError('expected closed program and nonnegative search fuel')
    try:
        rigid = _nonerasing(f)
        for n in sizes:
            if label := _search(f, n, rigid, fuel):
                return label
    except RecursionError:
        pass
