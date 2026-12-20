"""Induct on the orbit tables of reversal stacks. See note 107."""

from functools import cache

from arithmetic import KM, I, M, R, Z, it
from proof37 import homogeneous
from symbolic import app, lam

# E = a large numeral. The other states are large powers of X_(i-1),
# X_(i-2) and X_1 respectively, relative to the current level i.
E, PREV, TWO, ONE = range(4)


class Unknown(Exception):
    pass


def back(state):
    if state == PREV:
        return TWO
    if state in (E, ONE):
        return state
    raise Unknown


def advance(prev, older, q, state):
    if state == E:
        return PREV
    if state == ONE:
        return E
    if state == PREV:
        return back(prev[(q - 1) % len(prev)])
    # X_i X_(i-2)^q = X_(i-2)^(q-2) (X_(i-2) (X_1^n)).
    out = older[(q - 2) % len(older)]
    if out in (E, ONE):
        return out
    raise Unknown


@cache
def orbits(q):
    # q represents the exponent of every large power, modulo 12 (even)
    # or 2 (odd). At i=2 the state PREV means level one.
    rows = [(), (E,), (E, PREV)]
    for i in range(3, 19):
        row = [E]
        while True:
            x = advance(rows[-1], rows[-2], q, row[-1])
            if i == 3 and x == TWO:
                x = ONE
            if x == E:
                break
            if x in row:
                raise Unknown
            row.append(x)
        if (2 if q == 1 else 12) % len(row):
            raise Unknown
        rows.append(tuple(row))
    # The recurrence uses two preceding rows. Equality of a pair propagates.
    if rows[5:7] != rows[17:19]:
        raise Unknown
    return rows


def power_on_number(rows, q, i, p, r):
    # X_i^p C_r, p and r at least six. Only the residues are stored.
    row = rows[i]
    if r == q:
        return row[p % len(row)]
    x = back(rows[i - 1][(r - 1) % len(rows[i - 1])])
    for spent in range(2, 6):
        if x == E:
            return row[(p - spent) % len(row)]
        x = advance(rows[i - 1], rows[i - 2], q, x)
    raise Unknown


def tail(start, args, n):
    # n denotes the input residue mod 12. Actual inputs are >= 16.
    q = 1 if n % 2 else 4 if n % 3 else 0
    rows = orbits(q)
    level = 24 + n - 1
    p = n if start == M else q
    for t in args:
        if level is None:
            if not homogeneous(t):
                raise Unknown
            continue
        if level == 1:
            if not homogeneous(t):
                raise Unknown
            level = None
            continue
        i = 5 + (level - 5) % 12
        if t == Z or t == I:
            row = rows[i]
            x = row[(p - (3 if t == Z else 2)) % len(row)]
        elif t == KM:
            x = power_on_number(rows, q, i, p - 1, n)
        elif homogeneous(t):
            x = power_on_number(rows, q, i, p, n if t == M else q)
        else:
            raise Unknown
        if x == E:
            level = None
        elif x == ONE:
            level = 1
        else:
            level -= x
        p = q
    return level is None


def decide(f):
    if not lam(f):
        return False
    b = f[0]
    args = []
    while app(b) and b[0] != it(R, M):
        args.append(b[1])
        b = b[0]
    if not app(b) or not homogeneous(b[1]) or len(args) > 4:
        return False
    try:
        return all(tail(b[1], args[::-1], n) for n in range(12))
    except Unknown:
        return False
