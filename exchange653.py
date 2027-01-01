"""Pointwise unshared BLC sizes, report 653. Full beta, no eta.

Run directly for the finite moving-height checks behind the inequalities.
The comparisons are theorems in the note, not inferences from samples.
"""
from functools import lru_cache

import blc
from exchange29 import P, Q
from reversal_table import Reversals, moving, pack, require


I = "00010110000110000101101101010"
L = "00010110000101101000011011010"
D = "00010101100000010110110101010"
H = "01000110100000010101101101010"
PROBE = "00011001011000000111001101010"
ORDER = (Q, D, H, L, P, I)  # increasing pointwise on the entire tail n >= 24


def right_clock(t):
    """Recognize lambda m. Q(m) (lambda x. x (lambda y. y x y)) m."""
    from diagonals import D as duplicate, tree_clock

    if not isinstance(t, tuple) or len(t) != 1:
        return None
    outer = t[0]
    if not isinstance(outer, tuple) or len(outer) != 2 or outer[1] != 0:
        return None
    inner = outer[0]
    step = blc.parse(I)[0][0][1]
    if not isinstance(inner, tuple) or len(inner) != 2 or inner[1] != step:
        return None
    # Reuse the application-tree checker of report 42; only the clock is shared.
    body = ((inner[0], 1), 0), 0
    return tree_clock((duplicate, ((body,),)))


def compare_right(left, right):
    """Eventual sign of the pointwise size difference, or None off family."""
    a, b = right_clock(left), right_clock(right)
    if a is not None and b is not None:
        return a.compare(b)
    return None


def check_sources():
    b = ((0, 1), 0)
    r = (((0, 1),),)
    x = ((0, r), 0)
    for bits, tree in (
        (P, (((0, x), 0),)),
        (Q, (((x, 0), 0),)),
        (I, (((0, ((0, (b,)),)), 0),)),
        (L, (((0, (((0, 0), ((0, 1),)),)), 0),)),
        (D, ((((0, ((b,),)), 0), 0),)),
        (H, (((0, 0),), (((b, 0),),))),
        (PROBE, ((0, ((0, (((1, (0, 0)),),)), 0)),)),
    ):
        require(len(bits) == 29 and blc.parse(bits) == tree)


def audit(n):
    """Prove return times for the progression n + 12t, 24 <= n < 36."""
    require(24 <= n < 36)
    table = Reversals(pack(n), stride=6 if n == 32 else 3)

    def returns(i, end):
        m = table.X(0)
        op = table.X(moving(i))
        times = []
        for j in range(1, end + 1):
            m = table.predict(op, m)
            if m[0] == 0:
                times.append(j)
        return tuple(times)

    try:
        # We use five pairs for P and one pair for Q, after the first return.
        p = returns(n, 22)
        q = returns(n - 1, 7)
        period = (3, 2, 4, 2, 2, 2)[n % 6]
        require(p == tuple(range(period, 23, period)))
        require(q[0] == (3, 2, 5, 2, 3, 2)[n % 6])
        require(len(p) >= 5 and p[4] + 2 <= 22 and q[0] + 2 <= 7)
        return p, q, table.verify()
    finally:
        table.clear()


def right_counts(n, levels, cap):
    """Return p_0 through p_levels of the right-rank program, clipped at cap.

    Level count is independent of seed n. Every call within a counted
    loop increases a positive count by at least one, up to saturation.
    """
    if n < 2 or levels < 0 or cap < 1:
        raise ValueError("need n >= 2, levels >= 0 and positive cap")
    p = [min(n, cap)]

    def power(base, exponent):
        # Bases here are at least two whenever the cap has not been reached.
        return cap if exponent >= cap.bit_length() else min(cap, base**exponent)

    def repeat(a, b, count, y):
        for _ in range(count):
            if y == cap:
                break
            y = step(a, b, y)
        return y

    @lru_cache(None)
    def step(a, b, y):
        if b == 0:
            if a == 1:
                return power(y, power(n, y))
            return repeat(a - 1, 0, min(cap, p[a - 1] * y), y)
        times = repeat(b, a - 1, y, p[a - 1])
        if a == 1:
            return min(cap, y * times)
        return repeat(a - 1, b, times, y)

    for i in range(1, levels + 1):
        if p[-1] == cap or i == 1:
            p.append(p[-1])
        else:
            p.append(repeat(i - 1, i, p[-1], 1))
    return tuple(p)


def right_low_bits(n, bits, levels=None):
    """Exact NF size modulo 2**bits for I at n (or any iterate count)."""
    if levels is None:
        levels = n
    counts = right_counts(n, levels, bits)
    size = 5 * n + 6
    modulus = 1 << bits
    for p in counts[1:]:
        size = ((size + 6) * (1 << p) - size - 2) % modulus
    return size % modulus


def probe_size(n):
    """Exact unshared BLC size of the double-self-application probe."""
    if n < 1:
        raise ValueError("positive input required")

    def double(w, k):
        return ((w + 2) << k) - 2

    # a[d] counts the neutral at depth d under the outer fresh variable.
    a = [double(d + 2, n) for d in range(n + 1)]
    for _ in range(n - 1):
        a = [double(4 + n * (4 + a[d] + a[d + 1]), n - 1)
             for d in range(len(a) - 1)]
    return 6 + n * (2 + a[1])


if __name__ == "__main__":
    check_sources()
    print("base, P returns through 22, Q through 7, induction rows")
    for base in range(24, 36):
        print(base, *audit(base))
    print("I, unshared size mod 2**16")
    print([right_low_bits(n, 16) for n in range(2, 13)])
