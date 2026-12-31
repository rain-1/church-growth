"""Odd-input descent in the permutation of Cascade, report 637.

The finite verifier forgets power counts only where an orbit has been
proved periodic by the first mandatory steps. Zero means ordinary data,
other states are the odd V levels. No whole-program verdict.
"""
from functools import cache
from itertools import count

import blc
from mixed632 import SOURCE
from ranges import program


def triangle(n, minimum=None):
    """Infer the bounded Y,V products by structural recursion, not a phase guess."""
    assert n >= 3 and n % 2
    minimum = n if minimum is None else minimum
    # Letter (row, height) means a bare block or an eligible power on
    # the right. Outputs of a bare left call are always powers or N.
    N, U = ('Y', 0), ('V', 0)
    seen_periods = set()

    def iterate(x, y, limit, parity):
        path, pos = [], {}
        while y not in pos:
            if len(path) >= limit:
                raise ValueError(f"unverified orbit on {x}, {y}")
            pos[y] = len(path)
            path.append(y)
            y = mul(x, y)
        start = pos[y]
        period = len(path)-start
        assert period in (1, 2)
        seen_periods.add((start, period))
        return path[start+(parity-start) % period]

    @cache
    def mul(x, y):
        a, i = x
        b, j = y
        assert 0 < i < 2*n and 0 <= j < 2*n
        assert a == "Y" or (a == "V" and i % 2 == 0)  # No P results.
        parent = (a, i-1)
        if y == N:
            return parent
        if y == U:
            # Only literal U. (A a) U = Y_(2n) a.
            return via_q(parent, ('Y', 2*n-1))
        return via_q(y, parent)

    def via_q(y, parent):
        # Q(y) parent from 632. The count inside Q(Y_even) is at
        # least 2n. We need that stronger estimate for the Y1 orbit.
        b, j = y
        if y == N:
            return parent
        if y == U:
            raise ValueError("outside the bounded triangle")
        if (b == 'Y' and j % 2) or (b == 'V' and not j % 2):
            return parent
        if y == ('V', 1):
            return iterate(('Y', 2*n-1), parent, minimum, 1)
        return iterate((b, j-1), parent, minimum*(2 if b == 'Y' else 1), 1)

    checks = 0
    for i in range(3, 2*n, 2):
        for j in range(2, 2*n, 2):
            assert mul(('Y', i), ('Y', j)) == N
            assert mul(('V', j), ('Y', i-1)) == N
            checks += 2
        for d in range(1, 2*n, 2):
            assert mul(('Y', i), ('V', d)) == N
            assert mul(('V', i-1), ('V', d)) == N
            checks += 2
    for e in range(2, 2*n, 2):
        # R(V_e) and R([V_e]_p) with p odd.
        x = ('V', e)
        assert mul(x, mul(x, U)) == N
        assert iterate(x, U, 2*minimum, 0) == N
        checks += 2
    return checks, max(i+p for i, p in seen_periods)


def guards(n):
    """Infer a prefix of W layers using closed sets of possible answers.

    State 0 means an ordinary product result. State d is a power of
    V_d for odd d. This intentionally allows every permitted final step.
    """
    assert n >= 3 and n % 2

    @cache
    def from_q(k, d):
        # Q(x) O_d at level <= k. A numeral leaves d, a long power
        # consumes d, a bare result has a parent of level < k.
        outcomes = {0, d}
        if d > 1 and k:
            outcomes.update(even_power(k-1, d-1))
        return frozenset(outcomes)

    def even_power(k, e):
        # V_e^p x. Until the first odd V output we stay ordinary.
        # If such an output occurs before the last step, we enter
        # N <-> O_(e-1). Otherwise just bound the last application.
        return from_q(k, e-1)

    for k in count():
        # Assuming closure through k, W_(k+1) maps every ordinary
        # result at that level back there. Test its double call on U.
        # Q(W_k) is itself a product at level k-1 (M at the bottom).
        # A first ordinary step in V_e^p W_k also stays at that level.
        lower = max(0, k-1)
        first = from_q(lower, 2*n-1)
        second = {0}
        for d in first:
            if d >= 3:
                second.update(even_power(lower, d-1))
        yield k+1, first, frozenset(second)
        if 1 in second:
            return


def check():
    assert blc.encode(SOURCE) == program(37, 17237989)
    products = 0
    for n in range(3, 102, 2):
        checks, longest = triangle(n)
        assert longest == 2*n-1
        products += checks
        rows = list(guards(n))
        for j, first, second in rows:
            assert max(first) == 2*n-1 and max(second) == 2*n-3
            assert min(first-{0}) >= 2*n-1-2*max(0, j-2)
            assert min(second-{0}) >= 2*n-3-4*max(0, j-2)
        assert rows[-1][0] == (n+3)//2 and 1 in rows[-1][2]
    print("17237989: odd triangle products", products,
          "through n=101, guards stop at (n+3)/2.")
    print("Finite iterates on M through that level normalize. Full source open.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
