"""Parity of the moving base. See report 664.

Counts are powers of the base. We distinguish one from a large count,
and for the latter we need only the parity of the base.
"""
import blc

RIVAL = "010001100110100000010111010110"
T = ((((1, 0), 1),),)
DUP = ((0, 0),)
BAD = tuple((DUP, ((body,),)) for body in (((0, (1, 0)), 1), ((1, (0, 0)), 1)))


def classify(t):
    if t == (((0, (0, 0)),), T):
        return "crossing"
    if t in BAD:
        return "excluded"


def single(i, j, odd):
    """Proposed tag for X_i acting once on X_j to any allowed power."""
    e = j > 0 and j % 2 == 0
    if i == 0:
        return j
    if i == 1:
        if e:
            return j - 1 if j % 4 == 0 or (odd and j >= 8) else 1
        return 2 if odd and j == 5 else 0
    if odd and i >= 7:
        return 0 if i % 2 else i - 1
    return ((i-1, 1), (2, 0), (1, i-1 if i > 2 else 0), (0, 2))[i % 4][e]


def many(i, j, odd):
    d = lambda k: single(i, k, odd)
    for _ in range(4):
        j = d(j)
    if d(d(j)) != j:
        raise ValueError("unexpected period")
    return d(j) if odd else j


def check(limit=96):
    """Replay the defining recurrence, including the exception at five."""
    assert blc.encode((((0, (0, 0)),), T)) == RIVAL
    for odd in (False, True):
        for j in range(limit+1):
            t = many(j, 0, odd)
            resets = []
            for i in range(1, limit+1):
                assert t == single(i, j, odd), (i, j, odd, t)
                if not t:
                    resets.append(i)
                if i >= 6:
                    assert any(i-5 <= k <= i-2 for k in resets)
                t = many(t, i, odd)
        for n in range(10 + odd, limit+1, 2):
            # X_n T = X_n X_1 ... X_(n-1)
            t = single(n, 1, odd)
            for i in range(2, n):
                t = many(t, i, odd)
            assert many(t, n, odd) == (n if odd else 0)
            if odd:
                assert t == single(n, 0, odd) == 0
            # Final tail after n passes of F. No final call on X_n.
            t = n if odd else 0
            for i in range(1, n):
                t = many(t, i, odd)
            assert t == (0 if odd else n-1 if n % 4 == 0 else 1)


if __name__ == "__main__":
    check()
    print("Both parities, recurrence and reset windows through level 96 passed")
