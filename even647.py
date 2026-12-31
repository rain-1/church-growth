"""Narrow-band proof dependencies for the even tail of 37.13772261.

See report 647 for the underlying high-power lemmas, hand proofs and
growth estimate. Positive integers tag Q_i, zero a numeral, negative
integers a high ordinary power by parity.
"""
import blc
from square644 import SOURCE, source

N, O, E = 0, -1, -2


def verdict(bits, n):
    if bits != SOURCE or n < 10 or n % 2:
        return "unknown"
    if n % 3 == 2:
        return "no-full-644b"
    return "numerical-647"


def parity(i):
    return O if i % 2 else E


def column(r, i):
    """Exceptional Q2 column, report 647."""
    assert 3 <= i <= 7 and r in (0, 1)
    if r or i == 3:
        return N
    return 1 if i == 5 else E


def band(r, i, j):
    assert i >= 3 and j >= 3 and -4 <= i-j <= 5 and r in (0, 1)
    if i == 3 and r:
        return j-1
    return N if (i-j) % 2 else j-1


def cell(r, i, j):
    """Unfold W_i Q_j through the first numeral. Only lower sums allowed."""
    want = band(r, i, j)
    y = i-1
    path = [y]
    while y != N:
        assert len(path) <= 8
        if y >= 3:
            assert j+y < i+j
            y = band(r, j, y)
        elif y == 2:
            y = column(r, j)
        elif y == 1:
            assert r == 0 and j == 5
            y = O
        else:
            assert r == 0 and 3 <= j <= 7
            y = N if parity(j) == y else parity(y-1)
        path.append(y)
    # All stored counts are even, at least w. From N, W_j alternates.
    result = j-1 if (len(path)-1) % 2 else N
    assert result == want, (r, i, j, path)
    return path


def lower_zero():
    """Exceptional rows for n divisible by six, using proven B_i values."""
    # U^p from B_i=E stays high even, from B_i=N gives high odd.
    B = {2: E, 3: N, 4: N, 5: E}
    two_on_q = {1: E, 2: 1}
    for j in range(3, 7):
        y = B[j-1] or O
        k = 1
        while y != N:
            assert k < 4
            y = N if parity(j) == y else parity(y-1)
            k += 1
        two_on_q[j] = j-1 if k % 2 else N
    assert list(two_on_q.values()) == [E, 1, 2, 3, 0, 0]
    for i in range(3, 8):
        y = i-1
        k = 0
        while y != N:
            assert k < 6
            y = N if y == E else two_on_q[y]
            k += 1
        assert (N, 1, E)[-k % 3] == column(0, i)


def adjacent(r, k):
    """Check the adjacency induction at one index, using the previous law."""
    def law(d):
        if d <= 2:
            return N
        if d <= 4:
            return column(r, 4)
        return d-2 if d % 2 else d-3

    assert k >= 3
    i = k if k % 2 else k-1
    y = law(k-1)
    if y == E:
        assert i in (3, 5) and r == 0
        # W3 and W5 send E to O to N.
    elif y:
        assert band(r, i, y) == y-1
        if y == 3:
            assert i in (5, 7)
            if column(r, i):
                assert r == 0
                # The third step gives O from Q1 at five or E at seven.
                assert column(r, i) == (1 if i == 5 else E)
        else:
            assert band(r, i, y-1) == N
    # After 0, 2 or 4 steps, the remaining w-1 minus that count is odd.
    actual = column(r, i+1) if i == 3 else band(r, i+1, i-1)
    assert actual == law(k)
    return actual


def finish(r, w):
    """The final calls, using only the verified band."""
    assert w >= 22 and w % 2 == 0
    j = w-1
    assert adjacent(r, j-2) == j-4
    assert band(r, j-2, j-4) == j-5
    assert band(r, j-2, j-5) == N
    assert band(r, j-3, j-2) == N
    assert band(r, j, j-4) == j-5
    assert band(r, j, j-5) == N
    assert band(r, j, j) == j-1
    assert band(r, j, j-1) == N


def check():
    assert blc.parse(SOURCE) == source()
    lower_zero()
    cells = 0
    for r in (0, 1):
        for i in range(3, 23):
            for j in range(max(3, i-5), i+5):
                cell(r, i, j)
                cells += 1
        for k in range(3, 23):
            adjacent(r, k)
        for n in range(10, 101, 2):
            if n % 3 == r:
                finish(r, n**(n+1))
    print("13772261:", cells, "band cells, 40 adjacent products")
    print("n >= 10, residues 0 and 4 mod 6: numerical after three squares")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
