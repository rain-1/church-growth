"""A three-step tower orbit and an even height table. See report 598."""
import blc
from atlas import numeral
from blocks_bound import named
from ranges import program
from shortlist35 import literal, nf

P = named(r"\m.D (m (\a.a m (\b.b a)))")
Q = named(r"\m.(\a.a (m a)) (\a.a m (\b.b a))")


def height(i, j):
    """Height of a product, even counts >= max(i,j) and at least two."""
    if min(i, j) < 0:
        raise ValueError("negative height")
    if i == 0:
        return j
    if j == 0 or i == 1:
        return 0
    return i-1 if j == 1 or (i+j) % 2 else 0


def outcome(t, n):
    if n < 0:
        raise ValueError("negative input")
    if t not in (P, Q):
        return None
    if n < 2 or not n % 2:
        return "miss"
    if n % 3 == 0:
        return "diverge" if t == P else "miss"
    return "numeral" if t == Q or n % 3 == 1 else "miss"


def check():
    for t, b, r in [(P, 36, 7203459), (Q, 37, 13850570)]:
        assert blc.encode(t) == program(b, r)
        for n in range(2):
            assert literal(nf((t, numeral(n)))) is None
        print(b, r, [outcome(t, n) for n in range(2, 8)])
    # Build the multiplication table from smaller sorted pairs. All three
    # choices at each cell must agree, including products of unequal towers.
    limit = 48
    table = {}
    for d in range(limit+1):
        for i, j in ([(d, r) for r in range(d)] + [(r, d) for r in range(d+1)]):
            for count in (limit, limit+2, 2*limit):
                v = j
                if i:
                    for _ in range(count):
                        v = table[v, i-1]
                assert v == height(i, j)
            table[i, j] = v
    for n in range(2, limit//2+1, 2):
        v = 2*n-2
        for h in (n-2, n-1):
            for _ in range(2*n-1):
                v = table[v, h]
        assert v == n-1
    print(len(table), "height cells verified at three multiplicities")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("replay needs assertions")
    check()
