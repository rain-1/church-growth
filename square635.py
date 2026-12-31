"""Even-input power transitions in 13772261. Internal lemma only, report 635."""
from ranges import program
from blocks_bound import named
import blc


def product(i, j, p):
    """Height of X_i [X_j]_p. j=0 means a numeral instead."""
    assert i >= 1 and j >= 0 and p >= 4 and p % 2 == 0
    if not j:
        return i-1
    if i == 1 or j == 1:
        return 0
    if i == 2:
        return j-1
    if j == 2:
        return i-1-p if p < i-1 else (i-1) % 2
    return j-1 if (i-j)%2 == 0 else 0


def countdown(i, q, r):
    """Height of U [Y_i]_q given the index r of [Y_i]_q M."""
    assert i >= 2 and q >= 4 and q % 2 == r % 2 == 0 and r >= 4+q+i
    return i-1 if i >= 3 else r-q-1


def check():
    t = named(r"\m.m D (\a\b.b (b m a))")
    assert blc.encode(t) == program(37, 13772261)
    count = 0
    for i in range(1, 25):
        for j in range(1, 25):
            for p in range(4, 26, 2):
                # Unfold X_i [X_j]_p, then use the proposed transition for
                # each smaller product. Track a sufficient lower bound on
                # the count when the next right height is two.
                h = i-1
                q = p+4+j
                q += q%2
                for _ in range(p):
                    h = product(j, h, q)
                    q = 2*(i+j+p+4)
                assert h == product(i, j, p)
                count += 1
    print("13772261 even data:", count, "finite power checks. Full source open.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
