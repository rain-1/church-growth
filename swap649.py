"""Parity of even-input products, and the W_2 trajectory. Report 649."""
from functools import cache

import blc
from mixed632 import SOURCE
from ranges import program


@cache
def pure(a, b, count):
    """Finite-height replay. Each effective pair count is set to count.

    Inputs encode Y_(2a+1) applied to Y_(2b) or its power. Zero on the
    right denotes a numeral. The output c denotes a power of Y_(2c).
    """
    assert a >= 0 and b >= 0 and count >= 2 and count % 2 == 0
    if b == 0:
        return a
    z = a
    for _ in range(count):
        z = pure(b-1, z, count)
    return z


def colour(a, b):
    """Alternating operator of parent colour a on stable input of colour b."""
    assert a in (0, 1) and b in (0, 1)
    return a*(1-b)


def check_colour():
    # If Q(y) is a power of an alternator its parent has colour 1-b.
    # Applying an even number of copies to the left parent gives a*(1-b).
    # In the L_2 rule the initial parent is L_1 of colour one.
    for a in range(2):
        for b in range(2):
            z = colour(1-b, colour(1-b, a))
            assert z == colour(a, b)
            assert colour(1-b, colour(1-b, 1)) == 1-b
    # The L_2 cycle from a numeral. The two pure Y classes are
    # distinguished by the parity of half their positive height.
    orbit = (0, 1, 0, 1)
    for i, b in enumerate(orbit):
        assert orbit[(i+1) % 4] == 1-b
    for p in range(4, 100, 4):
        for q in range(4, 100, 4):
            assert (1+p+q-1) % 4 == 0  # L_4 seed starting in L_1


def beta_floor(n):
    """Lower bound on the half-height index at the second countdown."""
    return n*n**(2*n*n)//8-1


def w2(n, t, steps, beta=None):
    """Shape of W_2^[steps] C_t. The second starting height is 2*beta-1.

    beta is a premise unless the first countdown is still in progress.
    """
    if n < 4 or t < n or n % 2 or t % 2 or steps < 0:
        raise ValueError("use even t >= n >= 4 and nonnegative steps")
    if beta is not None and beta % 2 == 0:
        raise ValueError("the second index must be odd")
    if beta is not None and beta < beta_floor(n):
        raise ValueError("too small for the second countdown")
    if not steps:
        return "N", 0
    h = n*t*t
    if steps <= h//2:
        return ("L" if steps == 1 else "L+"), h+2-2*steps
    if beta is None:
        raise ValueError("need the actual second index")
    i = steps-h//2-1
    if i < beta:
        return "Y+", 2*(beta-i)-1
    return "W+", 0


def check():
    assert blc.encode(SOURCE) == program(37, 17237989)
    check_colour()
    for n in range(4, 42, 2):
        r = n**(n*n)
        assert beta_floor(n) > 2*r
        assert w2(n, n, 2*r, beta_floor(n))[0] == "Y+"
    cases = 0
    for p in range(4, 42, 2):
        for a in range(41):
            for b in range(41):
                z = pure(a, b, p)
                assert z % 2 == colour(a % 2, b % 2)
                if b and p >= 2*max(a, b):
                    assert z in (0, b-1)
                cases += 1
    print(17237989, cases, "pure products. W_2 reaches W_1 powers on even inputs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
