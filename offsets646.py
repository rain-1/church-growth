"""Two exceptional diagonals in 37.17237989, reports 646 and 646b."""
from functools import cache
from itertools import combinations

import blc
from mixed632 import SOURCE
from ranges import program


def pure(k, l, b, *, first_budget=None):
    """Output E index of H_k E_l. Zero is numerical.

    b is the bare E1 countdown budget. At l=1 only, give the actual
    first_budget if the operand is powered.
    """
    if k < 0 or l < 0 or b < 3 or not b % 2:
        raise ValueError("invalid heights or budget")
    if first_budget is not None and (l != 1 or first_budget <= b+2
                                     or not first_budget % 2):
        raise ValueError("only a longer odd E1 budget may be supplied")
    if not l:
        return k
    if not k:
        return l-1
    if l == 1:
        return max(0, k-(first_budget or b))
    return l-1 if k-l in (b, -b-1) else 0


def abstract_products(b, g, gp, count=3):
    """Direct applications in two families. Each cell uses smaller calls.

    Families 0=Y and 1=L. A right S0 switches to H_g if bare and
    H_gp if powered. The bare E1 and its powers have distinct budgets.
    Ordinary odd loops use count. N is separate from L's bottom S0.
    """
    if (b < 3 or not b % 2 or min(g, gp) <= 4*b+10 or
            (g != gp and abs(g-gp) <= 2*b+2) or count < 3 or not count % 2):
        raise ValueError("invalid abstract parameters")
    N = (-1, 0, False)

    def state(i, k, powered):
        return N if (i, k) == (0, 0) else (i, k, powered)

    @cache
    def cell(i, k, y):
        j, l, powered = y
        if y == N:
            return state(i, k, True)
        if l == 0:
            return cell(0, gp if powered else g, state(i, k, False))
        x = state(i, k, False)
        steps = (b+4 if powered else b) if (j, l) == (0, 1) else count
        for step in range(steps):
            if x == N:
                return state(j, l-1, True) if step % 2 == 0 else N
            x = cell(j, l-1, x)
        return x

    def query(i, k, j, l, powered=False):
        """Encode N as 0, positive E by index, S_l by -l-1."""
        if min(k, l) < 0 or i not in (0, 1) or j not in (0, 1):
            raise ValueError("invalid family or height")
        a, t, _ = cell(i, k, state(j, l, powered))
        return 0 if a < 0 else t if a == 0 else -t-1

    return query


def _odd(n):
    if n < 11 or not n % 2:
        raise ValueError("odd n >= 11 required")


def _power(n, p):
    if p < n:
        return False
    while p % n == 0:
        p //= n
    return p == 1


def sample(n, p, heights):
    """W2^[2p] M given successive lap heights, or None if insufficient."""
    _odd(n)
    if not _power(n, p):
        raise ValueError("count must be a positive power of n")
    prev = finish = 0
    for a in heights:
        if not _power(n, a) or a < n**3 or a <= prev:
            raise ValueError("invalid lap height")
        prev = a
        start = finish
        finish += (a+5)//2
        if a > p:
            assert start+3 <= 2*p < finish
            height = finish-2*p
            assert 4 <= height and (n-4)*a <= n*2*height and 10*height < 6*a
            return height
    return None


def possible_losses(n, base):
    """Pairs of losses not yet ruled out for the bare case of 641."""
    _odd(n)
    if base < 0:
        raise ValueError("negative base")
    cap = max(0, base-2)
    return [(u, n-3-u) for u in range(max(0, n-3-cap), min(cap, n-3)+1)]


def certified_levels(n):
    """Last W index proved for arbitrary finite iteration from M."""
    _odd(n)
    return (n+7)//2


def check_tables():
    pure_cells = mixed = 0
    for b in range(3, 22, 2):
        g = 4*b+12
        for gp in (g, 2*g):
            for count in (3, 7):
                product = abstract_products(b, g, gp, count)
                for k in range(65):
                    for l in range(65):
                        for p in (False, True):
                            q = b+4 if l == 1 and p else None
                            assert product(0, k, 0, l, p) == pure(k, l, b, first_budget=q)
                            pure_cells += 1
                    # F_(b+k) S_k on the lower exceptional diagonal.
                    assert product(1, k+b, 1, k) == (-k if k else -b)
                    assert product(1, k+b+1, 1, k) == 0
                    assert product(1, k+b+1, 1, k, True) == 0
                    mixed += 3
                    for i in range(1, 12):
                        assert product(0, i, 1, b+i+2+k) == 0
                        mixed += 1
    return pure_cells, mixed


def check_samples():
    checks = 0
    for n in range(11, 42, 2):
        j = certified_levels(n)
        assert not possible_losses(n, j-4)
        assert possible_losses(n, j-3) == [((n-3)//2,)*2]
        for exps in combinations(range(3, 11), 4):
            heights = [n**i for i in (*exps, 13)]
            indices = [sample(n, n**i, heights) for i in range(1, 13)]
            for x, y in combinations(indices, 2):
                for i in range(1, 14):
                    assert abs(x-y) not in (n**i, n**i+1)
                    checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    assert blc.encode(SOURCE) == program(37, 17237989)
    print("17237989: pure, mixed cells", check_tables(), "spacing checks", check_samples())
    print("Odd n >= 11: all finite iterates from M through W_((n+7)/2).")
    print("No whole-source verdict.")
