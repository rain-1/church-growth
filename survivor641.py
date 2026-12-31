"""Shape laws for 17237989, report 641. No whole-source verdict."""
from functools import cache

import blc
from mixed632 import SOURCE
from ranges import program


def w1(n, h):
    """W_1 applied to Y_h or a long power. Zero for N, positive for Y powers."""
    if n < 3 or h < 1:
        raise ValueError("use n >= 3 and h >= 1")
    if h == 3:
        return 1
    return max(0, h-2) if (n-h) % 2 else 0


def pure_orbit(n, h, count):
    """Final Y height, with 0 for N and None for a bare, new Y tower."""
    if n < 3 or min(h, count) < 0:
        raise ValueError("invalid orbit")
    if not count:
        return h
    if h:
        if n % 2 == h % 2:
            steps = 2 if h == 3 else 1
        else:
            steps = (h+1)//2
        if count < steps:
            return h-2*count
        count -= steps
    return None if count % 2 else 0


def budget(n):
    """Conservative lower bound for the generated probe counts in 641."""
    if n < 3:
        raise ValueError("use n >= 3")
    return 2*n**(n*n)+n


def finite_y(n):
    """Unfold the near-diagonal strip for Y_(2k+1) Y_(2l)."""
    assert n >= 3 and n % 2
    floor = budget(n)

    @cache
    def cell(k, l):
        if not l:
            return k
        if not k:
            return l-1
        assert -floor <= k-l < floor
        if l == 1:
            assert k <= floor
            return 0
        # The first of an odd number of calls, then pairs on N.
        assert -floor <= (l-1)-k < floor
        assert cell(l-1, k) == 0
        return 0

    return cell


def short_probe(n, e, hit):
    """Given a proved hit (step, index), return 0 for N, d for O_d.

    Before the final copy of V_e, any O index is good. A hit *at*
    the final copy does not license this reset. None means unknown.
    """
    if n < 5 or not n % 2 or not (2 <= e <= 2*n-2 and e % 2 == 0):
        raise ValueError("invalid probe")
    if hit is None:
        return None
    t, b = hit
    if t < 0 or b < 0 or b >= e or (b and (not b % 2 or not t)):
        raise ValueError("invalid hit")
    if t >= n and t >= budget(n):
        return None
    return e-1 if bool(t % 2) == bool(b) else 0


def two_probes(n, first, second):
    """Return 'safe', an allowed V index, or None for insufficient evidence.

    Inputs are premises, not discovered facts about an arbitrary W level.
    """
    a = short_probe(n, 2*n-2, first)
    if a is None:
        return None
    if not a:
        return "safe"
    b = short_probe(n, a-3, second)
    if b is None:
        return None
    return a-2 if b else "safe"


def tower_test(n, level, height, alternating_seed=None):
    """Conditional on Q(W_k) = A^height W_level and the prior guards.

    An optional seed is a proved even height satisfying the propagation
    premise of report 632. Its presence is evidence supplied by the caller.
    """
    if n < 5 or not n % 2 or level < 0 or height < 3 or not height % 2:
        raise ValueError("invalid bare tower")
    if level == 0 and height <= 2*budget(n)+3:
        return two_probes(n, (1, 0), None)
    if alternating_seed is not None:
        if not (0 < alternating_seed < height and alternating_seed % 2 == 0):
            raise ValueError("need a positive even seed below the return")
        return two_probes(n, (1, 2*n-3), (1, 2*n-7))
    return None


def loss_pairs(n, base, height=None):
    """Extra drops compatible with a final O_1 from a bare tower over W_base."""
    if n < 5 or not n % 2 or base < 0:
        raise ValueError("invalid budget")
    if height is not None and (height < 3 or not height % 2):
        raise ValueError("invalid tower height")
    pairs = [(u, n-3-u) for u in range(max(0, n-3-base), min(base, n-3)+1)]
    if height is None or not pairs:
        return pairs
    floor = budget(n)
    return [(u, v) for u, v in pairs
            if (u < base or height >= 2*floor-1)
            and (v < base or height >= 4*floor-3)]


def check():
    assert blc.encode(SOURCE) == program(37, 17237989)
    cells = 0
    for n in range(3, 44, 2):
        test = finite_y(n)
        for k in range(1, 150):
            for l in range(max(1, k+1-n), k+n+1):
                assert test(k, l) == 0
                cells += 1
    probes = 0
    for n in range(5, 76, 2):
        assert not loss_pairs(n, (n-5)//2)
        assert loss_pairs(n, (n-3)//2) == [((n-3)//2,)*2]
        for e in (2*n-2, 2*n-6):
            for t in range(n):
                for b in ([0, *range(1, e, 2)] if t else [0]):
                    z = b
                    for _ in range(n-t):
                        z = 0 if z else e-1
                    assert short_probe(n, e, (t, b)) == z
                    probes += 1
    print("17237989:", cells, "near-diagonal cells,", probes, "early hits.")
    print("Two conditional probes at any level. No whole-source verdict.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
