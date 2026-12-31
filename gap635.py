"""Discover a finite set of height differences for 18675853. Report 635b."""
from functools import cache

import blc
from blocks_bound import named
from ranges import program

SOURCE = named(r"(\x.x x) (\a\b.a (\c.c (c b)) a)")


def unfold(i, j, call, minimum):
    """0 = numeral, i>0 = bare T_i, -i = long composition power."""
    assert i >= 1
    if not j:
        return -(i-1)
    if j > 0:
        return call(j, call(j, i-1))
    # Need 2p calls with p >= minimum. Only use proved periodic returns.
    t, seen = i-1, {}
    for step in range(2*minimum+1):
        if t in seen:
            start = seen[t]
            d = step-start
            assert 2 % d == 0
            return list(seen)[start+(-start) % d]
        seen[t] = step
        if step < 2*minimum:
            t = call(-j, t)
    raise ValueError("unverified orbit")


def discover(stride=4, cut=24, minimum=40):
    """Infer rules by sampling. Check closure for a common height variable."""
    assert minimum >= 2 and cut > 12 and stride >= 1

    @cache
    def finite(i, j):
        r = unfold(i, j, finite, minimum)
        assert r <= 0 and -r < max(i, abs(j))
        return r

    # key = left residue, right minus left height, right powered
    pending = {(r, 2, False) for r in range(stride)}
    rules = {}
    floor = cut-6

    @cache
    def propose(key):
        residue, gap, powered = key
        i = cut+(residue-cut) % stride
        v = finite(i, (i+gap)*(-1 if powered else 1))
        return None if v == 0 else -v-i

    def symbol(i, j):
        # i and |j| (unless j = 0) have a common hidden +stride*k.
        assert i >= floor
        if j == 0:
            return -(i-1)
        key = i % stride, abs(j)-i, j < 0
        assert abs(key[1]) <= 12
        if key not in rules:
            pending.add(key)
        d = propose(key)
        if d is None:
            return 0
        assert 0 < i+d < max(i, abs(j))
        return -(i+d)

    while pending:
        key = pending.pop()
        r, gap, powered = key
        rules[key] = propose(key)
        i = cut+(r-cut) % stride
        j = (i+gap)*(-1 if powered else 1)
        assert abs(j) >= floor
        assert unfold(i, j, symbol, minimum) == symbol(i, j)
        # Symbolic calls can dip into the last finite rows. Check the overlap.
        for h in range(floor, cut):
            if h % stride == r:
                other = (h+gap)*(-1 if powered else 1)
                assert finite(h, other) == symbol(h, other)
    return rules, finite


def check():
    assert blc.encode(SOURCE) == program(37, 18675853)
    rules, finite = discover()
    assert [rules[r, 2, False] for r in range(4)] == [-3, 1, 1, None]
    assert all(finite(i, i-1) == 0 for i in range(2, 24))
    assert all(rules[r, -1, False] is None for r in range(4))
    print("18675853:", len(rules), "closed height-difference rules, gaps",
          min(k[1] for k in rules), "to", max(k[1] for k in rules))
    print("T_i T_(i+2), offsets by i mod 4: -3, +1, +1, numeral. Source open.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
