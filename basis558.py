"""Exact syntax census for report 558. No reduction cutoff or term sampling.

Only the two actions in the fold of report 552 vary. The budget of 34
action bits corresponds to at most 79 bits of expanded BLC.
"""
from collections import Counter
from functools import lru_cache

OPEN = 1        # the static placeholder x occurs
ACTIVE = 2      # some active abstraction captures two other variables
OPERAND = 4     # some application operand names two dynamic variables
ERASE = 8       # some binder is unused
COPY = 16       # some dynamic variable occurs more than once

SHELL_TESTS = ACTIVE | ERASE
NECESSARY = SHELL_TESTS | OPERAND
SHELL = 45
MAX_ACTIONS = 34


@lru_cache(None)
def profiles(bits, depth, normal, head=False):
    """Count bodies in the context of 'depth' binders plus the static x.

    The mask records dynamic variables only. 'head' disallows abstractions
    in operator position for the optional beta-normal census.
    """
    out = Counter()
    if 2 <= bits <= depth+2:
        i = bits-2
        if i == depth:
            out[0, OPEN] += 1
        else:
            out[1 << i, 0] += 1

    if bits >= 4 and not head:
        for (m, f), number in profiles(bits-2, depth+1, normal).items():
            if not m & 1:
                f |= ERASE
            elif m.bit_count() >= 3:
                f |= ACTIVE
            out[m >> 1, f] += number

    for left in range(2, bits-3):
        operators = profiles(left, depth, normal, normal)
        operands = profiles(bits-2-left, depth, normal)
        for (m, f), p in operators.items():
            for (r, g), q in operands.items():
                flags = f | g
                if m & r:
                    flags |= COPY
                if r.bit_count() >= 2:
                    flags |= OPERAND
                out[m | r, flags] += p*q
    return out


def pairs(total, normal=False, distinct_open=False):
    """All ordered pairs by default, optionally distinct unordered ones."""
    out = Counter()
    for left in range(2, total-1):
        right = total-left
        if distinct_open and min(left, right) < 5:
            continue
        for (_, f), p in profiles(left, 0, normal).items():
            for (_, g), q in profiles(right, 0, normal).items():
                if distinct_open and not (f & g & OPEN):
                    continue
                count = p*q
                if distinct_open and left == right and f == g:
                    count -= p
                out[f | g] += count
    if distinct_open:
        assert all(n % 2 == 0 for n in out.values())
        return Counter({f: n//2 for f, n in out.items()})
    return out


def tally(counts, required):
    return sum(n for flags, n in counts.items() if flags & required == required)


def main():
    raw = Counter()
    print("BLC   ordered pairs    active    +erase  +operand")
    for size in range(4, MAX_ACTIONS+1):
        p = pairs(size)
        raw.update(p)
        print(f"{SHELL+size:3} {p.total():15,} {tally(p, ACTIVE):9,} "
              f"{tally(p, SHELL_TESTS):8,} {tally(p, NECESSARY):9,}")
    assert raw.total() == 29612124
    assert tally(raw, ACTIVE) == 643320
    assert tally(raw, SHELL_TESTS) == 481816
    print("All ordered pairs", raw.total())
    for test in (ACTIVE, OPERAND, ERASE, SHELL_TESTS, NECESSARY):
        print(f"Tests {test:02} passed", tally(raw, test))
    print("Excluded for enumeration", raw.total()-tally(raw, SHELL_TESTS))
    for normal in (False, True):
        table = Counter()
        for size in range(10, MAX_ACTIONS+1):
            table.update(pairs(size, normal, distinct_open=True))
        print("Distinct unordered pairs using x, excluding x alone. Normal =", normal)
        print("Total", table.total())
        print("Three necessary conditions", tally(table, NECESSARY))
        print("Also copy a dynamic variable", tally(table, NECESSARY | COPY))
        if normal:
            assert table.total() == 464143
            assert tally(table, OPERAND | ERASE | COPY) == 18350
            assert tally(table, NECESSARY | COPY) == 516
        else:
            assert table.total() == 2646707
            assert tally(table, NECESSARY | COPY) == 1088



def check_example():
    """The operand obstruction fails in the presence of the input numeral."""
    from importlib import import_module

    lc = import_module("paper.93.check")
    app, lam = lc.app, lc.lam
    a = lam(2, app(0, 3, 1))  # λx k.k b x
    tail = lam(1, (0, lc.Z))

    def recover(p):
        # Wrap p twice, then take n tails.
        initial = lam(1, app(0, lc.I, lam(1, app(0, lc.I, p+2))))
        return app("n", tail, initial)

    final = lam(3, app(0, 1, (recover(3), lc.I)))
    handler = lam(2, app(recover(0), final, 4))
    source = lam(3, app("n", a, 0, handler))

    def operands(t):
        if t == "n":
            return set()
        if isinstance(t, int):
            return {t}
        if len(t) == 1:
            return {i-1 for i in operands(t[0]) if i}
        right = operands(t[1])
        assert len(right) <= 1
        return operands(t[0]) | right

    def plug(t, value):
        if t == "n":
            return value
        if isinstance(t, int):
            return t
        return tuple(plug(u, value) for u in t)

    assert not operands(source)
    for n in range(2, 13):
        assert lc.nf(plug(source, lc.church(n))) == lc.S
    print("S from ambient numerals 2 through 12 checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
    check_example()
