"""An ordered pattern and the width lower bound at nine. See report 341."""
from collections import Counter

import hydra_bands as bands
import hydra_forcing as wait
import hydra_reserve as hr
import hydra_stack as hs
import hydra_wave as wave
from hydra_paths import Paths, replay


# Each request waits for the specified label at the specified depth.
SCRIPT = "39 50 46 55 64 91 113 140 130 120 131"
STEM = "000854338002200"
# Depth, label, retained multiplicity. Same continuation as in note 339.
RETURN = ((16, 2, 1), (18, 0, 2), (17, 1, 1), (17, 0, 2),
          (16, 1, 1), (16, 0, 2), (16, 1, 1), (16, 0, 1), (17, 2, 1))


def observed():
    """Find a copy of the old fork, nine levels deeper, as an ordered pattern."""
    t = hs.initial(9, 3)
    for event in wait.replay(t, SCRIPT, 9):
        t = event.after
    y = 2, (hs.leaf(8),)
    pattern = 0, ((2, (y, y)), hs.leaf(2))
    for a in reversed(STEM):
        pattern = hs.apply(pattern, hs.leaf(int(a)))
    if not wait.contains(pattern, t):
        raise ArithmeticError("missing ordered pattern")
    return pattern


def transfer(*, legacy=False):
    """Check observations, separately running the short *pruned* paint experiment."""
    p = bands.Bands(9) if legacy else Paths(9)
    pos = bands.pos if legacy else p.pos
    check = hr.replay if legacy else replay
    t = observed()
    s = p.annotated(t)
    stats = Counter()
    for depth, a, count in RETURN:
        ev = wait.fire(t, depth, a, count)
        old, children = hs.at(t, ev.path)
        if old != a or not 1 <= count <= 9:
            raise ArithmeticError("expected only pruning before this observation")
        s = check(s, [("prune", pos(ev.path, True)+(j,), 0)
                       for j in reversed(range(len(children)))])
        t, after, actions = p.advance(ev.before, s, count, stats)
        if t != ev.after or check(s, actions) != after:
            raise ArithmeticError("wrong return")
        s = after
    return stats


def width_prefix(n, digits=48):
    """Enclose (n-1)*Q*n**Q, Q=n**n, using integer arithmetic throughout."""
    if type(n) is not int or n < 5 or type(digits) is not int or digits < 2:
        raise ValueError("use n >= 5 and at least two significant digits")

    def multiply(left, right):
        a, b, j = left
        c, d, k = right
        lo, hi = a*c, b*d
        trim = max(0, len(str(hi))-digits)
        unit = 10**trim
        return lo//unit, -(-hi//unit), j+k+trim

    q = n**n
    result = ((n-1)*q, (n-1)*q, 0)
    base = n, n, 0
    while q:
        if q % 2:
            result = multiply(result, base)
        q //= 2
        base = multiply(base, base)
    return result


if __name__ == "__main__":
    print("depth of fork", len(STEM), "observations", len(SCRIPT.split())+len(RETURN))
    try:
        transfer(legacy=True)
    except ValueError as exc:
        tag, path, row, k = exc.args[0]
        if (tag, len(path), row, k) != ("cone", 21, 5, 2):
            raise
        print("legacy failure on the pruned tree", exc.args[0])
    else:
        raise ArithmeticError("expected the old fifth-row failure")
    print("directional costs on the same pattern", dict(transfer()))
    if wave.prefix(9) != wave.start(9):
        raise ArithmeticError("missing wave")
    lo, hi, scale = width_prefix(9)
    for endpoint in lo, hi:
        print(len(str(endpoint))+scale, "digits, starting with", str(endpoint)[:16])
