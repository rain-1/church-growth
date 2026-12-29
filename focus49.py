"""Reports 441–442. Find and replay counterexamples for the arrow rules.

The bounded search uses closed beta-normal lambda-I terms with a literal
delta. Only a separate, replayed path to a literal Omega is accepted.
See Church/ForestFocused.lean for the positive tester theorem.
"""
from functools import cache
from itertools import product

from composition_pilot import DELTA, operator
from ladder49 import source
from relay49 import contract, lam, pair, power, spine
from verify_61 import app, closed, encode, parse, require

OMEGA = DELTA, DELTA
IDENTITY = (1,)


def has(t, sub):
    return t == sub or (not isinstance(t, int) and any(has(u, sub) for u in t))


def support(t):
    """Free indices of a non-erasing term. Reject a vacuous binder."""
    if isinstance(t, int):
        return {t}
    if pair(t):
        return support(t[0]) | support(t[1])
    indices = support(t[0])
    require(1 in indices, "erasure")
    return {i-1 for i in indices if i > 1}


def redex(t):
    if isinstance(t, int):
        return None
    if pair(t) and lam(t[0]):
        return ()
    for i, child in enumerate(t):
        path = redex(child)
        if path is not None:
            return (i,) + path
    return None


def trace(t, fuel=12):
    """Stop as soon as the literal marked subterm appears."""
    paths = []
    for _ in range(fuel+1):
        if has(t, OMEGA):
            return paths
        p = redex(t)
        if p is None or len(paths) == fuel or len(encode(t)) > 512:
            break
        t = contract(t, p)
        paths.append(p)
    return None


def replay(t, paths):
    for p in paths:
        t = contract(t, p)
    require(has(t, OMEGA), "missing Omega")


def certify(bits, paths):
    y = parse(bits)
    require(not support(y) and redex(y) is None, "closed normal form")
    replay(power(y, 2, 1), paths)


@cache
def layer(bits, depth, neutral):
    """Return beta-normal terms and free-index masks, pruning erasures."""
    out = []
    if 2 <= bits <= depth+1:
        out.append((bits-1, 1 << (bits-2)))
    if not neutral and bits >= 4:
        for t, mask in layer(bits-2, depth+1, False):
            if mask & 1:
                out.append(((t,), mask >> 1))
    for k in range(2, bits-3):
        for (f, a), (x, b) in product(layer(k, depth, True),
                                      layer(bits-2-k, depth, False)):
            out.append(((f, x), a | b))
    return out


def search(limit):
    require(4 <= limit <= 25, "small search")
    count = 0
    for bits in range(4, limit+1):
        for y, _ in layer(bits, 0, False):
            if not has(y, DELTA):
                continue
            count += 1
            paths = trace(power(y, 2, 1))
            if paths is not None:
                certify(encode(y), paths)
                return count, encode(y), paths
    return count, None, None


def infer(bits):
    """Prove X(step n v) x preserves E(L) for a closed input lambda r.x.

    r ranges over rigids, n is rigid and v is Good. Each child under
    the rigid head contributes one normalizable observation of the input.
    Return None on a miss. See report 442 for the grammar.
    """
    t = parse(bits)
    if not lam(t) or not lam(t[0]):
        return None
    h, *args = spine(t[0][0])
    if h != 2 or not args:
        return None
    proof = []
    for arg in args:
        if arg == 1:
            proof.append("value")
        elif arg == (1, 2):
            proof.append("rigid")
        elif pair(arg) and arg[0] == (1, 2) and lam(arg[1]):
            u = arg[1][0]
            if not (pair(u) and u[0] == 3 and pair(u[1]) and u[1][0] == 1):
                return None
            k = u[1][1]
            if k == IDENTITY:
                proof.append("identity")
            elif spine(k)[0] == 3 and redex(k) is None and only_rigid_free(k, 3):
                proof.append("constant rigid")
            else:
                return None
        else:
            return None
    return proof


def only_rigid_free(t, index, level=0):
    # Only the outer rigid variable may occur free in a constant k.
    if isinstance(t, int):
        return t <= level or t == index+level
    return all(only_rigid_free(u, index, level + int(lam(t))) for u in t)


def separator():
    # r is the single free variable. x = lambda a. r (a r u).
    u = ((2, (1, IDENTITY)),)
    x = ((2, app(1, 2, ((3, (1, IDENTITY)),))),)
    a = (((1, (app(1, DELTA, DELTA),)),),)
    require(closed(a) and all(redex(t) is None for t in (a, u, x)), "normal")
    require(contract((x, a), ()) == (1, app(a, 1, u)), "probe equation")
    require(infer(encode((x,))) == ["identity"], "positive rule")
    paths = trace((x, a))
    require(paths is not None, "separator")
    replay((x, a), paths)
    return paths


def peel(m, y):
    """Direct beta replay for small heights before opening either y."""
    require(1 <= m <= 8, "small expansion")
    t = power(operator("baa"), m, y)
    # Once the early redexes are gone the remaining spine is underneath
    # a chain of rigid heads. Stop before contracting the payload.
    target = power(y, 2**m, 1)
    for i in range(4 * 2**m):
        if has(t, target):
            return i
        p = redex(t)
        require(p is not None, "missing chain")
        t = contract(t, p)
    raise ValueError("peel budget")


if __name__ == "__main__":
    source()
    total, bits, paths = search(25)
    print("tried", total, "witness", bits, "paths", paths)
    require(bits is not None, "bounded search")
    y = parse(bits)
    print("separating probe", separator())
    print("box contractions", [peel(m, y) for m in range(1, 7)])
