"""Report 463. Exhaust every ≤60-bit source that can expose T by closed beta.

The two-marker syntax class is a necessary, not sufficient, condition.
The exceptional names below refer to proofs in the report. The finite
tests check their entry conditions and reductions, without inferring a
verdict from any reduction limit. Run python3 -BO shell60.py.
"""
import argparse
from collections import Counter

from ascent_scan import check_size
from compress49 import D, H, J, N, OMEGA, contexts, shell
from tick_census import Budget, normalize
from verify_61 import M, T, app, closed, encode, parse, require, step

# Positive de Bruijn indices. A unary tuple denotes an abstraction.
A = (app(M, 1, (2,)),)
C = ((1, (2,)),)
P = M, C
F = ((1, shell(0, 4)),)
Q = M, F
BUILDERS = {((1, (M, 1)),), ((M, (1, 1)),), (app(M, 1, 1),)}
MIRRORS = {((app(x, x, (y, y)),),) for x, y in ((1, 2), (2, 1))}
DIVERGENCE = {
    (N, N): "dup", (A, A): "mirror-const",
    (P, P): "push-pair", (P, (P,)): "push-pair",
    (Q, Q): "shell-stack", (N, (N,)): "dup-const",
    (N, (D,)): "dup-const",
}
for b in BUILDERS:
    DIVERGENCE[b, b] = "builder"
for b in MIRRORS:
    DIVERGENCE[M, b] = "mirror-open"


def numeral(t):
    """Exact index of a tiny tree of positive Church numerals."""
    if t == M:
        return 2
    if isinstance(t, int) or len(t) != 2:
        return None
    a, b = map(numeral, t)
    # A cost guard, not a proof rule for larger powers.
    if a is not None and b is not None and a*b.bit_length() <= 200000:
        return b**a


def shell_body(t):
    u = t
    for _ in range(3):
        if not isinstance(u, tuple) or len(u) != 1:
            return
        u = u[0]
    if isinstance(u, tuple) and len(u) == 2 and t == shell(0, u[1]):
        return u[1]


def rigid_omega(t):
    """A forced omega in a rigid head normal form, up to 20 head steps."""
    from relay49 import contract

    def go(t, fuel):
        if fuel <= 0 or isinstance(t, int):
            return False
        if t == OMEGA:
            return True
        if len(t) == 1:
            return go(t[0], fuel-1)
        args = []
        h = t
        while isinstance(h, tuple) and len(h) == 2:
            args.append(h[1])
            h = h[0]
            if h == OMEGA:
                return True
        if isinstance(h, int):
            return any(go(a, fuel-1) for a in args)
        return go(contract(t, (0,)*(len(args)-1)), fuel-1)

    return go(t, 20)


def classify(t):
    """Return mode, rule, number of head steps, total fixed bit overhead."""
    require(closed(t), "open exceptional case")
    overhead = 0
    history = set()
    steps = 0
    for _ in range(40):
        if len(t) == 1 and closed(t[0]):
            t = t[0]
            overhead += 2
            history.clear()
            continue
        b = shell_body(t)
        if b is not None and closed(b):
            t = b
            overhead += 21
            history.clear()
            continue
        n = numeral(t)
        if n is not None:
            require(n == 2**(n.bit_length()-1), "nonbinary power")
            return "symbolic", "power-"+str(n.bit_length()-1), steps, overhead
        if t == (J, J) or t == (H, H):
            return "symbolic", "J" if t == (J, J) else "H", steps, overhead
        if t in DIVERGENCE:
            return "diverges", DIVERGENCE[t], steps, overhead
        if t in history:
            return "diverges", "loop", steps, overhead
        history.add(t)
        if len(t) == 2 and t[0] == t[1] and len(t[0]) == 1:
            v = t[0][0]
            if isinstance(v, tuple) and len(v) == 2:
                if v[0] == (1, 1):
                    return "diverges", "grow", steps, overhead
                if v[1] == (1, 1) and shell_body(v[0]) is not None:
                    return "diverges", "suspend", steps, overhead
                for a in (M, T):
                    if v in ((1, ((2,), a)), (((2,), a), 1)):
                        return "diverges", "erase", steps, overhead
        if rigid_omega(t):
            return "diverges", "omega", steps, overhead
        t = step(t)
        steps += 1
    raise ValueError("unrecognized exceptional source")


def score(label, extra):
    if label == "H":
        return 22*2**16 - 18 + extra
    if label == "J":
        return 5*2**256 + 6 + extra
    require(label.startswith("power-"), "unknown normal form")
    return 5*2**int(label[6:]) + 6 + extra


def reach(t, target, n):
    for _ in range(n):
        t = step(t)
    require(t == target, "beta check")


def identities():
    # The proof in report 463 is uniform. Check letter order at sample terms.
    require(step(OMEGA) == OMEGA, "omega")
    reach((N, N), app(N, N, (D, N)), 4)
    for x in (D, M, T, N, C):
        reach((A, x), (x, (x, (x,))), 3)
        reach((A, (x,)), x, 4)
        reach((P, (x,)), (x, ((C, (x,)),)), 5)
        reach((Q, x), app(x, shell(0, x), shell(0, (F, x))), 4)
        reach(app(shell(0, x), C, M, D), app(D, C, M, x), 3)


def check(crosscheck=False):
    if crosscheck:
        from blc import parse as parse0
        from normal_size import trees
    identities()
    seen = set()
    counts, labels = Counter(), Counter()
    best, largest = 0, 0
    winners = []
    for n, t in contexts(0, 60):
        bits = encode(t)
        if bits in seen:
            continue
        seen.add(bits)
        require(n == len(bits) and parse(bits) == t, "closed source")
        try:
            nf = normalize(t)
        except (Budget, RecursionError):
            mode, label, steps, extra = classify(t)
            labels[label] += 1
            print(bits, label, steps, extra, sep="\t")
            size = score(label, extra) if mode == "symbolic" else 0
        else:
            mode = "ordinary"
            size = check_size(nf)
            if crosscheck:
                require(trees(parse0(bits)).bits == size, 'substitution size')
            largest = max(largest, size)
        counts[n, mode] += 1
        if size > best:
            best, winners = size, []
        if size == best:
            winners.append(bits)

    modes = ("ordinary", "symbolic", "diverges")
    print("bits", *modes)
    for n in range(37, 61):
        print(n, *(counts[n, m] for m in modes))
    totals = [sum(counts[n, m] for n in range(37, 61)) for m in modes]
    print("total", len(seen), *totals, "largest direct", largest)
    print("rules", sorted(labels.items()))
    print("winners", *winners)
    require(len(seen) == 478457 and largest == 2795, "coverage")
    require(totals == [478326, 34, 97], "changed partition")
    require(best == 5*2**65536+27, "best size")
    expected = [shell(0, ((a,), M))
                for a in (app(1, (1, 1), 1, 1), app(1, 1, 1, 1, 1))]
    require(sorted(map(encode, expected)) == sorted(winners), "tie")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--crosscheck", action="store_true")
    check(cli.parse_args().crosscheck)
