"""Report 394. Closed-redex ancestors of numerical kernels through 50 bits.

Run python3 -BO compress49.py. The optional --lambweh compares ordinary
answers with a second evaluator if Lambweh is on PYTHONPATH. Read report
394 for the ancestor argument and the exceptional source proofs.
"""
import argparse
from collections import Counter
from functools import lru_cache

from tick_census import Budget, normal, normalize, terms
from verify_61 import M, app, closed, encode, parse, require, step

MAXIMUM = 50


def shell(r, b):
    """Use tag zero for the three-argument operation from the 61-bit terms."""
    if r == 0:
        return (((app(1, 3, 2, b),),),)
    t = 2
    for _ in range(r):
        t = 1, t
    return (((t, b),),)


def contexts(r, cap, wrap=shell):
    """Mask 1 marks M, mask 2 a shell, mask 3 requires both.

    Scope bit i-1 permits de Bruijn index i. The variables bound by
    the shell must be inaccessible throughout the supplied expression.
    """
    arity = 3 if r == 0 else 2
    cost = len(encode(shell(r, M))) - 16
    lower = (2, 16, cost + 4, cost + 16)

    @lru_cache(None)
    def gen(n, scope, mask):
        if n < lower[mask]:
            return ()
        out = []
        if mask == 0 and (scope >> (n-2)) & 1:
            out.append(n-1)
        if mask == 1 and n == 16:
            out.append(M)
        if mask & 2:
            for t in gen(n-cost, scope << arity, mask & 1):
                out.append(wrap(r, t))
        out.extend((a,) for a in gen(n-2, (scope << 1) | 1, mask))
        for sub in range(mask+1):
            if (mask & sub) != sub:
                continue
            for i in range(lower[sub], n-1-lower[mask ^ sub]):
                for a in gen(i, scope, sub):
                    for b in gen(n-2-i, scope, mask ^ sub):
                        out.append((a, b))
        return out

    for n in range(1, cap+1):
        for t in gen(n, 0, 3):
            yield n, t
    gen.cache_clear()


D = ((1, 1),)
OMEGA = D, D
K = shell(1, D)
Q = shell(1, OMEGA)
J = ((1, (1, M)),)
H = (app(1, M, 1),)
N = M, D
LOOP = app(K, K, D, D)
TARGETS = {
    (H, H): "H", (J, J): "J", (N, N): "dup",
    (M, OMEGA): "rigid", (M, Q): "rigid", (Q, M): "rigid",
    LOOP: "loop", app(M, M, M, M): "A4", app(M, (M, M), M): "A4",
    app(M, M, M, M, M): "A5",
}
for body in (app(1, 1, M), app(M, 1, 1), (1, (M, 1)), (M, (1, 1))):
    TARGETS[((body,), (body,))] = "builder"


def recognize(t):
    require(closed(t), "open exceptional case")
    if len(t) == 1 and closed(t[0]):
        name, num = recognize(t[0])
        return "pad." + name, num
    if len(t) == 1 and len(t[0]) == 1 and len(t[0][0]) == 2:
        b = t[0][0][1]
        if t == shell(1, b) and closed(b):
            name, num = recognize(b)
            return "shell." + name, num
    for i in range(50):
        if t in TARGETS:
            return TARGETS[t], i
        h = t
        while isinstance(h, tuple) and len(h) == 2:
            if h == OMEGA:
                return "omega", i
            h = h[0]
        t = step(t)
    raise ValueError("unrecognized exceptional source")


def category(label):
    core = label.split(".")[-1]
    if core in {"A4", "A5", "J", "H"}:
        return "symbolic"
    require(core in {"builder", "dup", "loop", "rigid", "omega"}, "unknown label")
    return "diverges"


def check(crosscheck=False):
    if crosscheck:
        from blc import parse as parse0
        from normal_size import trees

        def zero(t):
            return t-1 if isinstance(t, int) else tuple(map(zero, t))

    require(step(OMEGA) == OMEGA and step(step(step(LOOP))) == LOOP, "head cycles")
    require(step(step(step(step((N, N))))) == app(N, N, (D, N)), "persistent prefix")
    # Report 389 has already classified these sources. Require actual containment.
    old = {encode(t) for _, t in terms() if len(encode(t)) <= MAXIMUM}
    seen = set()
    counts, by, labels = Counter(), Counter(), Counter()
    largest = (0, "")
    for r in [1, 2, 3, 4, 5, 6, 0]:
        for n, t in contexts(r, MAXIMUM):
            code = encode(t)
            require(n == len(code) and parse(code) == t, "source")
            if code in seen:
                continue
            seen.add(code)
            counts[r] += 1
            if code in old:
                by[n, "literal"] += 1
                continue
            try:
                v = normalize(t)
            except (RecursionError, Budget):
                tag, steps = recognize(t)
                labels[tag] += 1
                by[n, category(tag)] += 1
                print(tag, steps, code, sep="\t")
            else:
                require(closed(v) and normal(v), "invalid normal form")
                largest = max(largest, (len(encode(v)), code))
                if crosscheck:
                    _, other = trees(parse0(code), witness_bits=1301)
                    require(zero(v) == other, "Lambweh disagrees")
                by[n, "ordinary"] += 1
    modes = ["literal", "ordinary", "symbolic", "diverges"]
    require(old <= seen, "missing literal program")
    require(len(seen) == 161880 and largest[0] == 1301, "coverage")
    require(counts == {1:148436, 2:11592, 3:900, 4:81, 5:6, 6:1, 0:864}, "classes")
    require(labels == {"shell.A4":2, "shell.pad.A4":2, "shell.J":1, "shell.H":1,
                       "shell.builder":4, "shell.dup":2, "shell.omega":4,
                       "shell.rigid":2, "pad.shell.A4":2, "omega":2, "loop":1,
                       "rigid":2, "A4":4, "A5":2}, "exception classes")
    print("bits", *modes)
    for n in range(29, MAXIMUM+1):
        print(n, *(by[n, m] for m in modes))
    for k in [46, 49, 50]:
        print("through", k, *(sum(by[n, m] for n in range(k+1)) for m in modes))
    print("sources", len(seen), "classes", sorted(counts.items()))
    print("largest ordinary", *largest)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lambweh", action="store_true")
    check(cli.parse_args().lambweh)
