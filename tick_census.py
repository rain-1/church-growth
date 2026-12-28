"""An exact subfamily through 52 bits. See report 389.

The ordinary cases use full leftmost-outermost normalization with closures.
The exceptional cases reduce to the finite list of mathematical lemmas in
the report. A budget exit alone can never certify a result.
"""
from collections import Counter
from functools import lru_cache

from verify_61 import encode, M, app, step, parse, closed, require, trees


@lru_cache(None)
def contexts(n, d, marked):
    """BLC cost outside the hole, number of enclosing binders, holes (0/1)."""
    if n == 0 and marked:
        return ("T",)
    if n < 2:
        return ()
    out = []
    if not marked and n <= d+1:
        out.append(n-1)
    out.extend((a,) for a in contexts(n-2, d+1, marked))
    for i in range(n-1):
        for m in range(marked+1):
            for f in contexts(i, d, m):
                out.extend((f, a) for a in contexts(n-2-i, d, marked-m))
    return out


def fill(t, tick):
    if t == "T":
        return tick
    if isinstance(t, int):
        return t
    return tuple(fill(y, tick) for y in t)


def tick(r):
    y = 2
    for _ in range(r):
        y = (1, y)
    return (((y, M),),)


def terms():
    for r in range(1, 7):
        a = tick(r)
        for n in range(53-len(encode(a))):
            for t in contexts(n, 0, 1):
                yield r, fill(t, a)


class Budget(Exception):
    pass


def normalize(t, fuel=30000):
    """Read back a normal form using positive indices and fresh rigid levels."""
    def go(t, env, depth):
        nonlocal fuel
        stack = []
        while fuel:
            fuel -= 1
            if isinstance(t, int):
                # Negative numbers stand for a variable introduced at readback.
                if t < 0:
                    out = depth + t + 1
                    for a, e in reversed(stack):
                        out = out, go(a, e, depth)
                    return out
                t, env = env[t-1]
            elif len(t) == 1:
                if not stack:
                    return (go(t[0], ((-depth-1, ()),)+env, depth+1),)
                t, env = t[0], (stack.pop(),)+env
            else:
                stack.append((t[1], env))
                t = t[0]
        raise Budget
    return go(t, (), 0)


def normal(t):
    if isinstance(t, int):
        return True
    if len(t) == 2 and isinstance(t[0], tuple) and len(t[0]) == 1:
        return False
    return all(map(normal, t))


T, P = tick(1), tick(2)
U = (app(1, (1, T)),)
D = ((1, 1),)
E = (app(1, (T, 1)),)
F = (app(T, 1, 1),)
G = (app(1, 1, T),)
Y = (app(T, (1, 1)),)
K = (P,)
Z = (P, K)
G1 = (app(1, 1, (T,)),)
R = ((D,), T)
L = (app(1, T, 1),)
# Both simplify under binders to the self-applicator D.
B1 = (app(1, ((2,), T)),)
B2 = (app(((2,), T), 1),)
BASE = {
    "B1": (B1, B1), "B2": (B2, B2), "loop": (L, (L,)), "G1": (G1, G1),
    "RR": (R, R), "delay": (T, ((D, D),)), "E": (E, E), "F": (F, F),
    "G": (G, G), "Y": (Y, Y), "Z": (Z, P), "Tomega": (T, (D, D)),
    "Melo": (U, U), "P3": app(P, P, P),
}
for mark, k, h in [("t", 5, T), ("p", 4, P), ("q", 3, tick(3))]:
    for j, t in enumerate(trees([h]*k)):
        BASE[f"{mark}{j}"] = t
for i in [5, 6, 33]:
    BASE["A"+str(i)] = app(M, *[M]*(i-1))


def reduce_to(t, target, limit=100):
    for i in range(limit+1):
        if t == target:
            return i
        t = step(t)
    raise ValueError("missed target")


def identify(t):
    # Every step before recognition is a forced closed head contraction.
    if len(t) == 1 and closed(t[0]):
        name, steps = identify(t[0])
        return "pad"+name, steps
    for i in range(101):
        if t == (app(P, P, P),):
            return "padP3", i
        for name, target in BASE.items():
            if t == target:
                return name, i
        head = t
        while isinstance(head, tuple) and len(head) == 2:
            if head == (D, D):
                return "omega", i
            head = head[0]
        t = step(t)
    raise ValueError("unclassified source")


def classify(name):
    while name.startswith("pad"):
        name = name[3:]
    if name in {"E", "F", "G", "G1", "Y", "Tomega", "omega", "Z", "loop",
                "delay", "RR", "B1", "B2"}:
        return "diverges"
    require(name in {"A5", "A6", "A33", "P3", "Melo", "q1"}
            or name in {"p"+str(i) for i in range(1, 5)}
            or name in {"t"+str(i) for i in range(2, 14)}, "unexpected case")
    return "symbolic"


def check(crosscheck=False):
    if crosscheck:
        from blc import parse as parse0
        from normal_size import trees as beta_normalize

        def zero(t):
            return t-1 if isinstance(t, int) else tuple(map(zero, t))

    totals = Counter()
    by_size = Counter()
    require(step((D, D)) == (D, D), "omega")
    for f, args in [(F, [M]), (G, [T]), (G1, [(T,)])]:
        reduce_to((f, f), app(f, f, *args))
    require(step((R, R)) == (D, R) and step((D, R)) == (R, R), "delayed omega")
    require(step(step((L, (L,)))) == (L, (L,)), "constant loop")
    require(normalize(B1) == normalize(B2) == D, "erased marks")
    require(step((E, E)) == (E, (T, E)), "E entry")
    reduce_to((E, (T, E)), app(E, (T, E), M, M))
    require(step((Y, Y)) == (T, (Y, Y)), "Y returns")
    reduce_to((Z, M), P)
    reduce_to((Z, P), (Z, (Z, app(M, Z, M))))
    reduce_to(app(M, Z, M), (Z, (Z, M)))
    counts, results, seen = Counter(), Counter(), set()
    largest = 0
    for r, t in terms():
        bits = encode(t)
        require(bits not in seen and parse(bits) == t and len(bits) <= 52, "source")
        seen.add(bits)
        counts[r] += 1
        try:
            nf = normalize(t)
        except (Budget, RecursionError):
            name, n = identify(t)
            results[name] += 1
            status = classify(name)
            print(name, n, bits, sep="\t")
        else:
            require(normal(nf) and closed(nf), "bad readback")
            largest = max(largest, len(encode(nf)))
            status = "ordinary"
            if crosscheck:
                _, other = beta_normalize(parse0(bits), witness_bits=1288)
                require(zero(nf) == other, "Lambweh disagrees")
        totals[status] += 1
        by_size[len(bits), status] += 1
    print("size ordinary symbolic diverges")
    for n in range(29, 53):
        print(n, *(by_size[n, s] for s in ("ordinary", "symbolic", "diverges")))
    print("totals", totals)
    require(len(seen) == 94266 and largest == 1288, "coverage")
    require(totals == {"ordinary": 94188, "symbolic": 40, "diverges": 38}, "partition")
    require(counts == {1: 86050, 2: 7458, 3: 682, 4: 66, 5: 8, 6: 2}, "operators")
    print("counts", sorted(counts.items()))
    print("exceptions", sorted(results.items()), sum(results.values()))
    print("ordinary", len(seen)-sum(results.values()), "largest", largest)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lambweh", action="store_true", help="compare with Lambweh on PYTHONPATH")
    check(parser.parse_args().lambweh)
