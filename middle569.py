"""Report 569. Exact normalization of four Church programs and wrapper tests."""
import csv
from pathlib import Path

import blc
from sieve561 import lc

app, lam = lc.app, lc.lam
D = ((0, 0),)
BAM = (app(1, 0, 2),)  # λb.a b m under λm a.
SHAPES = {
    "wrap-3": lam(2, app(0, BAM, (2,))),
    "wrap-cycle": lam(2, app(0, BAM, lc.Z)),
    "wrap-5": lam(2, app(1, BAM, (1,))),
    "wrap-2": lam(2, app(0, (app(1, 0, (3,)),), 1)),
}


def classify(t):
    """Match the four exact theorems, including already-unrolled self-calls."""
    for name, x in SHAPES.items():
        if t in ((D, x), (x, x)):
            return name


def closed_size(j):
    """Size of X^[j] X for the wrap-5 operator."""
    if j == 0:
        return 31
    a = 99
    for i in range(1, j):
        a = (i+4)*a + 2*i + 20
    return a


def open_size(j):
    """Size of X^[j] z before binding z, treated as index zero."""
    if j == 0:
        return 2
    p, c = 29, 2
    for i in range(1, j):
        p, c = (i+2)*p + 2*i + 16 + (3*i+2)*c, (i+2)*c
    return p


def size(label, n):
    """Exact BLC normal form size. None certifies no weak head."""
    if n < 0:
        raise ValueError(n)
    if label == "wrap-cycle":
        return (6, 4, 31, 31+25*n)[n % 4]
    if label == "wrap-2":
        return (31, 87)[n] if n < 2 else None
    if label == "wrap-3":
        return (33, 31, 187)[n] if n < 3 else None
    if label == "wrap-5":
        if n < 3:
            return (8, 13, 16)[n]
        if n == 3:
            return 2 + open_size(3**3)
        if n == 4:
            return closed_size(4**5)
        return None
    raise ValueError(label)


def wrapper(a, m):
    # Closed terms or strings for the open markers.
    return (app(a, 0, m),)


def power(x, j, seed):
    for _ in range(j):
        seed = x, seed
    return seed


def reaches(t, target, fuel=300):
    """Check that the open head reduction visits a prefix, up to suffix."""
    for _ in range(fuel):
        h, args = t, []
        while type(h) is tuple and len(h) == 2:
            args.append(h[1])
            h = h[0]
            if h == target or t == target:
                return True
        if not args or type(h) is not tuple:
            return False
        t = app(lc.subst(h[0], args.pop()), *reversed(args))
    return False


def checks():
    # Test the immediate return and the two-step delayed return in report 569.
    for name, x in SHAPES.items():
        if name != "wrap-5":
            a = x, "q"
            v = ("m",) if name == "wrap-2" else "m"
            assert reaches(app(x, "m", a), app(a, wrapper(a, v)))
            arg = a
            for i in range(4):
                arg = wrapper(arg, str(i))
                u = ("q",) if name == "wrap-2" else "q"
                assert reaches(app(a, arg), app(a, wrapper(arg, u)))

        for n in range(7 if name == "wrap-cycle" else 3):
            expected = size(name, n)
            if expected is not None:
                assert len(blc.encode(lc.nf(app(D, x, lc.church(n))))) == expected

    x = SHAPES["wrap-5"]
    for j in range(6):
        a = power(x, j, x)
        assert len(blc.encode(lc.nf(a))) == closed_size(j)
        assert len(blc.encode(lc.nf(power(x, j, 0)))) == open_size(j)
        if j == 0:
            continue
        v, w = "z", a
        for i in reversed(range(j)):
            m = power(x, i, x)
            prev, v, w = v, wrapper(v, m), wrapper(w, m)
        assert reaches(app(a, "z"), app("z", wrapper((prev,), v)))
        assert reaches(app(a, a), app(a, w))
        if j >= 2:
            h = power(x, j-1, x)
            # Entry to the delayed return with argument B(h, B(h, W(X))).
            v = x
            for i in reversed(range(j)):
                v = wrapper(v, power(x, i, x))
            assert reaches(app(a, x), app(h, wrapper(h, wrapper(h, v))))
    assert size("wrap-5", 3) == 26478717775283197056976842148174
    assert 10**2649 <= size("wrap-5", 4) < 10**2650


def main():
    checks()
    with (Path(__file__).parent / "results/choice565/remaining.csv").open() as source:
        found = set()
        for row in csv.DictReader(source):
            name = classify(blc.parse(row["program"]))
            if name is None:
                continue
            found.add(name)
            sizes = [size(name, i) for i in range(8)]
            if name == "wrap-5":
                sizes[4] = str(sizes[4])[:16] + "... (2650 digits)"
            print(row["rank"], name, sizes)
        assert found == set(SHAPES)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
