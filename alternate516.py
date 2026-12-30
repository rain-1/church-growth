"""Cyclic application grammars and induction on newly made operators. Report 516."""

from guard503 import _nonerasing
from negative42 import free
from screen37 import simplify
from symbolic import I, app, free as has, lam, small


class Limit(Exception):
    pass


class Loop(Exception):
    pass


def search(t, parity, *, fuel=1200, lifting=True, numeric=True, probes=True):
    """Assume input and optional outside clock are of this parity, both >= 16."""
    # References name abstract classes. Two members need never be equal.
    values, index = [], {}

    def ref(*item):
        if item not in index:
            index[item] = len(values)
            values.append(item)
        return index[item]

    N = ref("number")
    ANY = ref("any")
    active = set()
    history = {}
    live_source = _nonerasing(t)

    def spend():
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Limit

    def ev(t, env, goal=None):
        spend()
        if type(t) == int:
            return env[t]
        if lam(t):
            live = free(t)
            v = tuple(x if i in live else ANY for i, x in enumerate(env))
            return ref("lam", t[0], v)
        a, b = t
        return act(ev(a, env, goal), ev(b, env, goal), goal)

    def induct(step, prefix, arg):
        # A speculative step uses separate memo keys. A recursive call to
        # an unknown operator is meaningful only on the proposed argument.
        probe = ref("probe")
        if lifting and live_source:
            try:
                act(act(step, probe, arg), arg, arg)
            except Loop as ex:
                if ex.args[0] == "hyp":
                    for x in prefix:
                        try:
                            act(x, arg)
                        except Loop as exc:
                            raise Loop("lift") from exc
        if numeric and arg == N:
            # Assume the unknown operator takes every N to N. An infinite
            # reduction during this trial supplies no evidence whatsoever.
            try:
                if act(act(step, probe, -1), arg, -1) == N:
                    for x in prefix:
                        if act(x, arg) == N:
                            return N
            except Loop:
                pass
        return ANY

    def act(a, b, goal=None):
        spend()
        va = values[a]
        k = va[0]
        if k == "any":
            return ANY
        if k == "probe":
            if goal == -1 and b == N:
                return N
            if goal == b:
                raise Loop("hyp")
            return ANY
        if k == "long":
            # Never close a circular proof on a delayed application itself.
            return induct(va[1], va[2], b) if goal is None else ANY
        key = (a, b, goal)
        if key in history:
            return history[key]
        if key in active:
            raise Loop("cycle")
        active.add(key)
        try:
            if k == "lam":
                y = ev(va[1], (b,) + va[2], goal)
            elif k == "number":
                if values[b][0] == "lam" and not has(values[b][1]):
                    y = b
                elif values[b][0] in ("number", "power"):
                    y = b
                else:
                    y = ref("power", b)
            else:
                assert k == "power"
                seen = []
                x = b
                for i in range(10):
                    if x in seen:
                        j = seen.index(x)
                        p = i-j
                        y = seen[j+(parity-j) % p] if p in (1, 2) else ANY
                        break
                    seen.append(x)
                    x = act(va[1], x, goal)
                else:
                    y = ref("long", va[1], tuple(seen))
            history[key] = y
            return y
        finally:
            active.remove(key)

    depth = 0
    try:
        # The optional virtual clock created by changed() is independent of M.
        start = x = act(ev(t, (N,)), N)
        if x == N:
            return "numeral"
        if not probes:
            return
        for depth in range(1, 5):
            x = act(x, N)
            if x == N:
                return "readout"
        if live_source:
            work, seen = {start}, set()
            ident = ev(I, ())
            frame = ev(((0, I),), ())
            push = ev(((0, 1),), (N,))
            square = ev(((0, 0),), ())
            for depth in range(1, 5):
                new = set()
                for y in sorted(work-seen):
                    new.add(act(y, N))
                    new.add(act(y, ident))
                    if depth == 1:
                        for f in (frame, push, square):
                            new.add(act(y, f))
                seen |= work
                work = new
    except Loop as ex:
        # Existence of an infinite reduction suffices only in lambda-I.
        if live_source:
            return "probe" if depth else ex.args[0]
    except (Limit, RecursionError):
        return None


def clock(t):
    return t == 0 or app(t) and clock(t[0]) and clock(t[1])


def changed(t):
    """Eliminate erasers by changing one clock, staying outside inner binders."""
    if app(t):
        a, b = t
        if app(a) and clock(a[0]) and lam(a[1]):
            f = a[1]
            if not has(f[0]) or f == I:
                yield f, b
            elif not _nonerasing(b):
                y = simplify((f, (f, b)))
                if small(y, 50):
                    yield ((1, f), y)  # second variable stands for old count - 2
        for v in changed(a):
            yield v, b
        for v in changed(b):
            yield a, v


def prove(b, *, trim=True, **options):
    """A successful label bounds the running record. Tail starts at 18."""
    if free(b):
        raise ValueError("closed sources only")
    for x in dict.fromkeys((b, simplify(b))):
        r = search(x, 0, **options)
        if r and (s := search(x, 1, **options)):
            kinds = {r, s}
            if kinds & {"readout", "numeral"}:
                return "bound"
            if "probe" in kinds:
                return "probe"
            return "lift" if "lift" in kinds else "cycle"
    if trim and lam(b):
        for v in changed(b[0]):
            if search((v,), 0, **options) and search((v,), 1, **options):
                return "trim"


if __name__ == "__main__":
    import csv
    from collections import Counter
    import blc

    for n in range(38, 42):
        c = Counter()
        f = "after513-" if n in (38, 41) else "open"
        with open(f"results/round507/{f}{n}.csv") as stream:
            for k, s, t in list(csv.reader(stream))[1:]:
                b = blc.parse(s)
                if z := prove(b):
                    if n == 38:
                        print(k, z, t)
                    c[z] += 1
                    for feature in ("numeric", "lifting", "probes", "trim"):
                        if not prove(b, **{feature:False}):
                            c["needs_"+feature] += 1
        print(n, c, flush=True)
