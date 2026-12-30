"""Lazy stack transport across positive powers. See report 523."""
from functools import lru_cache

from guard503 import _obstruction
from negative42 import free
from symbolic import I, app as application, lam, replace

CUTOFF = 20


@lru_cache(maxsize=4096)
def routing(body):
    """Recognize the body of lambda a x1 ... xr. a x_j1 ... x_jr.

    The tuple is in de Bruijn order. Repetitions and erasures are allowed.
    """
    arity = 0
    while lam(body):
        body = body[0]
        arity += 1
    row = []
    while application(body):
        body, x = body
        if type(x) != int or not 0 <= x < arity:
            return None
        row.append(x)
    if body == arity and len(row) == arity and arity:
        return tuple(row)


def route_body(row):
    y = len(row)
    for x in reversed(row):
        y = y, x
    for _ in row:
        y = (y,)
    return y


def repeat_row(row, parity):
    """Return one row valid on the entire indicated tail, or abstain."""
    states = []
    s = tuple(range(len(row)))
    for _ in range(10):
        if s in states:
            start = states.index(s)
            period = len(states) - start
            if period in (1, 2):
                return states[start + (parity - start) % period]
            return None
        states.append(s)
        s = tuple(s[i] for i in row)


class Limit(Exception):
    pass


def search(t, parity, *, clip=9, budget=1400, transfer=True, routes=True,
           lift=True, prefix=2):
    """Try one parity. Successful results rule out a universal running record."""
    if free(t) or parity not in (0, 1) or not 0 <= prefix <= 4 or clip < 1:
        raise ValueError("invalid source or policy")
    vals, memo = [], {}
    fuel = budget

    def tick():
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Limit

    def ref(*k):
        if k not in memo:
            memo[k] = len(vals)
            vals.append(k)
        return memo[k]

    unknown = ref("opaque")
    numeral = ref("num")
    f = ref("var", 0)
    x = ref("var", 1)
    hole = ref("var", 2)
    suffix = ref("suffix")
    ident = ref("lam", I[0], ())
    read_cache = {}

    def read(b, env, gas=3):
        if type(b) == int:
            return env[b]
        key = b, env, gas
        if key not in read_cache:
            if not lam(b):
                a = apply(read(b[0], env, gas), read(b[1], env, gas), gas)
            elif not lift:
                live = free(b)
                e = tuple(env[i] if i in live else unknown
                          for i in range(max(live, default=-1) + 1))
                a = ref("lam", b[0], e)
            else:
                # A closure may capture computed subexpressions, not only
                # enclosing variables. Hoist only across absent binders.
                args = []

                def convert(u, j):
                    if all(i >= j for i in free(u)):
                        args.append(read(replace(u, None, 0, -j), env, gas))
                        return j + len(args) - 1
                    if type(u) == int:
                        return u
                    return tuple(convert(c, j + lam(u)) for c in u)

                code = convert(b[0], 1)
                a = ref("lam", code, tuple(args))
            read_cache[key] = a
        return read_cache[key]

    def row(a):
        v = vals[a]
        if routes and v[0] == "lam" and not v[2]:
            return routing(v[1])

    def apply(a, b, gas=0):
        if a == ident:
            return b
        if a == numeral:
            v = vals[b]
            if b in (numeral, ident) or v[0] == "pow":
                return b
            if v[0] == "lam" and 0 not in free(v[1]):
                return b
            p = row(b)
            if p and (s := repeat_row(p, parity)):
                return ref("lam", route_body(s), ())
            return ref("pow", b)
        if b == numeral:
            p = row(a)
            if p in ((0,), (0, 1)):
                return b  # A literal numeral has two leading binders.
        if gas and vals[a][0] == "lam":
            tick()
            return read(vals[a][1], (b,) + vals[a][2], gas - 1)
        return ref("app", a, b)

    projected = {}

    def project(a, depth=None):
        """At depth zero forget the value. With no depth forget the hole."""
        if depth == 0 or (depth is None and a == hole):
            return unknown
        if (a, depth) not in projected:
            d = None if depth is None else depth - 1
            v = vals[a]
            if v[0] == "lam":
                result = ref("lam", v[1], tuple(project(y, d) for y in v[2]))
            elif v[0] == "app":
                result = apply(project(v[1], d), project(v[2], d))
            elif v[0] == "pow":
                result = ref("pow", project(v[1], d))
            else:
                result = a
            projected[a, depth] = result
        return projected[a, depth]

    stuck = ("open",)
    loop = ("cycle",)

    def chase(a, stack, probing=False):
        seen = {}
        for _ in range(250):
            tick()
            v = vals[a]
            if v[0] == "app":
                stack = (v[2],) + stack
                a = v[1]
                continue
            if a in (unknown, suffix):
                return stuck
            if v[0] == "var":
                return "head", a, stack
            if not stack:
                return "lam", a
            if stack[0] == suffix:
                return stuck
            if a == numeral:
                a = apply(a, stack[0])
                stack = stack[1:]
                continue

            # Record only states that will spend a real head contraction.
            if len(stack) > 12:
                stack = stack[:12] + (suffix,)
            stack = tuple(project(y, clip) for y in stack)
            a = project(a, clip)
            v = vals[a]
            for previous in seen.get(a, ()):
                if stack[:len(previous)] == previous:
                    return loop
            key = stack[:-1] if stack[-1] == suffix else stack
            seen.setdefault(a, []).append(key)
            b, stack = stack[0], stack[1:]
            if v[0] == "lam":
                a = read(v[1], (b,) + v[2])
                continue
            assert v[0] == "pow"
            h = v[1]
            if transfer and not probing:
                result = transport(h, stack)
                if result == loop:
                    return loop
                if result is not None:
                    a, stack = b, result
                    for _ in range(prefix):
                        a = apply(h, a, 3)
                    continue
            # Keep just the outer three calls on an unknown seed.
            a = apply(h, apply(h, apply(h, unknown)))
        return stuck

    def transport(h, stack):
        """Pass the arguments through every copy except the innermost prefix."""
        states = []
        for _ in range(15):
            if len(stack) > 5:
                stack = stack[:5] + (suffix,)
            if stack in states:
                start = states.index(stack)
                period = len(states) - start
                if period in (1, 2):
                    return states[start + (parity - prefix - start) % period]
                return None
            states.append(stack)
            z = chase(h, (hole,) + stack, probing=True)
            if z == loop:
                return loop
            if z[0] != "head" or z[1] != hole:
                return None
            stack = tuple(project(y) for y in z[2])

    def observe(a, stack):
        for _ in range(12):
            z = chase(a, stack)
            if z == loop:
                return "loop"
            if z == stuck:
                return None
            if z[0] == "lam":
                return "shape"
            _, head, args = z
            if head == x:
                return "shape" if args and args[0] != suffix else None
            if head != f:
                return None
            if len(args) != 1:
                return "shape" if suffix not in args[:2] else None
            a, stack = args[0], ()

    try:
        r = read(t, ())
        if why := observe(r, (numeral, f, x)):
            return why
        for i in range(1, 5):
            c = chase(r, (numeral,) * i)
            if c == loop:
                return "probe"
            if c[0] == "lam":
                if c[1] in (numeral, ident):
                    return "bound"
                v = vals[c[1]]
                while v[0] == "pow":
                    v = vals[v[1]]
                if v[0] == "lam" and _obstruction(v[1], float("-inf"), False):
                    return "guard"
    except (Limit, RecursionError):
        return None


def prove(b, **opts):
    a = search(b, 0, **opts)
    if a and (z := search(b, 1, **opts)):
        return f"{a}-{z}"


if __name__ == "__main__":
    import csv
    import sys
    from collections import Counter
    import blc

    for size in (sys.argv[1:] or ("38",)):
        counts = Counter()
        with open(f"results/round514/after520-{size}.csv") as stream:
            for k, s, t in list(csv.reader(stream))[1:]:
                b = blc.parse(s)
                if label := prove(b):
                    counts[label] += 1
                    if size == "38":
                        print(k, label, t)
                    for feature in ("lift", "routes", "transfer"):
                        if not prove(b, **{feature: False}):
                            counts["needs_" + feature] += 1
        print(size, counts, flush=True)
