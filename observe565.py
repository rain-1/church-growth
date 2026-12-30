"""Observe a closed program on a family of Church inputs. Reports 565–566."""
from collections import Counter, defaultdict, deque
from functools import cache
from pathlib import Path
import csv

import blc
import front562
from sieve561 import affine, contract, lc

BASE = Path(__file__).parent / "results"
ATOM = "z"
BOTTOM = "o"
STAR = "*"


def head(t, *args, limit=2000):
    """Call-by-name machine. Return head kind and remaining stack depth."""
    stack = [(u, ()) for u in args[::-1]]
    env = ()
    for _ in range(limit):
        if type(t) is int:
            t, env = env[t]
        elif type(t) is str:
            return t, len(stack)
        elif len(t) == 2:
            stack.append((t[1], env))
            t = t[0]
        elif not stack:
            return "lambda", 0
        else:
            t, env = t[0], (stack.pop(),) + env
    return None


def generic(t):
    # A lambda before inspecting the argument or a partial Church input.
    ans = head(t, ATOM)
    if ans is not None and (ans[0] == "lambda" or ans[1] < 2):
        return "fixed-head"


def spine(t):
    args = []
    while type(t) is tuple and len(t) == 2:
        args.append(t[1])
        t = t[0]
    return t, args[::-1]


def occurs(t, i=0):
    if type(t) is int:
        return i == t
    return any(occurs(v, i + (len(t) == 1)) for v in t)


def degrees(t, cap=8):
    """Overapproximate the length of the stack on first exposing z in H z.

    Include every source lambda with arbitrary closed captures from the
    machine. A pure Church power cannot add a small positive length once
    n > cap. Zero can only be inherited from a smaller derivation.
    """
    base, shifts = set(), set()

    def inspect(b):
        shift = 0
        while type(b) is tuple and len(b) == 2 and not occurs(b[0]):
            # z appears only in the operand. The operator must first
            # expose a fresh marker, appending its own arguments.
            shift += 1
            b = b[1]
        if not occurs(b):
            return
        if type(b) is tuple and len(b) == 1:
            if shift:
                base.update(range(cap+1))
            return
        f, args = spine(b)
        if f != 0:
            # Unknown interaction with the captured operator.
            base.update(range(cap+1))
        elif shift:
            # More than one nested wrapper? Every one must expose a
            # marker if the wrappers themselves head-expose. But a
            # later wrapper may consume earlier arguments. Use only one.
            if shift > 1:
                base.update(range(cap+1))
            else:
                shifts.add(len(args))
        else:
            base.add(len(args))

    def visit(u):
        if type(u) is tuple:
            if len(u) == 1:
                inspect(u[0])
            for v in u:
                visit(v)

    visit(t)
    for k in range(cap+1):
        if k in base:
            base.update(k+j for j in shifts if k+j <= cap)
    return base


def gap(t, cap=8):
    # Try the source and one parallel pass of disjoint contractions.
    for count, u in enumerate((t, contract(t))):
        missing = set(range(1, cap+1)) - degrees(u, cap)
        if missing:
            return f"arity-{count}-{min(missing)}"


@cache
def free(u):
    if type(u) is int:
        return frozenset([u])
    if u == STAR:
        return frozenset([0, 1])
    if u in (BOTTOM, ATOM):
        return frozenset()
    if len(u) == 1:
        return frozenset(i-1 for i in free(u[0]) if i)
    return free(u[0]) | free(u[1])


def tail(n):
    # λf x.f^n (*(f,x)), where * returns x or f (*(f,x)).
    b = STAR
    for _ in range(n):
        b = 1, b
    return ((b,),)


def flow(t, depth, n, probe, target, budget=22000):
    """Certify absence of a particular observation on all inputs >= n.

    target=None asks whether *any* weak head can be returned. An integer
    asks specifically for the rigid atom with exactly that many arguments.
    Every free variable is represented by a suspended closure address.
    """
    seen, need = set(), set()
    queue = deque()
    edges, back = defaultdict(dict), defaultdict(dict)
    calls, returns = defaultdict(dict), defaultdict(dict)

    def ask(s):
        if s not in need:
            need.add(s)
            queue.append(("need", s, None))

    def known(u, env):
        if type(u) is int:
            return env[u]
        fv = free(u)
        e = tuple(env[i] if i in fv else None for i in range(max(fv, default=-1)+1))
        s = u, e
        if s not in seen:
            seen.add(s)
            if s in need:
                queue.append(("run", s, None))
        return s

    def emit(s, value):
        if value not in returns[s]:
            returns[s][value] = None
            queue.append(("return", s, value))

    def link(s, d):
        if s != d and d not in edges[s]:
            edges[s][d] = back[d][s] = None
            if d in need:
                ask(s)
            for value in returns[s]:
                emit(d, value)

    @cache
    def cut(s, d):
        if s is None or len(s) == 1:
            return s
        if d == 0:
            return (s[0],)
        return s[0], tuple(cut(z, d-1) for z in s[1])

    def act(value, x, s):
        fn, env = value
        if fn == ATOM:
            if target is None or env < target:
                emit(s, (ATOM, 0 if target is None else env+1))
            return
        arg = cut(x, depth)
        link(x, arg)
        link(known(fn[0], (arg,) + env), s)

    def apply(f, x, s):
        if (x, s) not in calls[f]:
            calls[f][x, s] = None
            ask(f)
            for value in returns[f]:
                act(value, x, s)

    root = known(lc.app(t, tail(n), *probe), ())
    ask(root)
    for _ in range(budget):
        if not queue:
            return True
        if len(queue) > budget:
            return False
        mode, s, value = queue.pop()
        if mode == "need":
            for p in back[s]:
                ask(p)
            if s in seen:
                queue.append(("run", s, None))
        elif mode == "run":
            u, e = s
            if u == STAR:
                link(e[0], s)
                apply(e[1], s, s)
            elif u == BOTTOM:
                pass
            elif u == ATOM:
                emit(s, (ATOM, 0))
            elif len(u) == 1:
                emit(s, s)
            else:
                apply(known(u[0], e), known(u[1], e), s)
        else:
            if s == root and (target is None or value == (ATOM, target)):
                return False
            for d in edges[s]:
                emit(d, value)
            for x, d in calls[s]:
                act(value, x, d)
    return False


def prefix_misses(t, n, probe):
    # The only zero-argument target here is the identity on a single atom.
    assert probe == ATOM
    for k in range(n):
        obs = head(t, lc.church(k), ATOM)
        if obs is None or obs == (ATOM, 0):
            return False
    return True


def observe(t, heavy=False):
    for d, n in [(0, 1), (0, 2), (1, 2), (1, 3), (2, 2), (3, 2)]:
        budget = 100000 if heavy else 6000
        if flow(t, d, n, "ooooooo", None, budget):
            return f"strict-{d}-{n}"
        if prefix_misses(t, n, ATOM) and flow(t, d, n, ATOM, 0, budget):
            return f"identity-{d}-{n}"


def binders(t):
    if type(t) is tuple:
        if len(t) == 1:
            yield t[0]
        for child in t:
            yield from binders(child)


def naked(t):
    """Can a binder body be a bare variable without an earlier demand?"""
    def visit(u, forced):
        if type(u) is int:
            return False
        if len(u) == 1:
            body = u[0]
            if type(body) is int:
                return body == 0 or body-1 not in forced
            return visit(body, {i+1 for i in forced})
        f, args = spine(u)
        if type(f) is int:
            # Once f is the marker, none of these operands can be entered.
            return any(visit(a, forced | {f}) for a in args)
        return visit(f, forced) or any(visit(a, forced) for a in args)
    return visit(t, set())


def eraser(u):
    return type(u) is tuple and len(u) == 1 and not occurs(u[0])


def local_rule(b, restricted):
    """Sufficient rules for fast exposure. b is a binder's body."""
    if not occurs(b):
        return "absent"
    if type(b) is tuple and len(b) == 1:
        f, args = spine(b[0])
        if f == 1 and args:
            return "second"
        if (restricted and f == 0 and args
                and all(not occurs(a, 1) for a in args[1:])):
            return "erased"
        return
    f, args = spine(b)
    if f == 0 and args:
        return "first"
    if occurs(f) or not args:
        return
    if (args[0] == 0 and all(not occurs(a) for a in args[1:])
            and (not restricted or all(eraser(a) for a in args[1:]))):
        return "forward"
    if (not restricted and len(args) >= 3 and args[0] == (1,)
            and all(not occurs(a) for a in args[1:-1])
            and (args[-1] == 0 or not occurs(args[-1]))):
        return "protected"


def fast(t, restricted=False):
    return all(local_rule(b, restricted) for b in binders(t))


def misses_k(t):
    # The rules apply to C_n for n >= 1. K z y must return z bare.
    check = head(t, lc.Z, ATOM, "y")
    if check is None or check == (ATOM, 0):
        return
    if fast(t, False):
        return "fast"


def misses_i(t):
    if not naked(t) and prefix_misses(t, 1, ATOM):
        return "bare"
    # The eraser version is used only with an empty probe suffix.
    if prefix_misses(t, 1, ATOM) and fast(t, True):
        return "erasers"


def wash(t):
    # m Δ (m (λ_.D)), with D closed affine. Both the first and all
    # subsequent self-application iterates have affine representatives.
    if type(t) is not tuple or len(t) != 1:
        return
    f, args = spine(t[0])
    if f != 0 or len(args) != 2 or args[0] != ((0, 0),):
        return
    u, rest = spine(args[1])
    if u == 0 and len(rest) == 1 and eraser(rest[0]):
        if affine(rest[0][0]):
            return "affine"


def classify(t, heavy=False):
    return (front562.classify(t) or generic(t) or gap(t) or wash(t)
            or misses_i(t) or misses_k(t) or observe(t, heavy))


def main():
    out = BASE/"choice565"
    out.mkdir(exist_ok=True)
    by_size = defaultdict(Counter)
    with (BASE/"choice561"/"remaining.csv").open() as source, \
            (out/"decisions.csv").open("w") as decisions, \
            (out/"remaining.csv").open("w") as rest:
        rows = csv.DictReader(source)
        write = csv.DictWriter(decisions, rows.fieldnames + ["proof"], lineterminator="\n")
        save = csv.DictWriter(rest, rows.fieldnames, lineterminator="\n")
        write.writeheader()
        save.writeheader()
        for i, row in enumerate(rows):
            t = blc.parse(row["program"])
            bits = int(row["bits"])
            proof = classify(t, True)
            if not proof:
                save.writerow(row)
                print("open", i, bits, row["rank"], flush=True)
            by_size[bits][(proof or "open").split("-")[0]] += 1
            write.writerow(dict(row, proof=proof or "open"))
    for bits, counts in sorted(by_size.items()):
        print(bits, dict(sorted(counts.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
