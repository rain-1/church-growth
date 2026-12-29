"""Reports 449 and 450. Synthesize small reader proofs and two phase schedules.

Certificates justify a sufficient input rule, not normalization of wrapper 136.
One-based de Bruijn syntax follows verify_61.py.
"""
from functools import cache

from gate49 import CHAIN, arrows
from phase_search49 import Slot, atomic, check, nearest, synthesize
from verify_61 import app, closed, encode, parse, require

# B = minor, S = major. The question marks have no hypothesis, even H.
ORDER = "RBSH"
DOMAIN = {"H": "R", "B": "S", "S": "B"}
ACTIONS = {"R": "H", "S": "B", "B": "S"}
ENV = "S??R"  # c, b, u, r


def reader(d):
    """lambda r u. r (u r (lambda b c. d))."""
    return ((app(2, app(1, 2, ((d,),))),),)


def payload(bits):
    t = parse(bits)
    try:
        d = t[0][0][1][1][0][0]
    except (TypeError, IndexError):
        return None
    if t == reader(d):
        return d
    return None


def derive(bits):
    """Search for a derivation tree annotated at every application."""
    d = payload(bits)
    if d is None:
        return None

    @cache
    def go(t, env, target):
        if type(t) is int:
            v = env[t-1]
            return v if v in ORDER[:ORDER.index(target)+1] else None
        if len(t) == 1:
            if target == "R":
                return None
            b = go(t[0], DOMAIN[target]+env, "H" if target == "H" else "R")
            return ("lam", b) if b else None
        for f, a in ACTIONS.items():
            l = go(t[0], env, f)
            if l:
                r = go(t[1], env, a)
                if r:
                    return ("app", f, l, r)
        return None

    try:
        return go(d, ENV, "S")
    finally:
        go.cache_clear()


def replay(bits, proof):
    """Check a supplied certificate without calling the search procedure."""
    d = payload(bits)
    require(d is not None, "outside reader grammar")

    def visit(t, ctx, goal, tree):
        if type(t) is int:
            require(tree == ctx[t-1] and tree in ORDER
                    and ORDER.index(tree) <= ORDER.index(goal), "variable")
        elif len(t) == 1:
            require(isinstance(tree, (list, tuple)) and len(tree) == 2
                    and tree[0] == "lam" and goal in DOMAIN, "abstraction")
            visit(t[0], DOMAIN[goal]+ctx, "H" if goal == "H" else "R", tree[1])
        else:
            require(isinstance(tree, (list, tuple)) and len(tree) == 4
                    and tree[0] == "app" and tree[1] in ACTIONS, "application")
            visit(t[0], ctx, tree[1], tree[2])
            visit(t[1], ctx, ACTIONS[tree[1]], tree[3])

    visit(d, ENV, "S", proof)


@cache
def normal(n, depth=0, neutral=False):
    """All full beta-normal bodies of exactly n bits, without eta."""
    out = []
    if 2 <= n <= depth+1:
        out.append(n-1)
    if n >= 4 and not neutral:
        out.extend((t,) for t in normal(n-2, depth+1))
    for i in range(2, n-3):
        for left in normal(i, depth, True):
            out.extend((left, right) for right in normal(n-2-i, depth))
    return tuple(out)


def census(limit=22):
    totals = [0, 0]
    for n in range(2, limit+1):
        for d in normal(n):
            require(closed(d) and len(encode(d)) == n, "body")
            bits = encode(reader(d))
            proof = derive(bits)
            if proof:
                replay(bits, proof)
                totals[1] += 1
            totals[0] += 1
    return tuple(totals)


# A certificate names a carrier. The proof of d : E(carrier) is then
# syntax-directed. Arrows are pairs. L and A have recursive definitions.
BASE = ("R", "L", "A", "H")
NAMED = {"L": ("A", "R"), "A": ("L", "H")}


@cache
def carriers(size):
    require(type(size) is int and size >= 0, "carrier size")
    if size == 0:
        return BASE
    return tuple((s, t) for i in range(size)
                 for s in carriers(i) for t in carriers(size-1-i))


def arrow(t):
    return t if isinstance(t, tuple) else NAMED.get(t)


@cache
def subtype(s, t):
    if s == t or s == "R" or t == "H" or (s, t) == ("L", "A"):
        return True
    # Structural descent consumes at least one explicit arrow.
    if not isinstance(s, tuple) and not isinstance(t, tuple):
        return False
    a, b = arrow(s), arrow(t)
    return bool(a and b and subtype(b[0], a[0]) and subtype(a[1], b[1]))


def judge(d, s):
    """Bidirectional check on beta-normal bodies. No eta expansion."""
    def go(t, ctx, target):
        if type(t) is tuple and len(t) == 1:
            pair = ("R", "H") if target == "H" else arrow(target)
            return bool(pair and go(t[0], (pair[0],)+ctx, pair[1]))
        args = []
        while type(t) is tuple and len(t) == 2:
            args.append(t[1])
            t = t[0]
        if type(t) is not int:
            return False
        ty = ctx[t-1]
        if ty == "?":
            return False
        for arg in reversed(args):
            pair = ("H", "R") if ty == "R" else arrow(ty)
            if not pair or not go(arg, ctx, pair[0]):
                return False
            ty = pair[1]
        return subtype(ty, target)

    # A direct use of c:V needs no choice of its underlying carrier.
    return go(d, tuple("V??R"), "V" if s == "V" else (s, s))


def discover(bits, limit=2):
    d = payload(bits)
    if d is None:
        return None
    if judge(d, "V"):
        return "V"
    for size in range(limit+1):
        for s in carriers(size):
            if judge(d, s):
                return s
    return None


def verify(bits, witness):
    def decode(s):
        if isinstance(s, (tuple, list)) and len(s) == 2:
            return decode(s[0]), decode(s[1])
        require(s in BASE, "illegal carrier")
        return s

    d = payload(bits)
    s = "V" if witness == "V" else decode(witness)
    require(d is not None and judge(d, s), "invalid reader witness")


def compare(limit=22, budget=2):
    from collections import Counter
    counts = Counter()

    def cost(s):
        return 0 if isinstance(s, str) else 1 + cost(s[0]) + cost(s[1])

    for n in range(2, limit+1):
        for d in normal(n):
            bits = encode(reader(d))
            witness = discover(bits, budget)
            if witness is not None:
                verify(bits, witness)
            counts[bool(derive(bits)), cost(witness) if witness is not None else -1] += 1
    return dict(sorted(counts.items()))


def cuts(word):
    """Unroll two phases and strip lifts to read off the two base obligations."""
    def peel(u):
        for _ in word:
            u = u[0]
        return u

    other = arrows("Mi", tuple(word)+("L", "aj"))
    op = arrows(other, tuple(word)+("L", "ai"))
    face = peel((op, op))
    second = peel(face[0])
    require(face == arrows(other, word[:3]) and second == arrows("Mi", word[:4]),
            "phase shape")
    # The port in face's domain must accept live arguments. Its own
    # domain, and the domain of the room, must map R to R.
    return (face[0][1], face[1], second[1], word[-1])


def split(p):
    """Intersect the necessary slots for the two sufficient proof templates."""
    inner = synthesize(p)
    outer = [CHAIN] * len(inner)
    port, result, room_result, exchange = cuts(tuple(map(Slot, range(len(inner)))))
    # Use the same result in the port and room. The fourth result can
    # always weaken to H. Both phase inputs must support rigid reset.
    for left, right in ((port, "R"), ("H", result), (room_result, "H"),
                        (exchange, "R")):
        for i, xs in atomic(left, right):
            outer[i] = "".join(x for x in outer[i] if x in xs)
            require(outer[i], "empty transport domain")
    clashes = [i for i, (xs, ys) in enumerate(zip(inner, outer), 1)
               if not set(xs).intersection(ys)]
    main, aux = nearest(inner), nearest(outer)
    require(not check(main) and cuts(aux) == ("R", "H", "R", "R"), "replay")
    return main, aux, clashes


if __name__ == "__main__":
    from phase_search49 import boundary

    bits = boundary()[0]
    proof = derive(bits)
    replay(bits, proof)
    print("separator", bits, proof)
    for p in (3, 4, 11, 24):
        print("height", 2*p+2, split(p))
    print("normal bodies, proved", census())
    print("first witness by size", compare())
