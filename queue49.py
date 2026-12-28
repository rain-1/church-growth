"""Report 420. Checked compression of feedback row 148 into a prefix queue.

The user-facing functions are check() to verify the raw rules and entrance,
then S and step(ts) to use the queue. A represented prefix always has at
least three additional operands. The proof of this invariant is in the note.
"""
import csv
from functools import cache
from pathlib import Path

from relay49 import contract, lift
from verify_61 import app as apply, encode, parse, require

BITS = "0100010110101000000101011100000011110011101010110"
H = ((apply(2, ((apply(3, (2, 1)),),), 1, 2),),)
# None marks a genuine argument whose syntax the queue deliberately forgets.
PATTERN = (2, 5, 4, None, 6, 8, 8, 8, 9, 8, None, 9, 11, 11, 10, None)
SEED = (2, 5, 7, 15, 18, 20)


def check_source():
    path = Path(__file__).resolve().parent / "results/probe49.tsv"
    with path.open() as stream:
        b = next(r["blc"] for r in csv.DictReader(stream, delimiter="\t")
                 if r["row"] == "148")
    require(b == BITS and len(b) == 49, "source")
    t = parse(b)
    require(encode(t) == b and contract(t, ()) == apply(H, H, H), "launch")
    # Open variables here stand for arbitrary terms by substitution.
    def lift_b(u):
        return ((apply(lift(u, 2), (2, 1)),),)
    x, y, z = 1, 2, 3
    for start, target in [
        (apply(H, x, y), apply(x, lift_b(y), y, x)),
        (apply(lift_b(x), y, z), apply(x, (y, z))),
    ]:
        require(contract(contract(start, (0,)), ()) == target, "operator")


def raw(*, costs=False):
    """Replay only H and unary B at the head. All sharing uses exact interning."""
    nodes = []

    @cache
    def new(tag, *args):
        nodes.append((tag, *args))
        return len(nodes)-1

    def b(x, n=1):
        for _ in range(n):
            x = new("B", x)
        return x

    def cat(t, *args):
        for a in args:
            t = new("@", t, a)
        return t

    def powers(t, ns):
        return cat(*(b(t, n) for n in ns))

    h = new("H")
    c = b(h, 2)
    u = cat(b(c), c, c)
    p = powers(u, [5, 5, 10, 12, 12, 13])
    zed = powers(u, [10, 12, 12, 13, 13, 12])
    r = cat(zed, b(p, 2))
    x0 = cat(c, zed, b(p, 2))
    alpha = cat(r, powers(x0, [4, 7, 12, 12, 11]))

    def q(t):
        return cat(r, cat(powers(x0, [7, 12, 12, 11]), t))

    def tail(t):
        return [None if n is None else b(t, n) for n in PATTERN]

    def replay(seq, goal, moves, expected):
        stack = seq[::-1]
        nh = nb = 0
        for _ in range(moves):
            tag, *args = nodes[stack.pop()]
            if tag == "@":
                stack.extend(reversed(args))
                continue
            require(len(stack) >= 2, "insufficient arguments")
            first, second = stack.pop(), stack.pop()
            if tag == "H":
                stack.extend([first, second, b(second), first])
                nh += 1
            else:
                require(tag == "B", "rigid head")
                stack.extend([cat(first, second), args[0]])
                nb += 1
        require((nh, nb, len(stack)) == expected, "trace counts")
        require(nh > 0 and len(stack) >= len(goal)+3, "missing reserve")
        for i, t in enumerate(goal):
            require(t is None or stack[-1-i] == t, "prefix mismatch")
        return nh, nb, len(stack)

    x, y, z, t, d, e, f = map(new, "xyztdef")
    if costs:
        # Q has one hole t. Count its context with t assigned zero cost.
        @cache
        def size(v):
            tag, *args = nodes[v]
            if tag == "H":
                return len(encode(H))
            if tag == "B":
                return 13 + size(args[0])
            if tag == "@":
                return 2 + size(args[0]) + size(args[1])
            require(v == t, "unexpected size atom")
            return 0
        return size(alpha), size(q(t))
    return {
        "seed": replay([h, h, h], [b(alpha, n) for n in SEED], 30282,
                       (2170, 12993, 4299)),
        "A": replay([alpha, x, y, z, d, e, f], [x, b(y), y, q(x), *tail(z)],
                    3133, (221, 1346, 448)),
        "Q": replay([q(t), x, y, z, d, e, f], [t, x, y, z, *tail(d)],
                    2618, (184, 1125, 375)),
    }


# A token (k, tag, args) denotes k outer B constructors around an expression.
# A j stores a left-associated application with its head in position zero.
# O is an opaque payload. Never branch on its value or treat two O's as equal.
def A(k):
    return k, "A", ()


def Q(x):
    return 0, "Q", (x,)


def app(xs):
    return xs[0] if len(xs) == 1 else (0, "j", tuple(xs))


def B(t, k=1):
    return t[0]+k, t[1], t[2]


def L(t):
    return [(0, "O", ()) if n is None else B(t, n) for n in PATTERN]


def flat(xs):
    while xs[0][1] == "j" and xs[0][0] == 0:
        xs = list(xs[0][2])+xs[1:]
    return xs


def show(t, d=1):
    k, tag, args = t
    text = str(k)+tag
    if not d or not args:
        return text
    return text+"["+" ".join(show(u, d-1) for u in args)+"]"


S = list(map(A, SEED))


def step(ts):
    """Advance a prefix trailed by at least three operands. Fail closed."""
    t, *s = ts
    k, tag, args = t
    require(k >= 0, "negative delay")
    n = k+1
    if tag == "A":
        require(len(s) >= n+2, "short A")
        d, e = s[n:n+2]
        return flat(s[:n]+[B(d), d, Q(app(s[:n]))]+L(e))
    if tag == "Q":
        require(len(s) >= n+3, "short Q")
        d, e, f = s[n:n+3]
        return flat([args[0], app(s[:n]), d, e]+L(f))
    require(tag == "j" and len(s) >= n, "unsupported head or short application")
    return flat(list(args)+[app(s[:n])]+s[n:])


def check():
    check_source()
    return raw()


if __name__ == "__main__":
    print(check())
    state = S
    for _ in range(294549):
        state = step(state)
    print("first delays", [k for k, _, _ in state[:37]])
