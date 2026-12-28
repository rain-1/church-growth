"""Literal, closed-head beta checks for the two 61-bit BBλ witnesses.

Run python3 -BO verify_61.py. No project imports, no large numeral expansion.
The unbounded part of the argument is in the accompanying report.
"""

def require(cond, label):
    if not cond:
        raise ValueError(label)


# Positive indices, singletons for binders, pairs for applications.
def parse(bits):
    require(set(bits) <= {"0", "1"}, "non-bit")
    pos = 0

    def go(depth):
        nonlocal pos
        if bits.startswith("00", pos):
            pos += 2
            return (go(depth + 1),)
        if bits.startswith("01", pos):
            pos += 2
            return go(depth), go(depth)
        k = bits.find("0", pos) - pos
        require(0 < k <= depth, "open or truncated term")
        pos += k + 1
        return k

    term = go(0)
    require(pos == len(bits), "trailing bits")
    return term


def encode(t):
    if isinstance(t, int):
        return "1" * t + "0"
    if len(t) == 1:
        return "00" + encode(t[0])
    return "01" + encode(t[0]) + encode(t[1])


def app(f, *args):
    for a in args:
        f = (f, a)
    return f


def closed(t, depth=0):
    if isinstance(t, int):
        return 0 < t <= depth
    return all(closed(child, depth + (len(t) == 1)) for child in t)


def subst(t, arg, index=1):
    # All head redexes have closed arguments. No shift is required.
    if isinstance(t, int):
        if t == index:
            return arg
        return t - (t > index)
    return tuple(subst(child, arg, index + (len(t) == 1)) for child in t)


def step(t):
    require(not isinstance(t, int) and len(t) == 2, "stuck head")
    f, a = t
    if len(f) == 1:
        require(closed(a), "non-closed argument")
        return subst(f[0], a)
    return step(f), a


M = ((app(2, (2, 1)),),)
T = (((app(1, 3, 2, M),),),)
L = (app(1, T, 1, 1),)
U = (app(1, (1, T)),)
SOURCE = ((app(1, 1),), L)
WIKI = ((app(1, 1, 1),), U)


def prefix(bits, source, args):
    t = parse(bits)
    require(t == source and encode(t) == bits and len(bits) == 61, "source")
    goal = app(M, *([M] * 17 + args))
    for k in range(400):
        if t == goal:
            return k
        t = step(t)
    raise ValueError("missed the finite prefix")


NEW_BITS = "0100011010000101011000000001010110111011000000111001110101010"
WIKI_BITS = "0100010110101000011001100000000101011011101100000011100111010"


def trees(leaves):
    """All full binary application trees on this sequence of atomic leaves."""
    if len(leaves) == 1:
        yield leaves[0]
    for i in range(1, len(leaves)):
        for f in trees(leaves[:i]):
            for x in trees(leaves[i:]):
                yield (f, x)


def replace(t, x):
    if isinstance(t, str):
        return x if t == "x" else t
    return tuple(replace(a, x) for a in t)


def show(t):
    return t if isinstance(t, str) else "(" + show(t[0]) + show(t[1]) + ")"


def opening(t, body):
    """Heuristic lead detector. Any cutoff leaves the candidate unclassified."""
    stack = []
    for _ in range(600):
        while isinstance(t, tuple):
            stack.append(t[1])
            t = t[0]
            if len(stack) > 400:
                return
        if t == "L" and stack:
            t = replace(body, stack.pop())
        elif t == "T" and len(stack) >= 3:
            g, f, y = stack.pop(), stack.pop(), stack.pop()
            t = app(y, g, f, "M")
        elif t == "M" and len(stack) >= 2:
            args = list(reversed(stack))
            i = 0
            while i < len(args) and args[i] == "M":
                i += 1
            if (i >= 5 and i < len(args) and args[i] == "T"
                    and all(isinstance(a, str) for a in args[i:])):
                return i + 1, "".join(args[i:])
            if i >= 7:
                return
            f, y = stack.pop(), stack.pop()
            t = app(f, (f, y))
        else:
            return


def discover():
    # (λx.O[x])(λx.B[x,T]), with p and 5-p copies of x and one T in B.
    count = 0
    hits = []
    for p in range(1, 5):
        for outer in trees("x" * p):
            for i in range(6 - p):
                for body in trees("x" * i + "T" + "x" * (5 - p - i)):
                    count += 1
                    result = opening(replace(outer, "L"), body)
                    if result:
                        hits.append((result, show(outer), show(body)))
    print("screened", count, "templates")
    for result, outer, body in sorted(hits, reverse=True):
        print("  ", outer, body, "->", *result)


if __name__ == "__main__":
    discover()
    require(len(encode(T)) == 37 and len(encode(L)) == 51, "costs")
    k = prefix(NEW_BITS, SOURCE, ([T] + [M] * 5) * 3 + [L])
    j = prefix(WIKI_BITS, WIKI, [T] + [M] * 10)
    require((k, j) == (145, 129), "step counts")
    print("literal head beta steps: new", k, "wiki", j)
    body = 1
    for i in range(8):
        require(2 * len(encode((body,))) == 47 * 3**i - 39, "tree size")
        body = app(body, T, body, body)
    print("checked tree lengths for 0 <= q <= 7")
