"""Report 560. Build a complete basis at 76 bits and S directly at 88."""
from functools import cache
from importlib import import_module
from itertools import permutations

from fold552 import BITS, sk

lc = import_module("paper.93.check")
app, lam = lc.app, lc.lam


def safe(t):
    """Check all application operands, including those underneath lambdas."""
    def scope(u):
        if type(u) is int:
            return {u}
        if len(u) == 1:
            return {j-1 for j in scope(u[0]) if j}
        arg = scope(u[1])
        if len(arg) > 1:
            raise ValueError("two variables in an operand")
        return scope(u[0]) | arg
    try:
        return not scope(t)
    except ValueError:
        return False


@cache
def selectors(bits, arity=0):
    """All normal affine selectors through the requested exact BLC size."""
    out = []
    if 2 <= bits <= arity+1:
        out.append((bits-2, 1 << (bits-2)))
    if bits >= 4:
        for t, mask in selectors(bits-2, arity+1):
            out.append(((t,), mask >> 1))
    for k in range(2, bits-3):
        for f, m in selectors(k, arity):
            if type(f) is tuple and len(f) == 1:
                continue
            for t, v in selectors(bits-2-k, arity):
                if not m & v:
                    out.append(((f, t), m | v))
    return tuple(out)


def shortest(order, target):
    for size in range(4, 17):
        for t, _ in selectors(size):
            if safe(t) and lc.nf(app(t, *order)) == target:
                return t
    raise ValueError("no selector")


def make(order):
    d = shortest(order, "c")
    g = shortest(order, ("b", "c"))
    fields = {"p": 1, "b": 3, "c": (1, d)}
    step = lam(2, app(0, *(fields[i] for i in order)))
    prev, val = 2-order.index("p"), 2-order.index("c")
    end = lam(3, app(5, val, (prev, g)))
    return lam(4, app(3, step, lam(1, 1), end)), d, g


MAKER = make("pbc")[0]


def producer(swap=False):
    """Swapping the last two parameters changes completeness."""
    b, c = (0, 1) if swap else (1, 0)
    step = lam(2, app(0, 1, c+2, (1, lam(3, 0))))
    return lam(4, app(3, step, lam(1, b+1), lam(1, (3, (0, lc.Z)))))


@cache
def alphabet(check=False):
    g = producer()
    bits = lc.blc(g)
    if check:
        print("Basis producer", len(bits), bits)
    assert len(bits) == 76 and safe(g)
    e = lam(3, 1)
    j = lam(3, app(2, (0, 1), 0, 1))
    other = lam(3, app(2, (1, 0), 1, 0))
    assert not safe(j) and not safe(other)
    assert lc.nf((g, lc.Z)) == e
    assert lc.nf((g, lc.church(1))) == lam(3, app(2, 1, 0, 1))
    for n in range(2, 13):
        assert lc.nf((g, lc.church(n))) == j
        assert lc.nf((producer(True), lc.church(n))) == other

    # Trees are built on two single-character leaves, exactly G C0 and G C2.
    def tree(*args):
        return "A" * (len(args)-1) + "".join(args)
    k = tree("0", "0")
    z = tree("2", tree(k, k))
    d = tree("2", z)
    w = tree("2", tree(k, tree("2", k)))

    def h(t):
        return tree("2", tree(k, tree(k, t)))

    def r(t):
        return tree("2", h(h(t)))

    c = tree("2", tree(k, r("2")), k)
    left = lambda t: tree(c, r(t))
    b = tree(c, tree(left(c), left(d)))
    s = tree(b, tree(b, w), tree(b, b, c))

    if not check:
        return {"S": s, "K": k, "A": "A"}

    def verify(code, goal):
        stack = []
        for digit in reversed(code):
            if digit == "A":
                stack.append((stack.pop(), stack.pop()))
            else:
                stack.append((g, lc.church(int(digit))))
        assert len(stack) == 1 and lc.nf(stack[0]) == goal

    for code, goal in [(k, lc.K), (z, lc.Z), (d, lam(2, (0, 1))),
                       (w, lam(2, app(1, 0, 0))), (c, lam(3, app(2, 0, 1))),
                       (b, lam(3, (2, (1, 0)))), (s, lc.S)]:
        verify(code, goal)
    print("Leaves for K and S", k.count("0")+k.count("2"), s.count("0")+s.count("2"))
    return {"S": s, "K": k, "A": "A"}


def compile_basis(word):
    """Prefix SK to prefix application with leaves 0 and 2. No evaluation."""
    sk.validate(word)
    table = alphabet()
    return "".join(map(table.__getitem__, word))


def specialize(tree, forward=False):
    """S is a parameter. Its occurrences are the only open SK leaves."""
    sk.validate(tree)
    stack = []
    for c in reversed(tree):
        if c == "A":
            stack.append((stack.pop(), stack.pop()))
        else:
            stack.append(0 if c == "S" else lc.K)
    body, = stack
    if forward:
        body = body, 1
    return lam(1, (lam(1, body), (MAKER, 0)))


def step_code():
    """Abstract the three variables of the fold step, leaving S as a slot."""
    g = sk.lam("gtx", app("g", app("g", "t", app("x", "S", "K")),
                          sk.lam("a", ("a", "x"))))

    def expand(t):
        if t == sk.I:
            return lc.I
        if t == "K":
            return lc.K
        if t == "S":
            return "s"
        return expand(t[0]), expand(t[1])

    # The free name s under d inner lambdas will have index d.
    def bind(t, d=0):
        if isinstance(t, tuple):
            return tuple(bind(u, d+(len(t) == 1)) for u in t)
        return d if t == "s" else t

    return bind(lc.nf(expand(g)))


def enumerator():
    return lam(1, (lam(1, app(1, step_code(), lc.I, 1, 1)), (MAKER, 0)))


def main():
    assert alphabet(check=True) == alphabet()
    demo = compile_basis("AASKK")
    assert set(demo) == {"A", "0", "2"}
    rows = []
    for letters in permutations("pbc"):
        order = "".join(letters)
        t, d, g = make(order)
        assert safe(t)
        for n in range(2, 13):
            assert lc.nf((t, lc.church(n))) == lc.S
        bits = lc.blc(t)
        rows.append((len(bits), order))
        print(order, lc.blc(d), lc.blc(g), len(bits))
    assert min(rows)[0] == len(lc.blc(MAKER)) == 88
    print("S maker", lc.blc(MAKER))
    assert lc.nf((MAKER, lc.church(1))) != lc.S
    assert not safe(lc.S) and safe(lc.K)
    for target in (lc.K, lc.I, lc.S, lam(3, app(0, 2, 1)), lc.church(3)):
        u = specialize(sk.from_blc(lc.blc(target)))
        assert safe(u)
        for n in (2, 3, 5):
            assert lc.nf((u, lc.church(n))) == target
    direct = specialize(sk.from_blc(BITS), forward=True)
    assert safe(direct)
    print("Generic translation", len(lc.blc(direct)), "bits")
    # Restore S in the open step only. Comparing its normal form is cheap.
    step = lc.nf((lam(1, step_code()), lc.S))
    source = lam(1, app(0, step, lc.I, 0, 0))
    assert lc.blc(source) == BITS
    u = enumerator()
    assert safe(u) and len(lc.blc(u)) == 403
    print("Step translation", len(lc.blc(u)), "bits")
    print(lc.blc(u))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
