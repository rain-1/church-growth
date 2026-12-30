"""Report 581. Recursive binary selection with no quotation or tail counter.

Use Python 3.10+ without -O. The compiler constructs a suffix, never a
large Church input. Run this file to replay the checks and cell census.
"""
from functools import cache
from itertools import product

import blc
from front562 import ATOM, flow
from observe565 import head
from tree570 import D, I, K, S, Z, app, digits, lam, lc, nf, sk, walk

PAIR = lam(3, app(0, 1, 2))
ADVANCE = lam(1, (0, Z))
STEP = lam(3, app(2, app(2, 1, lam(1, (0, 1))), app(0, S, K)))
BITS = "0001010110000110000010010101011000000001011110010111101100001101100101100000000101111010011101000001100000000101101101110101010"
HEADER = "1110100000"


def source(pair=PAIR, advance=ADVANCE, end=0):
    return lam(1, app(0, advance, app(0, STEP, pair, 0, 0), end))


def suffix(b):
    """All positive integers ending with these bits select the SK tree b."""
    sk.validate(b)
    return HEADER + digits(b)


def prefix_cost(n):
    return 8 + 12*n - 3*n.bit_count()


def suffix_cost(bits):
    """Stop at the first exposed lambda of the open payload call.

    D uses the literal inlined abstraction in STEP, as distinct from the
    application D x which costs an additional beta contraction.
    """
    t = "earlier"
    for b in bits:
        t = app(t, S, K) if b == "0" else ((0, t),)
    stack = ["unused"]
    cost = 0
    while stack or len(t) == 2:
        assert type(t) is tuple
        if len(t) == 2:
            stack.append(t[1])
            t = t[0]
        else:
            t = lc.subst(t[0], stack.pop())
            cost += 1
    assert type(t) is tuple
    return cost


def trace(n):
    """Head machine on the literal source with just its last n marked.

    Each binder consumed is one head beta contraction. The marker must
    appear with two operands. No cost is assigned to environment lookup.
    """
    t, env, stack = source(end="end"), (), [(lc.church(n), ())]
    count = 0
    while t != "end":
        if type(t) is int:
            t, env = env[t]
        elif len(t) == 2:
            stack.append((t[1], env))
            t = t[0]
        else:
            assert count < prefix_cost(n)
            t, env = t[0], (stack.pop(),) + env
            count += 1
    assert len(stack) == 2
    return count


@cache
def count(k, depth=1):
    """Count terms in k bits under depth binders, including redexes."""
    if k < 2:
        return 0
    return (int(k-2 < depth) + count(k-2, depth+1)
            + sum(count(i, depth)*count(k-2-i, depth) for i in range(2, k-3)))


@cache
def terms(k, depth=1):
    if k < 2:
        return ()
    result = [k-2] if k-2 < depth else []
    result.extend((body,) for body in terms(k-2, depth+1))
    for i in range(2, k-3):
        result.extend((f, x) for f in terms(i, depth) for x in terms(k-2-i, depth))
    assert len(result) == count(k, depth)
    return tuple(result)


def symbols(t):
    if type(t) is int:
        return set()
    if type(t) is str:
        return {t}
    return set().union(*(symbols(u) for u in t))


def keeps_inputs(t):
    # Sufficient rejection test. Take at most six head contractions,
    # stopping before inspecting under lambdas or under rigid variables.
    stack = []
    for _ in range(6):
        while type(t) is tuple and len(t) == 2:
            t, u = t
            stack.append(u)
        if not stack or type(t) is not tuple:
            break
        t = lc.subst(t[0], stack.pop())
    return symbols(app(t, *reversed(stack))) == {"t", "x"}


def subterms(start, stop):
    # All fields sit under a single numeral binder. Specialize at C_1.
    for cost in range(start, stop+1):
        for raw in terms(cost):
            yield cost, raw, ((raw,), lc.church(1))


def census():
    """Find every local cell interface through 33 bits for the three fields.

    Every head timeout stays in the pool unless an independent flow proof
    rules it out. A fresh success atom stands for each unknown operand.
    """
    total = sum(count(i)*count(j)*count(k) for i in range(2, 30)
                for j in range(2, 32-i) for k in range(2, 34-i-j))
    assert total == 15_792_774
    for _, _, o in subterms(2, 7):
        assert head(o, "s") in [("s", 0), ("lambda", 0)]

    pairs = []
    for cost, raw, p in subterms(2, 23):
        trace_p = head(p, "t", "x")
        if trace_p not in [None, ("lambda", 0)]:
            continue
        if not keeps_inputs(app(p, "t", "x")):
            continue
        if trace_p is None and flow(app(p, ATOM, ATOM), 3):
            continue
        pairs.append((cost, raw, p))

    least = min(row[0] for row in pairs)
    advances = []
    for cost, raw, o in subterms(8, 31-least):
        trace_o = head(o, "s")
        if trace_o is None or (trace_o[0] == "s" and trace_o[1] > 0):
            advances.append((cost, raw, o))

    hits = []
    joint = passed = tried = 0
    for i, a, p in pairs:
        for j, b, o in advances:
            if i+j > 31:
                continue
            joint += 1
            if head(o, app(p, "t", "x")) not in [None, ("t", 0)]:
                continue
            if flow((o, ATOM), 2) or flow((o, app(p, ATOM, ATOM)), 4):
                continue
            passed += 1
            for _, c, e in subterms(2, 33-i-j):
                tried += 1
                read = head(p, "t", "x", e)
                if read is not None and read[0] != "x":
                    continue
                if not flow(app(p, ATOM, ATOM, e), 3):
                    hits.append((a, b, c))
    print("Triples", total, "cell candidates", len(pairs), "minimum", least,
          "advances", len(advances), "joint", joint, "pass", passed,
          "terminals tried", tried, "survivors", len(hits))
    assert hits == [(PAIR, ADVANCE, 0)]


def checks():
    assert blc.parse(BITS) == source() and len(BITS) == 127
    assert nf(app(STEP, "g", "t", "x")) == nf(
        app("g", app("g", "t", (D, "x")), app("x", S, K)))
    assert nf((ADVANCE, app(PAIR, "t", "x"))) == "t"
    assert nf(app(PAIR, "t", "x", "z")) == app("z", "x", "t")
    # Open actions are never evaluated during selection. Give each path
    # a distinct normal form using rigid operators in place of L and D.
    step = lam(3, app(2, app(2, 1, ("D", 0)), ("L", 0)))
    for h in range(6):
        t = app(lc.church(h), step, PAIR, "end", "seed")
        for path in product("LD", repeat=h):
            x = "seed"
            for op in path:
                x = op, x
            assert nf((t, K)) == x
            t = ADVANCE, t
        assert nf(t) == "end"
    for n in list(range(65)) + [127, 128, 255, 256, 464, 940, 3756]:
        assert trace(n) == prefix_cost(n)
    assert nf(walk(HEADER, "x")) == K
    for b, value in [("S", S), ("K", K), ("AASKK", I)]:
        path = suffix(b)
        assert nf(walk(path, "x")) == nf((K, value))
    for n, value, extra in [(464, I, 32), (940, S, 28), (3756, K, 32)]:
        digits_n = bin(n)[2:]
        assert nf(walk(digits_n, "x")) == nf((K, value))
        assert head(source(), lc.church(n), "a", "b", "c", limit=150000) == head(
            value, "a", "b", "c")
        assert 2 + suffix_cost(digits_n) == extra
        print("n", n, "suffix", digits_n, "prefix beta steps", trace(n),
              "weak-head beta steps", trace(n) + extra)
    print("127-bit branch and marked root checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    checks()
    census()
