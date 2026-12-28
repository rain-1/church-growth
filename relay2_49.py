"""Report 416. Detect forced relays, accumulated padding and threaded launches.

    python3 -BO relay2_49.py
    python3 -BO relay2_49.py ../lambweh/results/halting/remaining49.csv

No solver or input-specific divergence oracle. The inductions are handwritten.
"""
import csv
from collections import Counter, deque
from pathlib import Path
import sys

from verify_61 import app, closed, encode, parse, require

ROOT = Path(__file__).resolve().parent
I = (1,)


def power(x, n, seed):
    for _ in range(n):
        seed = (x, seed)
    return seed


def relay(n):
    return ((app(2, 1, (power(2, n, (3,)), 1)),),)


def padding(d, m):
    q = d+1
    for _ in range(d):
        q = (q,)
    return ((app(1, app(1, 2, ((2, q),)), *([I]*m)),),)


def thread(v):
    require(closed(v), "closed thread")
    return ((app(1, 2, v),),)


X = (app(1, ((app(1, ((app(1, 2, 5),),)),),), 1),)


def spine(t):
    xs = []
    while isinstance(t, tuple) and len(t) == 2:
        t, x = t
        xs.append(x)
    return t, xs[::-1]


def shift(t, n, bound=0):
    if isinstance(t, int):
        return t+n if t > bound else t
    return tuple(shift(a, n, bound+(len(t)==1)) for a in t)


def subst(t, x, i=1):
    if isinstance(t, int):
        return shift(x, i-1) if t == i else t - (t > i)
    return tuple(subst(y, x, i+(len(t)==1)) for y in t)


def head(t):
    f, xs = spine(t)
    require(xs and isinstance(f, tuple), "head redex")
    return app(subst(f[0], xs[0]), *xs[1:])


def arity_h(t):
    if not (isinstance(t, tuple) and len(t) == 1 and isinstance(t[0], tuple)
            and len(t[0]) == 1):
        return 0
    body = t[0][0]
    if not (isinstance(body, tuple) and len(body) == 2 and body[0] == (2, 1)
            and isinstance(body[1], tuple) and len(body[1]) == 2):
        return 0
    v = body[1][0]
    n = 0
    while isinstance(v, tuple) and len(v) == 2 and v[0] == 2:
        v = v[1]
        n += 1
    return n if n and t == relay(n) else 0


def word(t):
    """Recognize a word in x -> H_n x, x -> lambda z.x(x z) on a bare H_j."""
    letters = []
    last_h = 0
    squares = 0
    while True:
        j = arity_h(t)
        if j:
            return j, letters, last_h, squares
        if isinstance(t, int):
            return
        if len(t) == 2 and arity_h(t[0]):
            last_h = arity_h(t[0])
            squares = 0
            letters.append("h")
            t = t[1]
        elif len(t) == 1 and isinstance(t[0], tuple) and len(t[0]) == 2:
            x, y = t[0]
            if y != (x, 1) or not closed(x):
                return
            squares += 1
            letters.append("s")
            t = x
        else:
            return


def demanded(t, index=1):
    """Find the selected bare variable under lambdas and rigid spines."""
    if isinstance(t, int):
        return t == index
    if len(t) == 1:
        return demanded(t[0], index+1)
    f, xs = spine(t)
    return (isinstance(f, int) and f < index
            and any(demanded(x, index) for x in xs))


def lifted_argument(t, b):
    # b is a lift, so b itself or lambda z.b J[z] with J demanding z.
    if t == b:
        return True
    if not (isinstance(t, tuple) and len(t) == 1):
        return False
    h, ys = spine(t[0])
    return h == shift(b, 1) and len(ys) == 1 and demanded(ys[0], 1)


def returns(t, b=1, strict=False):
    """Find a demanded b P Q where Q is again a lift."""
    if isinstance(t, int):
        return False
    if len(t) == 1:
        return returns(t[0], b+1, True)
    h, xs = spine(t)
    if h == b:
        if len(xs) == 2 and strict and lifted_argument(xs[1], b):
            return True
        return len(xs) == 1 and returns(xs[0], b, True)
    return isinstance(h, int) and h < b and any(returns(x, b, True) for x in xs)


def shape_f(f):
    if not (isinstance(f, tuple) and len(f) == 1 and isinstance(f[0], tuple)
            and len(f[0]) == 1):
        return
    body = f[0][0]
    if demanded(body, 2) and returns(body):
        return "lift"
    h, xs = spine(body)
    if h != 1 or len(xs) < 2 or not all(a == I for a in xs[1:]):
        return
    h, ys = spine(xs[0])
    if h != 1 or len(ys) != 2 or ys[0] != 2:
        return
    r = ys[1]
    if not (isinstance(r, tuple) and len(r) == 1 and isinstance(r[0], tuple)
            and len(r[0]) == 2):
        return
    d, q = 0, r[0][1]
    while isinstance(q, tuple) and len(q) == 1:
        d += 1
        q = q[0]
    m = len(xs)-1
    if d and f == padding(d, m):
        return d, m


def captured(f, k):
    value = k+1
    for _ in range(k):
        value = (value,)
    return ((f, value),)


def theorem(f, xs):
    if not xs or isinstance(f, int):
        return
    n = arity_h(f)
    if n and (len(xs) == 1 or isinstance(spine(xs[1])[0], int)):
        witness = word(xs[0])
        if witness:
            j, letters, last_h, i = witness
            # Strip to the innermost H_k, then its first operand is S^i(H_j).
            # Only these trailing squares compose as H_j iterated 2^i times.
            k = last_h or n
            if k >= 2 or i >= 1:
                return "relay", n, j, "".join(letters)
    if len(xs) >= 2 and (shape := shape_f(f)):
        if shape == "lift":
            if len(xs) == 2 and lifted_argument(xs[1], f):
                return ("lift",)
        else:
            d, m = shape
            if xs[1] == f:
                return "padding", d, m
            if xs[1] == captured(f, d):
                return "successor", d, m
    if f == X:
        a, k = xs[0], 0
        while a != X:
            if not (isinstance(a, tuple) and len(a) == 1 and isinstance(a[0], tuple)
                    and len(a[0]) == 1 and isinstance(a[0][0], tuple)
                    and len(a[0][0]) == 2 and a[0][0][0] == (1, 2)):
                return
            a = a[0][0][1]
            k += 1
        return "thread", k


def prove(t, budget=32, cap=1500):
    """Only descend into a binder with no stack or an argument of a rigid head."""
    todo = deque([(t, ())])
    for _ in range(budget):
        if not todo:
            break
        t, path = todo.popleft()
        if len(encode(t)) > cap:
            continue
        f, xs = spine(t)
        witness = theorem(f, xs)
        if witness:
            return path, witness
        if isinstance(f, int):
            for i, a in enumerate(xs):
                todo.append((a, path+(i,)))
        elif not xs:
            todo.append((f[0], path+("b",)))
        else:
            todo.append((head(t), path+("h",)))


def replay(t, proof):
    path, witness = proof
    for op in path:
        h, xs = spine(t)
        if op == "b":
            require(not xs and isinstance(h, tuple), "binder")
            t = h[0]
        elif op == "h":
            t = head(t)
        else:
            require(isinstance(h, int) and 0 <= op < len(xs), "rigid argument")
            t = xs[op]
    require(theorem(*spine(t)) == witness and witness, "final lemma")


def checks():
    # Test the H K_x y identity with two distinct free variables.
    for n in range(1, 10):
        t = app(relay(n), (2,), 2)
        for _ in range(3):
            t = head(t)
        require(t[0] == 1 and head(t[1]) == (1, 2), "square")
    a = X
    for i in range(12):
        t = (X, a)
        for _ in range(6+4*i):
            t = head(t)
        a = thread(a)
        require(t == (X, a), "thread step")
    for d in range(1, 5):
        for m in range(4):
            f = padding(d, m)
            require(theorem(f, [1, f]) and theorem(f, [1, captured(f, d)]), "launch")
            for i in range(5):
                r = f if i == 0 else captured(f, d*i)
                # R_i (K^d z) reduces to F (K^(d*(i+1)) z).
                arg = captured(f, d)[0][1]
                q = (r, arg)
                require((head(q) if i else q) == captured(f, d*(i+1))[0], "next")
    f = padding(1, 0)
    require(not theorem(f, [1, f, I]), "unsafe suffix")
    require(not theorem(relay(1), [relay(1)]), "short word")
    require(not theorem(relay(2), [(relay(1), relay(2))]), "short innermost relay")
    for j in (1, 2, 3):
        t = relay(j)
        for i in range(4):
            for k in (1, 2, 3):
                ok = k * 2**i >= 2
                require(bool(theorem(relay(k), [t])) == ok, "square depth")
                u = (relay(k), t)
                deep = ((u, (u, 1)),)
                require(bool(theorem(relay(3), [deep])) == ok, "strip to last h")
            t = ((t, (t, 1)),)
    require(not prove(((I,), (X, X))), "erased tail")
    require(not prove((relay(2), I)), "not a word")


def whnf_steps(t):
    for n in range(200):
        if len(t) == 1:
            return n
        t = head(t)
    raise ValueError("unverified head verdict")


def scan(path, probes=False):
    found, examined = {}, 0
    with open(path) as src:
        head_row = src.readline()
        src.seek(0)
        rows = csv.DictReader(src, delimiter="\t" if "\t" in head_row else ",")
        for r in rows:
            if r.get("full", "unknown") != "unknown":
                continue
            b = r.get("blc", r.get("input"))
            t = parse(b)
            examined += 1
            if p := prove(t):
                replay(t, p)
                require(b not in found, "duplicate source")
                found[b] = p
                print(b, *p, ("probe", r["probe"], "head", whnf_steps(t)) if probes else "")
    if probes:
        require(Counter(p[1][0] for p in found.values()) ==
                {"lift": 1, "relay": 3, "thread": 1, "padding": 1}, "probe counts")
    print(path, examined, len(found), Counter(p[1][0] for p in found.values()), file=sys.stderr)
    return found


if __name__ == "__main__":
    checks()
    scan(ROOT / "results/open49.tsv", True)
    for path in sys.argv[1:]:
        scan(path)
