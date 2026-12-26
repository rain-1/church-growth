"""Two obstruction searches for literal Church output. See report 224."""

from functools import cache

from atlas import numeral
from blc import subst
from symbolic import D, I, app, lam, small


class Limit(Exception):
    """No conclusion."""


class Loop(Exception):
    """A demanded weak-head call re-entered itself."""


@cache
def free(t):
    if type(t) == int:
        return frozenset((t,))
    if app(t):
        return free(t[0]) | free(t[1])
    return frozenset(i - 1 for i in free(t[0]) if i)


class Graph:
    """Intern immutable suspended applications and projected lambda closures."""

    def __init__(self, budget):
        self.keys = {}
        self.nodes = []
        self.heads = []
        self.budget = budget

    def node(self, key):
        if key in self.keys:
            return self.keys[key]
        i = len(self.nodes)
        if i >= self.budget:
            raise Limit
        self.keys[key] = i
        self.nodes.append(key)
        self.heads.append(None if key[0] == "app" else i)
        return i

    def build(self, t, env):
        if type(t) == int:
            return env[t]
        if lam(t):
            live = free(t)
            projected = tuple(v if i in live else None for i, v in enumerate(env))
            return self.node(("lam", t[0], projected))
        return self.node(("app", self.build(t[0], env), self.build(t[1], env)))

    def enter(self, closure, arg):
        _, body, env = self.nodes[closure]
        return self.build(body, (arg,) + env)

    def head(self, i):
        if self.heads[i] == -1:
            raise Loop
        if self.heads[i] is None:
            self.heads[i] = -1
            _, g, a = self.nodes[i]
            h = self.head(g)
            if self.nodes[h][0] == "lam":
                self.heads[i] = self.head(self.enter(h, a))
            else:
                self.heads[i] = self.node(("app", h, a))
        return self.heads[i]

    def read(self, t):
        p = self.build(t, ())
        step = self.node(("f",))
        seed = self.node(("x",))
        for a in (step, seed):
            h = self.head(p)
            if self.nodes[h][0] != "lam":
                return "shape"
            p = self.enter(h, a)
        seen = set()
        while True:
            h = self.head(p)
            if h == seed:
                return len(seen)
            if self.nodes[h][:2] != ("app", step):
                return "shape"
            if h in seen:
                return "infinite-word"
            seen.add(h)
            p = self.nodes[h][2]


def observe(t, n, budget=1024):
    """For a closed t give the index, a refutation, or None on exhaustion."""
    try:
        return Graph(budget).read((t, numeral(n)))
    except Loop:
        return "head-loop"
    except (Limit, RecursionError):
        return None


def atom(t):
    """A positive numeral or A x = x^[r] (λa z. w(x,a) z)."""
    if not lam(t):
        return None
    b = t[0]
    r = 0
    while app(b) and b[0] == 0:
        r += 1
        b = b[1]
    if not lam(b):
        return None
    if not r:
        # Literal C_n, including n=1 but excluding zero.
        u = b[0]
        n = 0
        while app(u) and u[0] == 1:
            n += 1
            u = u[1]
        return n if u == 0 and n else None
    if not lam(b[0]):
        return None
    u = b[0][0]
    order = []
    while app(u) and u[0] in (1, 2):
        order.append(u[0])
        u = u[1]
    if u == 0 and 2 in order and order[-1] == 1:
        return "A", r, tuple(reversed(order))
    return None


def compile_word(t, budget=512):
    """Expand leading let-bindings. Return a product of recognized atoms."""
    def visit(u):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Limit
        if a := atom(u):
            return a
        if not app(u):
            raise Limit
        f, x = u
        if lam(f) and not atom(f):
            # All operands are closed. Bound the raw expansion as well.
            if not small(u, 512):
                raise Limit
            return visit(subst(f[0], x))
        return "product", visit(f), visit(x)

    return visit(t)


def relay(t, n=1, limit=128, width=2048):
    """Search an eager word execution for the two-call induction."""
    try:
        if not relevant(t) or n <= 0:
            return False
        product = compile_word((t, numeral(n)))
        threshold = 2 if single_push(product) else 1

        def apply(w, x):
            nonlocal limit
            while w:
                limit -= 1
                if limit < 0 or len(w) + len(x) > width:
                    raise Limit
                if trapped(w, x, threshold):
                    raise Loop
                h, w = w[0], w[1:]
                if type(h) == int:
                    x = h * x
                elif active(h):
                    _, r, order = h
                    w = r * x + w
                    x = (("B", order, x),)
                else:
                    _, order, k = h
                    x = tuple(u for i in order for u in (x if i == 1 else k))
            return x

        def run(p):
            if type(p) == int or active(p):
                return (p,)
            _, f, x = p
            return apply(run(f), run(x))

        run(product)
    except Loop:
        return True
    except (Limit, RecursionError):
        pass
    return False


def trapped(w, x, threshold):
    """Count only exposed A's, then try one layer of B payloads."""
    pending = sum(map(active, w))
    now = sum(map(active, x))
    if pending and now >= threshold:
        return True
    if pending < 2 or now or not active(w[0]):
        return False
    # The next A dispatches x. Before the second A every B(K) in x
    # releases at least one copy of K, while all other letters preserve
    # every A already released. A positive numeral need not be expanded.
    return sum(sum(map(active, b[2])) for b in x if type(b) == tuple) >= threshold


def relevant(t):
    """Every binder is used, including binders reduced before word search."""
    if type(t) == int:
        return True
    return (app(t) or 0 in free(t[0])) and all(map(relevant, t))


def active(h):
    return type(h) == tuple and h[0] == "A"


def single_push(product):
    if type(product) == int:
        return False
    if active(product):
        return product[1] == 1
    return single_push(product[1]) or single_push(product[2])


def divisible(t, index, prime=3):
    """At prime input, recognize positive numeral trees and divisibility."""
    if t == index:
        return True
    if type(j := atom(t)) == int:
        return j % prime == 0
    if app(t) and divisible(t[0], index, prime) is not None:
        # C_a C_b = C_(b^a) whenever a,b > 0.
        return divisible(t[1], index, prime)
    return None


def triple(t):
    """D (C_j F) forces an infinite sequence whenever 3 divides j > 0."""
    if not lam(t):
        return False
    u = t[0]
    while app(u):
        if u[0] == D and app(u[1]):
            m, f = u[1]
            if (lam(f) and app(f[0]) and f[0][1] == ((0, I), (1,))
                    and divisible(m, 0) and divisible(f[0][0], 1) is not None):
                return True
        u = u[0]
    return False


def swap(t):
    """Recognize T x y = y x (x y) (K y) E(x) with E a positive power."""
    if not (lam(t) and lam(t[0]) and app(t[0][0])):
        return False
    f, e = t[0][0]
    if f != (((0, 1), (1, 0)), (1,)):
        return False
    if e == 1:
        return True
    if not lam(e):
        return False
    z = e[0]
    while app(z) and z[0] == 2:
        z = z[1]
    return z == 0 and e != I


def swap_square(t):
    if not app(t):
        return False
    f, a = t
    return (f == D or f == a) and swap(a)


def tail_square(t):
    """Recognize T x y = x y (y^[l] (x (K x)) y), l >= 1."""
    if not app(t):
        return False
    f, a = t
    if not ((f == D or f == a) and lam(a) and lam(a[0])):
        return False
    u = a[0][0]
    if not (app(u) and u[0] == (1, 0) and app(u[1]) and u[1][1] == 0):
        return False
    b = u[1][0]
    if not (app(b) and b[0] == 0):
        return False
    while app(b) and b[0] == 0:
        b = b[1]
    return b == (1, (2,))


def even(t, family=swap_square):
    """A positive even input to T T produces a self-replenishing demand."""
    if family(t):
        return True
    if not lam(t):
        return False
    u = t[0]
    while app(u):
        if family(u[0]) and divisible(u[1], 0, 2):
            return True
        u = u[0]
    return False


def prove(t):
    """Return a single failure of numericality. A cutoff is inconclusive."""
    if even(t, tail_square):
        return "no", "strict-tail", 2
    if even(t):
        return "no", "even-swap", 2
    if triple(t):
        return "no", "triple-return", 3
    if relay(t):
        return "no", "word-relay", 1
    for n in range(3):
        v = observe(t, n)
        if type(v) == str:
            return "no", "graph-" + v, n
    return None
