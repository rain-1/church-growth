"""Compile any saturated bounded-copying instance into a single diagonal input.

The returned path alternates genuine combinator moves and order projections
(note 361). It is not claimed to be a prefix of the unpruned calculation.
Trees are (label, tuple(children)), as in hydra_stack.
"""
from hydra_stack import at, head, initial, leaf, raw_step, splice


def contains(host, pattern):
    """Root-preserving ordered inclusion with lower labels. Handle shared trees."""
    cache = {}

    def visit(t, p):
        key = (id(t), id(p))
        if key not in cache:
            candidates = iter(t[1])
            cache[key] = t[0] >= p[0] and all(
                any(visit(v, u) for v in candidates) for u in p[1])
        return cache[key]

    return visit(host, pattern)


def limits(tree, d):
    """Return max label, branching degree and deepest depth."""
    if type(d) is not int or d < 1:
        raise ValueError("positive arity needed")
    seen = set()

    def visit(t, k):
        key = id(t), k
        if key in seen:
            return 0, 0, k
        seen.add(key)
        a, children = t
        if type(a) is not int or a < 0 or (k < d and a):
            raise ValueError("unsaturated or invalid label")
        m, w, height = a, len(children), k
        for v in children:
            p, q, j = visit(v, k+1)
            m, w, height = max(m, p), max(w, q), max(height, j)
        return m, w, height

    return visit(tree, 0)


def parameters(tree, d, c, repetitions):
    """Sufficient diagonal input and auxiliary height, with no simulation."""
    if type(c) is not int or c < 2:
        raise ValueError("need two decrement links")
    if type(repetitions) is not int or repetitions < 1:
        raise ValueError("need a positive repetition bound")
    m, width, height = limits(tree, d)
    h = max(1, height-d)
    return max(2, m+h, width+1, repetitions), h


def project(t, path, u):
    if not contains(at(t, path), u):
        raise ArithmeticError("invalid projection")
    return splice(t, path, (u,))


def replay(tree, d, c, repetitions):
    """Check all projections, returning the chosen input and raw step count."""
    n, h = parameters(tree, d, c, repetitions)
    t = initial(n, d)
    count = 0

    def fire():
        nonlocal t, count
        t, _ = raw_step(t, d, c, n)
        count += 1

    # Go down h levels. Keep just the first two links and a terminal zero.
    for i in range(h):
        path = head(t)
        fire()
        t = project(t, path+(0, 0), leaf(0))
        fire()
        # At this point the retained link has n copies of the next label.
        p = at(t, path)
        if p[0] != n-i-1 or p[1] != (leaf(n-i-1),)*n:
            raise ArithmeticError("lost link while growing the spine")

    # Bubble up. Spend the rightmost child to repeat the whole residual parent.
    # After each step, the last n siblings all have the desired lower levels.
    for k in range(d+h, 1, -1):
        p = head(t)[:k]
        t = project(t, p, leaf(0))
        fire()
    if not contains(t, tree):
        raise ArithmeticError("final embedding failed")
    return n, count


def _full(d, m, w, h):
    # A perfect tree of depth d+h, shared to avoid materializing w**(d+h) nodes.
    t = leaf(m)
    for k in reversed(range(d+h)):
        t = (m if k >= d else 0), (t,)*w
    return t


def check():
    count = 0
    for d in range(2, 7):
        for c in range(2, 6):
            for m in (0, 1, 3, 5):
                for w in (1, 2, 4):
                    for h in range(1, 6):
                        t = _full(d, m, w, h)
                        for b in (1, 9):
                            n, length = replay(t, d, c, b)
                            if (n, length) != (max(2, m+h, w+1, b), 3*h+d-1):
                                raise ArithmeticError("wrong certificate size")
                            count += 1
    print(count, "perfect-tree projections")
    print("depth 8, arity 4, labels through 4, width 7, repeat bound 5:",
          replay(_full(4, 4, 7, 4), 4, 2, 5))


def fan_capacity(i):
    if type(i) is not int or i < 0:
        raise ValueError("nonnegative label needed")
    a = 2
    for _ in range(i):
        a = 1+a*(a-1)
    return a


def offset(n):
    if type(n) is not int or n < 1:
        raise ValueError("positive fan width needed")
    a = 2
    i = 0
    while a < n:
        a = 1+a*(a-1)
        i += 1
    return i


def weight(t):
    memo = {}

    def visit(u):
        if id(u) not in memo:
            memo[id(u)] = 1 + sum(visit(v) for v in u[1])
        return memo[id(u)]

    return visit(t)


class Binary:
    """A checker with only two primitives: a binary raw move and pruning."""

    def __init__(self, d, c, start):
        if min(d, c) < 2:
            raise ValueError("need two arguments and two copies")
        self.d, self.c = d, c
        self.tree = start
        self.steps = self.credit = 0

    def prune(self, path, u):
        self.credit += weight(at(self.tree, path))-weight(u)
        self.tree = project(self.tree, path, u)

    def step(self):
        self.tree, saved = raw_step(self.tree, self.d, self.c, 2)
        if saved:
            raise ArithmeticError("the simulation never needs an outer save")
        self.steps += 1

    def fan(self, n):
        """Replace head by a fan of exactly n. Never enumerate extra copies."""
        p = head(self.tree)
        i = offset(n)
        if len(p) < self.d or at(self.tree, p)[0] < i:
            raise ValueError("fan has insufficient height or depth")
        base = p[:-2]
        a, children = at(self.tree, base)
        b, wait = children[-1]
        parent = b, wait[:-1]
        self.prune(p, leaf(i))
        self.step()
        if i == 0:
            if n == 1:
                self.prune(base, (a, children[:-1]+(parent,)))
        else:
            # Keep two links. The inner produces q siblings at the outer.
            cap = fan_capacity(i-1)
            q = (n-1+cap-2)//(cap-1)
            self.prune(p+(0,), leaf(i-1))
            self.fan(q)
            spare = n-1
            for _ in range(q):
                take = min(cap-1, spare)
                self.fan(take+1)
                # Keep the last residual intact. Restore earlier ones to
                # their original child list, before any links were added.
                root, xs = at(self.tree, base)
                self.prune(base, (root, xs[:-take-1]+(parent,)*take+xs[-1:]))
                spare -= take
        if at(self.tree, base) != (a, children[:-1]+(parent,)*n):
            raise ArithmeticError("bad fan projection")

    @staticmethod
    def pad(t, d, i):
        def lift(u):
            return u[0]+i, tuple(lift(v) for v in u[1])
        t = lift(t)
        for _ in range(d):
            t = (0, (t,))
        return t

    @classmethod
    def diagonal(cls, n, d=4, c=2):
        """Prepare the lifted initial state for a variable-base simulation."""
        i = offset(n)
        b = cls(d, c, initial(n+d+i, d))
        for _ in range(d):
            path = head(b.tree)
            j = at(b.tree, path)[0]
            b.step()
            b.prune(path+(0,), leaf(j-1))
        b.prune((), cls.pad(initial(n, d), d, i))
        return b

    def simulate(self, t, n):
        """Simulate one move of the constant-n target. Return its next tree."""
        i = offset(n)
        if self.tree != self.pad(t, self.d, i):
            raise ValueError("wrong source encoding")
        u, saved = raw_step(t, self.d, self.c, n)
        k = self.credit
        if at(t, head(t))[0]:
            self.step()
        else:
            self.fan(n)
        self.prune((), self.pad(u, self.d, i))
        if self.credit-k < (n-1)*saved:
            raise ArithmeticError("missing save credit")
        return u, saved

    def terminal(self, n):
        if self.tree != self.pad(leaf(0), self.d, offset(n)):
            raise ValueError("target still running")
        k = self.credit
        self.fan(n)
        self.prune((), initial(0, self.d-1))
        if self.credit-k < n-1:
            raise ArithmeticError("missing terminal credit")


def binary_check():
    tests = moves = 0
    widths = list(range(1, 50)) + [100, 511, 1807, 1808]
    for d, c in ((2, 2), (3, 2), (4, 2), (4, 3), (5, 2)):
        for n in (widths if d == 4 and c == 2 else widths[:30]):
            # A nonempty residual must survive every fan, in order.
            t = (0, ((0, (leaf(4), leaf(offset(n)))),))
            for _ in range(d-2):
                t = (0, (t,))
            b = Binary(d, c, t)
            b.fan(n)
            tests += 1
        for n in range(2, 10):
            b = Binary.diagonal(n, d, c)
            t = initial(n, d)
            for _ in range(12):
                if not t[1]:
                    break
                t, _ = b.simulate(t, n)
                moves += 1
            for a in range(1, d+1):
                t = initial(0, a)
                z = Binary(d, c, Binary.pad(t, d, offset(n)))
                z.simulate(t, n)
                moves += 1
            z = Binary(d, c, Binary.pad(leaf(0), d, offset(n)))
            z.terminal(n)
    print(tests, "binary fans;", moves, "lifted moves")


def alternating(m):
    """Two sibling lists giving 2m immediate alternating exposures."""
    if type(m) is not int or m < 1:
        raise ValueError("positive supply needed")
    t = (0, (leaf(1),)*(m+1))
    t = 0, ((0, (t,)),)
    t = (0, (leaf(1),)*m+(t,))
    for _ in range(3):
        t = 0, (t,)
    n, _ = replay(t, 4, 2, 2)
    for j in range(2*m+1):
        p = head(t)
        if len(p) != 7+3*j or at(t, p) != leaf(1):
            raise ArithmeticError("wrong exposure")
        if any(at(t, p[:i])[0] for i in range(len(p))):
            raise ArithmeticError("nonzero ancestor")
        if j != 2*m:
            t, _ = raw_step(t, 4, 2, n)
    return n


def actual_cycle(n=4, d=4, c=2):
    """Selected observations forced on a terminating run at n >= d."""
    if not 2 <= c <= d-2 or n < d:
        raise ValueError("need 2 <= c <= d-2 and n >= d")
    period = c+d
    history = d-c-1+period*(n-2)
    t = initial(n, d)
    edges = []

    def window(t, path):
        depth = len(path)
        a = tuple(at(t, path[:k])[0] for k in range(max(0, depth-history), depth+1))
        return depth % period, (0,)*(history+1-len(a))+a

    def wait(t, depth, b, expose=0):
        p = head(t)[:depth]
        if len(p) != depth or at(t, p)[0] < b:
            raise ArithmeticError("missing forced position")
        if expose:
            for a in range(at(t, p)[0], b, -1):
                edges.append((window(splice(t, p, (leaf(a),)), p),
                              window(splice(t, p, (leaf(a-1),)), p)))
        selected = splice(t, p, (leaf(b),))
        after, _ = raw_step(selected, d, c, n)
        if expose:
            target = head(after)[:depth+expose]
            if len(target) != depth+expose or not at(after, target)[0]:
                raise ArithmeticError("missing exposed positive")
            edges.append((window(selected, p), window(after, target)))
        return after

    for j in range(d-1):
        t = wait(t, d+j, d-j)
        t = wait(t, d+j+2, 0)
        if j == 0:
            t = wait(t, d+1, 0)
    first = 2*d-1
    for depth in range(first, period+1, -1):
        t = wait(t, depth, 0)
    for i in range(n-1):
        depth = first+i*period
        t = wait(t, depth, 1, c+1)
        t = wait(t, depth+c+1, 1, d-1)
    if len(edges) != d*(n-1) or edges[-d][0] != edges[-1][1] or any(
            x[1] != y[0] for x, y in zip(edges, edges[1:])):
        raise ArithmeticError("missing forced priority cycle")
    return edges[-d:]


if __name__ == "__main__":
    print('forced cycle at four', actual_cycle())
    for n in range(5, 17):
        actual_cycle(n)
    for d in range(4, 11):
        for c in range(2, d-1):
            actual_cycle(d, d, c)
    check()
    binary_check()
    print('alternation inputs', [alternating(m) for m in range(1, 13)])
