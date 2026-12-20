"""Adapted from rain-1/lambweh at 4fad227. See report 154."""

from functools import cache

from blc import encode, parse, subst
from symbolic import replace as beta


def bounded(t):
    todo = [t]
    for _ in range(1000):
        if not todo:
            return True
        x = todo.pop()
        if type(x) is tuple:
            todo.extend(x)
    return False


def forced(t):
    # Any prefix of the spine must reach WHNF. For a function whose
    # body starts with its parameter, the first argument must too.
    while type(t) is tuple and len(t) == 2:
        f, x = t
        if type(f) is tuple and len(f) == 1:
            body = f[0]
            while type(body) is tuple and len(body) == 2:
                body = body[0]
            if body == 0:
                yield x
                yield from forced(x)
        t = f
        yield t


def split(t):
    args = []
    while isinstance(t, tuple) and len(t) == 2:
        args.append(t[1])
        t = t[0]
    return t, args[::-1]


def apply(t, args):
    for x in args:
        t = (t, x)
    return t


# Distinct atoms represent arbitrary closed terms. Never evaluate an atom.
X, Y, Z = -1, -2, -3


def reductions(t, limit=24):
    for step in range(limit + 1):
        if not bounded(t):
            break
        yield step, t
        f, args = split(t)
        if isinstance(f, int) or not args:
            break
        t = apply(subst(f[0], args[0]), args[1:])


def reaches(t, target):
    return next((i for i, u in reductions(t) if u == target), None)


def trace(t, n):
    for _, u in reductions(t, n - 1):
        yield u


def weight(term):
    """Return None if some occurrence lacks the required application depth."""

    def visit(t, path, binders):
        if isinstance(t, int):
            if path >= binders[t]:
                raise ValueError
            return 0
        if len(t) == 1:
            return 1 + visit(t[0], path + 1, (path + 1,) + binders)
        return max(0, max(visit(x, path - 1, binders) for x in t) - 1)

    try:
        return visit(term, 0, ())
    except ValueError:
        return None


def contractions(t):
    if isinstance(t, int):
        return
    if len(t) == 2 and type(t[0]) is tuple and len(t[0]) == 1:
        yield beta(t[0][0], t[1])
    for i, x in enumerate(t):
        for y in contractions(x):
            yield t[:i] + (y,) + t[i + 1 :]


def internal(t):
    # Search a short path of internal contractions in a demanded subterm.
    # A head step must already have been paid for.
    for i, u in enumerate(trace(t, 5)):
        if i:
            for d in range(1, 7):
                candidates = [v for v in contractions(u) if bounded(v)]
                if not candidates:
                    break
                u = min(candidates, key=lambda v: len(encode(v)))
                if t == u or t in forced(u):
                    return {"rule": "internal", "before": i, "contractions": d}
    seen = set()
    queue = []
    for i, u in enumerate(trace(t, 6)):
        if i:
            queue.append((u, i, 0))
    for u, i, d in queue:
        if u in seen:
            continue
        seen.add(u)
        if t == u or t in forced(u):
            return {"rule": "internal", "before": i, "contractions": d}
        if d < 4 and len(queue) < 1500:
            for v in contractions(u):
                if bounded(v) and v not in seen:
                    queue.append((v, i, d + 1))


class Trees:
    def __init__(self):
        self.ids = {}
        self.nodes = []
        self.scope = []

    def intern(self, node):
        if node not in self.ids:
            if len(self.nodes) >= 100000:
                raise OverflowError
            if type(node) == int:
                depth = node + 1
            elif len(node) == 1:
                depth = max(0, self.scope[node[0]] - 1)
            else:
                depth = max(self.scope[node[0]], self.scope[node[1]])
            self.scope.append(depth)
            self.ids[node] = len(self.nodes)
            self.nodes.append(node)
        return self.ids[node]

    def build(self, t):
        if type(t) == int:
            return self.intern(t)
        return self.intern(tuple(self.build(x) for x in t))

    def substitute(self, body, arg):
        # All head arguments are closed.
        @cache
        def walk(i, d):
            # All indices are bound locally. Skip even enormous closed operands.
            if self.scope[i] <= d:
                return i
            t = self.nodes[i]
            if type(t) == int:
                if t == d:
                    return arg
                return self.intern(t - 1) if t > d else i
            if len(t) == 1:
                return self.intern((walk(t[0], d + 1),))
            return self.intern((walk(t[0], d), walk(t[1], d)))

        return walk(body, 0)


def replay(bits, erase=False, limit=30000):
    trees = Trees()
    nodes = trees.nodes
    seen = {}
    active = []
    memo = {}
    stack = []
    clean = {}

    def simplify(i):
        # Only for closed terms. Stop at lambdas.
        if not erase or i in clean:
            return clean.get(i, i)
        u = nodes[i]
        v = i
        if len(u) == 2:
            f, a = map(simplify, u)
            if len(nodes[f]) == 1:
                # Only erase if the abstraction actually discards its input.
                if trees.substitute(nodes[f][0], a) == nodes[f][0]:
                    v = simplify(trees.substitute(nodes[f][0], a))
                else:
                    v = trees.intern((f, a))
            else:
                v = trees.intern((f, a))
        clean[i] = v
        return v

    t = trees.build(parse(bits))
    try:
        for step in range(limit + 1):
            t = simplify(t)
            while len(nodes[t]) == 2:
                t, x = nodes[t]
                stack.append(x)
            if not stack:
                return
            key = t, stack[-1]
            while active and active[-1][0] > len(stack):
                _, past = active.pop()
                del seen[past]
            if key in seen:
                i, height = seen[key]
                return {
                    "rule": "deep_pump",
                    "steps": step,
                    "start": i,
                    "growth": len(stack) - height,
                    "erase": erase,
                    "nodes": len(nodes),
                }
            seen[key] = (step, len(stack))
            active.append((len(stack), key))
            if key not in memo:
                memo[key] = trees.substitute(nodes[t][0], stack[-1])
            stack.pop()
            t = memo[key]
    except (OverflowError, RecursionError):
        return


def atoms(t):
    if isinstance(t, int):
        return {t} if t < 0 else set()
    return set().union(*(atoms(x) for x in t))


def layers(bits):
    for initial, t in reductions(parse(bits), 6):
        if len(t) != 2 or t[0] != t[1]:
            continue
        f = t[0]
        for outer, u in reductions((f, X)):
            # F X -> X (X G(X))
            if not outer or not isinstance(u, tuple) or len(u) != 2 or u[0] != X:
                continue
            v = u[1]
            if not isinstance(v, tuple) or len(v) != 2 or v[0] != X:
                continue
            g = v[1]
            for discard, h in reductions((g, Y)):
                if not discard or Y in atoms(h):
                    continue
                for push, w in reductions((h, Z)):
                    op, args = split(w)
                    if op != X or len(args) < 2 or args[0] != Z:
                        continue
                    c = args[1]
                    if atoms(c) != {Z} or any(a != c for a in args[2:]):
                        continue
                    pop = reaches((c, Y), Z)
                    remove = reaches((f, c), Z)
                    if pop and remove:
                        return {
                            "rule": "layers",
                            "steps": initial,
                            "outer": outer,
                            "discard": discard,
                            "push": push,
                            "pop": pop,
                            "remove": remove,
                            "width": len(args) - 1,
                        }


def profile(word):
    need = extra = 0
    for letter in word:
        r, s = (0, 1) if letter is None else profile(letter)
        need = max(need, r + (letter is not None) - extra)
        extra += s
    return need, extra


def strip(word):
    if any(x is None for x in word):
        raise ValueError
    return tuple(y for x in word for y in x)


def invariant(word):
    fs = [i for i, c in enumerate(word) if c is None]
    if len(fs) < 2:
        return
    a, b = fs[-2:]
    p, q, r = word[:a], word[a + 1 : b], word[b + 1 :]
    u, d = strip(q), strip(strip(r))
    if not u or not d:
        return
    stats = [list(profile(v)) for v in [p, u, d, word]]
    if stats[0][0] == 0 and stats[0][1] >= 2 and all(r <= 2 for r, s in stats):
        return stats


def composition(term, f):
    # A word is a sequence of F (None) and boxed nonempty words.
    fuel = 60

    def act(w, y):
        nonlocal fuel
        for c in reversed(w):
            fuel -= 1
            if fuel < 0:
                raise ValueError
            if c is None:
                y = act(y, (y,))
            else:
                y = c + y
        return y

    def translate(t):
        if t == f:
            return (None,)
        if len(t) != 2:
            raise ValueError
        return act(translate(t[0]), translate(t[1]))

    try:
        left = translate(term[0])
        right = translate(term[1])
        # At the root only, evaluate a suffix of the operator word.
        for c in reversed(left[1:]):
            right = act((c,), right)
        if left[0] is not None:
            return
        return invariant(right)
    except ValueError:
        return


def reserve(bits):
    for steps, t in reductions(parse(bits), 5):
        f, args = split(t)
        if not args:
            continue
        for outer, u in reductions((f, X)):
            op, a = split(u)
            if not outer or op != X or len(a) not in (1, 2):
                continue
            inner = ((a[0], Y), Z)
            if len(a) == 2 and args[0] == f and (k := reaches(inner, (X, (X, Y)))):
                return {"rule": "cascade", "steps": steps, "outer": outer, "inner": k}
            if len(a) == 1 and (k := reaches(inner, (X, (Y, Z)))):
                stats = composition(t, f)
                if stats:
                    return {
                        "rule": "reserve",
                        "steps": steps,
                        "outer": outer,
                        "inner": k,
                        "stats": stats,
                    }


def triangular(bits):
    # X_i = C^i(F), C(t)=F(K t), K t=λz.t for closed t.
    for steps, t in reductions(parse(bits), 6):
        f, args = split(t)
        if len(args) < 2:
            continue
        u = (X, Y)
        inner = reaches(((f, X), Y), (u, (u, (Y,))))
        if not inner:
            continue

        def index(x, f=f):
            n = 0
            while x != f:
                if (
                    type(x) != tuple
                    or len(x) != 2
                    or x[0] != f
                    or type(x[1]) != tuple
                    or len(x[1]) != 1
                ):
                    return None
                x = x[1][0]
                n += 1
            return n

        i, j = map(index, args[:2])
        if i is not None and j is not None:
            return {
                "rule": "triangular",
                "steps": steps,
                "inner": inner,
                "i": i,
                "j": j,
            }
