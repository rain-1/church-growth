"""Report 408. Recognize a feedback word in runtime row 14's head trace.

The finite checks establish the hypotheses of the handwritten word theorem.
No arbitrary cutoff returns a verdict. Run python3 -BO aha49.py.
"""
from functools import lru_cache

from verify_61 import app, encode, parse, require, step

A = "0100010110101000000101110100101110000111100011010"
H = ((app(2, 1, app(2, ((3, (2,)),), 1)),),)
TRIPLE = (app(1, 1, 1),)


def apply_word(w, operand, cap):
    """Apply a word right-to-left to a padded word. Miss unsupported cases."""
    if operand is None:
        return None
    pads, v = operand
    for letter in reversed(w):
        if letter == "S" and pads:
            continue
        if letter == "H":
            if not pads:
                return None
            pads -= 1
            if pads:
                continue
        if len(v)*2 > cap:
            return None
        v += v
    return pads, v


def recurrent(w):
    # Remove the last H. The trailing S letters duplicate the remaining
    # H count en route to the next call. We require that count to reach 2.
    return w.count("H") >= (2 if w.endswith("S") else 3)


def summary(tag, a=None, b=None, cap=64):
    """Some directed reductions to K^pads [word]. K and S are unary here."""
    if tag == "H":
        return 0, "H"
    if a is None:
        return None
    pads, w = a
    if tag == "K":
        return pads+1, w
    if tag == "R":
        if pads:
            return a
        j = w.rfind("H")
        if j >= 0:
            return 0, w[:j]+"S"
        return None
    require(tag == "G", "unknown constructor")
    if pads >= 2:
        return pads-2, w
    if b is None:
        return None
    if pads == 1:
        return apply_word(w, b, cap)
    k, v = b
    if "H" not in w:
        return k+(1 << len(w)), v
    if w == "H":
        if k:
            return k-1, v
        return apply_word(v, apply_word(v, (2, v), cap), cap)
    return None


def replay(root, arguments, beta):
    """Ordinary Krivine execution with no H/K/R/G macros. Closed arguments
    can include one inert symbol "z". Count lambda pops as beta steps.
    """
    t, env = root, ()
    s = [(a, ()) for a in reversed(arguments)]
    while True:
        if isinstance(t, int):
            t, env = env[t-1]
        elif t == "z":
            require(beta == 0, "early rigid head")
            return (t, env), s
        elif len(t) == 2:
            s.append((t[1], env))
            t = t[0]
        elif beta:
            require(s, "early lambda")
            env = (s.pop(),) + env
            t = t[0]
            beta -= 1
        else:
            return (t, env), s


def readback(t, env, depth=0):
    """Substitute captured closed terms in a closure, without reducing."""
    if isinstance(t, int):
        return t if t <= depth else readback(*env[t-depth-1])
    return tuple(readback(x, env, depth + (len(t) == 1)) for x in t)


def direct_check(beta, height, p, q, nargs, probe):
    # The uninspected suffix stays shared in a Krivine environment.
    f, s = replay(parse(A), (), beta)
    require(len(s) == height and readback(*f) == H, "head and height")
    require((readback(*s[-1]), readback(*s[-2])) == (p, q), "operands")
    f, s = replay(q, ("z",), probe)
    require(f[0] == "z" and len(s) == nargs, "strictness")


class Machine:
    """Closed node IDs, plus one rigid leaf for a separate demand test."""

    def __init__(self):
        self.nodes = []
        self.table = {}
        self.words = []
        self.h = self.make("H")
        self.z = self.make("z")

    def make(self, tag, *args):
        t = tag, *args
        if t not in self.table:
            self.table[t] = len(self.nodes)
            self.nodes.append(t)
            self.words.append(None if tag == "z" else
                              summary(tag, *(self.words[x] for x in args)))
        return self.table[t]

    def move(self, t, s):
        """One constructor step. The last argument in s is the stack top."""
        tag, *xs = self.nodes[t]
        if tag == "G":
            a, b = xs
            s.extend((b, self.make("R", a)))
            return a, 0
        if tag == "H":
            if len(s) < 2:
                return None
            a, b = s[-1], s[-2]
            s[-2:] = [self.make("G", a, b), b]
            return a, 2
        if not s or tag == "z":
            return None
        if tag == "K":
            s.pop()
        else:
            require(tag == "R", tag)
            s[-1] = self.make("K", s[-1])
        return xs[0], 1

    def demand(self, t, budget=1024):
        """Can t z expose its rigid input with any number of arguments?"""
        s = [self.z]
        beta = 0
        for _ in range(budget):
            if t == self.z:
                return len(s), beta
            result = self.move(t, s)
            if result is None:
                return None
            t, cost = result
            beta += cost
        return None

    @lru_cache(None)
    def expand(self, t):
        tag, *xs = self.nodes[t]
        if tag == "H":
            return H
        a = self.expand(xs[0])
        if tag == "K":
            return (a,)
        if tag == "R":
            return ((a, (2,)),)
        require(tag == "G", "only expand closed terms")
        return app(a, ((a, (2,)),), self.expand(xs[1]))

    def show(self, t):
        tag, *xs = self.nodes[t]
        return tag + ("(" + ",".join(map(self.show, xs)) + ")" if xs else "")

    def scan(self, limit=2000):
        raw = parse(A)
        require(raw == (TRIPLE, H) and encode(raw) == A and len(A) == 49, "source")
        raw = step(raw)
        s = [self.h, self.h]
        t, beta, rounds = self.h, 1, 0
        while rounds <= limit:
            if t == self.h:
                if len(s) < 2:
                    return None
                if rounds <= 12:
                    require(raw == app(H, *map(self.expand, reversed(s))), rounds)
                a, b = s[-1], s[-2]
                form = self.words[a]
                if form and form[0] == 0:
                    w = form[1]
                    if recurrent(w):
                        test = self.demand(b)
                        if test:
                            direct_check(beta, len(s), self.expand(a), self.expand(b), *test)
                            print("P", self.show(a))
                            print("Q", self.show(b))
                            return rounds, beta, len(s), w, *test
                rounds += 1
            move = self.move(t, s)
            if move is None:
                return None
            t, cost = move
            beta += cost
            if rounds <= 12:
                for _ in range(cost):
                    raw = step(raw)
        return None


def regressions():
    """Both endpoint tests matter. A K can hide a non-demand."""
    require(recurrent("HHS") and recurrent("HHH"), "entrance")
    require(not recurrent("SHH") and not recurrent("HSSS"), "insufficient H")
    require(apply_word("HS", (2, "S"), 4) == (1, "S"), "constant")
    require(apply_word("HSH", (2, "HS"), 4) == (0, "HSHS"), "square")
    require(apply_word("S", (0, "HS"), 3) is None, "cutoff")
    m = Machine()
    kh = m.make("K", m.h)
    j = m.make("G", kh, m.make("R", m.h))  # H S
    identity = m.make("R", j)
    require(m.demand(kh) is None and m.demand(identity, 1) is None, "miss")
    identity_test = m.demand(identity)
    require(identity_test and identity_test[0] == 0, "identity accepted")
    f, s = replay(m.expand(identity), ("z",), identity_test[1])
    require(f[0] == "z" and not s, "identity replay")


if __name__ == "__main__":
    regressions()
    result = Machine().scan()
    print("rounds, beta, height, word, arguments, probe beta", result)
    require(result == (1438, 6184, 64, "HHHS", 3, 239), "feedback witness")
