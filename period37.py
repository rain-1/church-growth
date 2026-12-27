"""Parametric recovery of the two erasing period-six masks. See note 304."""
from functools import cache

import blc
from reject33 import DOUBLE, THREAD, Loop, Outside, Powers
from symbolic import D, K as KONST, app, free, lam, replace

M, T, ANY = 'M', 'T', '+'


def K(x, layers=1):
    for _ in range(layers):
        x = ('K', x)
    return x


def X(i):
    x = M
    for _ in range(i):
        x = ('X', x)
    return x


def triangle(i, j):
    """Double X_i on j unused arguments before T. Theorem of note 304."""
    if i < 0 or j < 2:
        raise ValueError((i, j))
    h = j//2
    if i <= h:
        return K(T, j-2*i)
    if i == h+1:
        return ('X', K(T, 2*h+2))
    if i <= 2*h+1:
        return K(T, 4*h+2-2*i)
    return K(T, 2) if i % 2 == 0 else T


class Periods(Powers):
    """The input is any n >= self.n congruent to self.n mod self.modulus."""

    def __init__(self, floor, thread, modulus=6):
        if floor < 2 or modulus < 1:
            raise ValueError((floor, modulus))
        super().__init__(floor, thread)
        self.modulus = modulus

    def call(self, a, b):
        # These nonrecursive entries need neither caching nor a cycle check.
        if a in (M, T, ANY) or a[0] == 'K':
            return self.act(a, b)
        return super().call(a, b)

    def act(self, a, b):
        if a in (M, ANY):
            if b in (M, ANY):
                return ANY
            if b[0] == 'K':
                return b
            if a == ANY:
                raise Outside
            if b[0] == 'P':
                return ('P', b[1], self.n*b[2])
            return ('P', b, self.n)
        if not self.thread and self.strict(a):
            k, t = 0, b
            while t[0] == 'K':
                k, t = k+1, t[1]
            if t == T and k >= 2:
                i = 0
                while a[0] == 'X':
                    a, i = a[1], i+1
                return triangle(i, k)
        if a[0] != 'P':
            return super().act(a, b)
        _, x, lower = a
        seen = {}
        order = []
        for j in range(lower + 1):
            if b in seen:
                i = seen[b]
                period = j-i
                if self.modulus % period:
                    raise Outside
                return order[i + (lower-i) % period]
            if j == lower:
                raise Outside
            seen[b] = j
            order.append(b)
            try:
                b = self.call(x, b)
            except Loop:
                if not self.strict(x):
                    raise Outside from None
                raise
        raise Outside


def cell(n, thread, operator, argument):
    t = Periods(n, thread)
    try:
        answer = t.call(operator, argument)
    except Loop:
        answer = 'loop'
    return answer, len(t.facts), t.cycle


def finite(thread, n):
    """Output tag at each positive exceptional index before ten."""
    if not 1 <= n < 10:
        raise ValueError(n)
    t = Powers(n, thread) if n < 7 else Periods(n, thread)
    try:
        if thread:
            return t.call(X(n), K(M, 2))
        return t.call(t.call(X(n), K(T)), K(M))
    except Loop:
        return 'loop'


def induction(n, thread):
    """Return a base for an induction theorem at every index n+6k."""
    if thread:
        # A divergent predecessor pair propagates to all heights >= i+3.
        for i in range(3, 8):
            v, count, cycle = cell(n, True, X(i), X(i-1))
            if v == 'loop':
                return 'loop', i+3, count, cycle
        # The alternative induction simultaneously checks four invariants.
        t = Periods(n, True)
        a, b = X(1), X(2)
        if all(t.call(p, q) == target for p, q, target in (
                (a, M, K(M)), (b, M, K(M)), (b, K(M), M), (b, a, M), (b, b, M))):
            if n % 2:
                return 'three', 4, len(t.facts), None
    else:
        for i in range(3, 10):
            v, count, cycle = cell(n, False, X(i), K(T))
            if v == 'loop':
                return 'loop', i, count, cycle
            if v == (T if i % 2 else K(T, 2)):
                return 'alternate', i, count, None
    raise Outside


@cache
def replay(thread):
    """Six independent symbolic proofs, ordered by n % 6."""
    return tuple(induction(n, thread) for n in (12, 7, 8, 9, 10, 11))


def output(thread, n):
    """Exact numerical index, 'miss' or 'loop' for the two original programs."""
    if type(n) != int or n < 0:
        raise ValueError(n)
    if n == 0:
        return 'miss'
    if n >= 10:
        rule, height, _, _ = replay(thread)[n % 6]
        if n < height:
            raise Outside
        return 'loop' if rule == 'loop' else 'miss'
    tag = finite(thread, n)
    if tag == 'loop':
        return 'loop'
    if tag == M:
        return n
    if tag in (T, ('X', K(M)), ('X', K(M, 2)), K(T), K(M), K(M, 3)):
        return 'miss'
    raise Outside


def tree(t):
    return t == 0 or app(t) and tree(t[0]) and tree(t[1])


def peel(t):
    if app(t) and t[0] == KONST:
        return t[1]
    if lam(t) and not free(t[0]):
        return replace(t[0], 0)


def seed_tree(f, thread):
    """Return the seed expression (0 is m), or None for a non-match."""
    t = blc.parse(THREAD if thread else DOUBLE)[1]
    if f in ((D, t), (t, t)):
        return 0
    if not (lam(f) and app(f[0])):
        return
    node = f[0]
    if node[0] in ((D, t), (t, t)) and tree(node[1]):
        return node[1]
    if not thread and tree(peel(node[1])):
        node = node[0]
    if not (app(node) and app(node[0])):
        return
    (power, seed), operand = node
    if not tree(seed) or not app(power):
        return
    while app(power) and tree(power[0]):
        power = power[1]
    if power != t:
        return
    if (thread and peel(peel(operand)) == seed) or (not thread and peel(operand) == t):
        return seed


def bound(f):
    """On a match there are no numerical answers from input ten onward."""
    for thread in (True, False):
        if seed_tree(f, thread) is not None:
            try:
                if all(h <= 10 for _, h, _, _ in replay(thread)):
                    return 'thread' if thread else 'double'
            except (Outside, RecursionError):
                return


def profile(f):
    """From input ten, states indexed by input residue modulo six."""
    label = bound(f)
    if label:
        thread = label == 'thread'
        seed = seed_tree(f, thread)
        tags = replay(thread)
        # Exponentiation of application trees preserves n mod 6,
        # except that residue two becomes four on every non-leaf.
        return tuple('loop' if tags[4 if seed != 0 and i == 2 else i][0] == 'loop'
                     else 'miss' for i in range(6))


if __name__ == '__main__':
    for thread in (True, False):
        print('thread' if thread else 'double')
        print([output(thread, n) for n in range(10)])
        for r, (tag, h, k, cyc) in enumerate(replay(thread)):
            print(r, tag, h, k, len(cyc)-1 if cyc else 0)
