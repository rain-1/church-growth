"""Lower-bound moves for the 61-bit hydra, reports 342–344.

Replay finite *projections*. A fan invokes the one-mark theorem, not
a raw beta step. Trees share identical subtrees, without memoizing a
hash of an entire (possibly exponentially large) raw tree.
"""
from collections import Counter

import hydra_stack as hs


M = hs.leaf(0)
S = hs.leaf(1)
TWO = hs.leaf(2)


def contains(large, small):
    """Root-preserving ordered embedding, matching from the active end."""
    if large is small:
        return True
    b, g = large
    a, f = small
    if a > b or len(f) > len(g):
        return False
    remaining = reversed(g)
    return all(any(contains(t, c) for t in remaining) for c in reversed(f))


def append(tree, *children):
    return tree[0], tree[1] + children


class Play:
    """Check all edits, active paths and clock budgets in a projection."""

    def __init__(self, tree, n, x):
        if n < 4 or x < 2:
            raise ValueError("need n >= 4 and x >= 2")
        self.tree = tree
        self.n = n
        self.x = x
        self.counts = Counter()

    def path(self, d):
        path = hs.head(self.tree)
        if not 0 <= d <= len(path):
            raise ValueError("outside active path")
        return path[:d]

    def get(self, d):
        return hs.at(self.tree, self.path(d))

    def trim(self, d, small):
        path = self.path(d)
        if not contains(hs.at(self.tree, path), small):
            raise ValueError(f"unavailable projection at depth {d}")
        self.tree = hs.splice(self.tree, path, (small,))
        self.counts["trim"] += 1

    def raw(self, d, label):
        path = hs.head(self.tree)
        if len(path) != d or hs.at(self.tree, path) != hs.leaf(label):
            raise ValueError("wrong active leaf")
        self.tree, saved = hs.raw_step(self.tree, 3, 2, self.n)
        if saved:
            raise ValueError("unexpected outer application")
        self.counts["expand" if label else "repeat"] += 1

    def repeat(self, d):
        """Spend a spare as zero, making n copies of its parent."""
        self.trim(d, M)
        self.raw(d, 0)

    def fan(self, d, count=None):
        """Use X_1 at depth d. Keep at most n^nu(Y) parents (note 342)."""
        path = hs.head(self.tree)
        if len(path) != d or d < 3 or hs.at(self.tree, path)[0] < 1:
            raise ValueError("need a positive head with three arguments")
        if count is None and d > 3 and path[-3] < self.x:
            raise ValueError("missing descent buffer")
        count = 2 * self.x + 4 if count is None else count
        # The third residual ancestor Y has path[-3] earlier children.
        # nu(Y) >= max(n^n, number of children). Compare without n^(n^n).
        need, power = 0, 1
        while power < count:
            power *= self.n
            need += 1
        if count <= 0 or max(self.n ** self.n, path[-3]) < need:
            raise ValueError("insufficient clock")
        if path[-3] >= self.x:
            self.counts["buffer"] += 1
        a, children = hs.at(self.tree, path[:-1])
        self.tree = hs.splice(self.tree, path[:-1], ((a, children[:-1]),) * count)
        self.counts["fan"] += 1


def template(height):
    """A fixed binary shape that can make a wide tree in a context."""
    t = 1, (S,)
    for _ in range(height):
        t = 2, (t, S)
    return t


def block(j):
    """The child for SV * omega^j in report 344."""
    if j < 0:
        raise ValueError("negative block exponent")
    return append(template(3), *((S,) * j))


def program(js):
    return 1, tuple(map(block, js)) + (S,)


def widen(play, height, prefix=()):
    """Make width x+3 while retaining the specified children at the left."""
    if height < 1:
        raise ValueError("need a positive height")
    play.trim(1, (1, prefix + (template(height - 1),)))
    for i in range(height):
        play.fan(i + 3)
    result = S
    for i in reversed(range(height)):
        children = (result,) * (play.x + 3)
        if i:
            result = 2, children
            play.trim(i + 1, append(result, S))
            play.fan(i + 2)
        else:
            result = 1, prefix + children
            play.trim(1, result)
    return result


def launch(n, j=0):
    """Project D to (M^[n] program([j])) M inside the nu observation."""
    if n < 7 or not 0 <= j <= n**n:
        raise ValueError("need n >= 7 and 0 <= j <= n^n")
    p = Play(hs.initial(n, 3), n, n)
    # Grow a spine down to depth 9. Keep the final copied ancestor
    # at depth 10 to pay for the first spare at depth 8.
    for i in range(6):
        p.raw(3 + i, n - i)
        if i < 5:
            p.trim(4 + i, hs.leaf(n - i - 1))
    p.repeat(10)
    p.trim(3, (0, (p.get(4),)))
    p.trim(8, append(template(0), S))
    for k in (1, 2):
        p.repeat(10 - k)
        p.trim(8 - k, append(template(k), S))
    p.fan(7, j + 3)
    p.trim(5, append(block(j), S))
    p.fan(6, n + 2)
    p.trim(4, append(program([j]), *((M,) * n)))
    return p
