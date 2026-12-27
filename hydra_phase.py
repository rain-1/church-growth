"""Depth-residue termination certificates for the copying rules. See note 319."""
from collections import defaultdict
from dataclasses import dataclass

import hydra_stack as hs


def labels(t, level=0):
    a, forest = t
    if a:
        yield level, a
    for v in forest:
        yield from labels(v, level+1)


def palette(d, c, initial):
    """Least positive-label support closed under chain insertion and copying."""
    if min(d, c) < 1:
        raise ValueError("positive depth and copy count required")
    support = set()
    todo = list(initial)
    while todo:
        r, b = todo.pop()
        if b <= 0:
            raise ValueError("only positive labels belong in the palette")
        r %= d+c
        if (r, b) not in support:
            support.add((r, b))
            if b > 1:
                todo.extend((r+j, b-1) for j in range(c))
    return frozenset(support)


def obligations(d, c, support):
    """A positive head must outrank everything exposed in its first d layers."""
    for r, b in sorted(support):
        if b > 1:
            for j in range(c):
                yield (r, b), ((r+j) % (d+c), b-1)
        for t, a in sorted(support):
            if c <= (t-r) % (d+c) < d:
                yield (r, b), (t, a)


def solve(vertices, edges):
    """Least positive ranks under strict (1) and weak (0) dependencies."""
    graph = {v: [] for v in vertices}
    for v, w, cost in edges:
        graph[v].append((w, cost))
    ranks = dict.fromkeys(graph, 1)
    for _ in graph:
        changed = False
        for v in graph:
            for w, cost in graph[v]:
                if ranks[v] < ranks[w]+cost:
                    ranks[v] = ranks[w]+cost
                    changed = True
        if not changed:
            return ranks
    return None if graph else ranks


def verify(support, edges, ranks):
    if ranks is None or set(ranks) != set(support):
        return False
    if any(type(r) is not int or r < 1 for r in ranks.values()):
        return False
    return all(ranks[v] >= ranks[w]+cost for v, w, cost in edges)


@dataclass
class Proof:
    d: int
    c: int
    support: frozenset
    ranks: dict

    def valid(self):
        return (palette(self.d, self.c, self.support) == self.support and
                verify(self.support,
                       ((x, y, 1) for x, y in obligations(self.d, self.c, self.support)),
                       self.ranks))

    def annotated(self, t):
        def visit(t, level):
            a, forest = t
            if a and level < self.d:
                raise ValueError("tree missing final numerical arguments")
            score = self.ranks[level % (self.d+self.c), a] if a else 0
            return score, tuple(visit(child, level+1) for child in forest)
        return hs.paint(visit(t, 0), self.d)

    def step(self, t, n):
        if not self.valid():
            raise ValueError("bad priority certificate")
        before = self.annotated(t)
        after = self.annotated(hs.raw_step(t, self.d, self.c, n)[0])
        actions = hs.descent(before, after, self.d, self.c, n)
        if not actions or hs.replay(before, actions) != after:
            raise ArithmeticError("hydra replay failed")
        return actions


def infer(d, c, initial):
    support = palette(d, c, initial)
    ranks = solve(support, ((x, y, 1) for x, y in obligations(d, c, support)))
    if ranks is not None:
        p = Proof(d, c, support, ranks)
        if not p.valid():
            raise ArithmeticError("invalid rank assignment")
        return p


# The stronger test records the three raw ancestors as well as the head.
# Positions in the 5-cycle are absolute. Initial trees are padded with
# zeros on the root side only, where no positive move can need the padding.
def windows(t, past=(0, 0, 0), r=0):
    a, forest = t
    row = past + (a,)
    yield r, row
    for v in forest:
        yield from windows(v, row[1:], (r+1) % 5)


def implications(states):
    """One local closure step, overapproximating all possible side branches."""
    by_root = defaultdict(set)
    next_row = defaultdict(set)
    for r, u in states:
        by_root[r, u[-2]].add(u)
        next_row[r, u[:3]].add(u)
    out, strict, weak, raises = set(), set(), set(), set()
    for r, u in states:
        w, _, _, b = u
        if b == 0:
            continue
        key = r, u
        v = u[:3]
        for j, a in enumerate((b-1, b-1, w)):
            new = (r+j) % 5, v+(a,)
            out.add(new)
            if a:
                strict.add((key, new))
            v = new[1][1:]
        # Old and copied child share w. Grandchildren also share the child.
        s = (r+3) % 5
        for child in by_root[s, w]:
            x = child[-1]
            new = s, v+(x,)
            out.add(new)
            if x:
                raises.add((key, (s, child), new))
            q = (s+1) % 5
            for row in next_row[q, child[1:]]:
                g = row[-1]
                updated = q, new[1][1:]+(g,)
                out.add(updated)
                if g:
                    weak.add(((q, row), updated))
    return out, strict, weak, raises


def close_windows(initial):
    states = set(initial)
    while True:
        new, _, _, _ = implications(states)
        if new <= states:
            return frozenset(states)
        states |= new


def constraints(states):
    _, strict, weak, _ = implications(states)
    yield from ((x, y, 1) for x, y in strict)
    yield from ((x, y, 0) for x, y in weak)


@dataclass
class WindowProof:
    states: frozenset
    ranks: dict

    def valid(self):
        new, _, _, raises = implications(self.states)
        support = {s for s in self.states if s[1][-1]}
        if not new <= self.states or not verify(support, constraints(self.states), self.ranks):
            return False
        return all(self.ranks[u] >= self.ranks[v] or self.ranks[b] > self.ranks[v]
                   for b, u, v in raises)

    def annotated(self, t):
        def visit(t, past, level):
            a, forest = t
            s = (level % 5, past+(a,))
            if s not in self.states or (a and level < 3):
                raise ValueError("tree outside the window certificate")
            score = self.ranks[s] if a else 0
            return score, tuple(visit(x, s[1][1:], level+1) for x in forest)
        return hs.paint(visit(t, (0, 0, 0), 0), 3)

    def step(self, t, n):
        if not self.valid():
            raise ValueError("invalid window certificate")
        before = self.annotated(t)
        after = self.annotated(hs.raw_step(t, 3, 2, n)[0])
        actions = hs.descent(before, after, 3, 2, n, promote=True)
        if not actions or ordered_replay(before, actions) != after:
            raise ArithmeticError("hydra replay failed")
        return actions


def infer_windows(initial):
    states = close_windows(initial)
    ranks = solve({s for s in states if s[1][-1]}, constraints(states))
    if ranks is not None:
        p = WindowProof(states, ranks)
        # Disjunctive child test is checked independently. Failure of
        # this particular assignment leaves the original question open.
        if p.valid():
            return p


def ordered_replay(t, actions):
    """Only rightmost active moves are licensed in the ordered game."""
    for action in actions:
        if action[0] in ("zero", "nest", "raise_nest") and action[1] != hs.head(t):
            raise ValueError("the head must be rightmost")
        if action[0] == "contract" and action[1] != hs.head(t)[:len(action[1])]:
            raise ValueError("contraction outside the active path")
        t = hs.move(t, action)
    return t


def check_csv(path, initial):
    import csv
    states, ranks = set(), {}
    with open(path, newline="") as f:
        rows = csv.reader(f)
        if next(rows) != ["phase", "third", "second", "parent", "label", "priority"]:
            return False
        for row in rows:
            r, w, x, y, b, q = map(int, row)
            key = r, (w, x, y, b)
            if key in states or not 0 <= r < 5 or min(w, x, y, b, q) < 0:
                return False
            states.add(key)
            if b:
                ranks[key] = q
            elif q:
                return False
    return set(initial) <= states and WindowProof(frozenset(states), ranks).valid()
