"""Forced observations of an ordered two-copy hydra. See note 322.

A step chooses a pending subtree on the rightmost path, waits for its
root to be exposed at a given label, and fires it. The interpretation
of the certificate is conditional on termination.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
from pathlib import Path

import hydra_stack as hs


@dataclass(frozen=True)
class Event:
    before: tuple
    after: tuple
    path: tuple

    def edges(self, memory=3):
        """Strict head and weak copy constraints. Omit flexible child roots."""
        if memory < 3:
            raise ValueError("need the third ancestor")
        p = self.path
        if not hs.at(self.before, p)[0]:
            return

        def key(tree, q):
            word = (0,) * max(0, memory-len(q))
            for i in range(max(0, len(q)-memory), len(q)+1):
                word += (hs.at(tree, q[:i])[0],)
            return len(q) % 5, word

        head = key(self.before, p)
        for i in range(3):
            q = p + (0,) * i
            new = key(self.after, q)
            if new[1][-1]:
                yield head, new, 1, p, q

        # The copy starts at p+00. Only its earlier branches survive.
        def visit(t, suffix):
            if len(suffix) >= 2 and t[0]:
                a, b = p[:-3]+suffix, p+(0, 0)+suffix
                yield key(self.before, a), key(self.after, b), 0, a, b
            if len(suffix) < memory-1:
                # Equal copies here share both windows. Keep one path.
                seen = set()
                for i, sub in enumerate(t[1]):
                    if id(sub) not in seen:
                        seen.add(id(sub))
                        yield from visit(sub, suffix+(i,))
        yield from visit(hs.at(self.after, p+(0, 0)), ())


def focus(tree, depth):
    p = hs.head(tree)[:depth]
    if depth < 0 or len(p) != depth:
        raise ValueError("missing node on rightmost path")
    return p


def fire(tree, depth, label, copies=5):
    """Wait for label at depth, then take one genuine combinator step."""
    p = focus(tree, depth)
    if not 0 <= label <= hs.at(tree, p)[0]:
        raise ValueError("cannot wait for a higher label")
    before = hs.splice(tree, p, (hs.leaf(label),))
    after, _ = hs.raw_step(before, 3, 2, copies)
    return Event(before, after, p)


def select(tree, depth, count):
    """Drop unobserved later siblings, without claiming a reduction step."""
    p = focus(tree, depth)
    a, forest = hs.at(tree, p)
    if not 1 <= count <= len(forest):
        raise ValueError("bad prefix length")
    return hs.splice(tree, p, ((a, forest[:count]),))


def replay(tree, script, copies=5):
    """Use d:b to keep b children, or decimal depth followed by one digit."""
    for cmd in script.split():
        if ":" in cmd:
            d, k = map(int, cmd.split(":"))
            tree = select(tree, d, k)
        else:
            if len(cmd) < 2 or not cmd.isdecimal():
                raise ValueError("invalid step")
            e = fire(tree, int(cmd[:-1]), int(cmd[-1]), copies)
            yield e
            tree = e.after


def contains(pattern, tree):
    """Match labels and edges exactly, allowing extra ordered siblings."""
    memo = {}

    def visit(s, t):
        key = id(s), id(t)
        if key not in memo:
            rest = iter(t[1])
            memo[key] = s[0] == t[0] and all(
                any(visit(child, v) for v in rest) for child in s[1])
        return memo[key]

    return visit(pattern, tree)


def pending(tree):
    """Each positive occurrence in a small pattern can be awaited separately."""
    def visit(node, path, selected):
        if node[0]:
            yield fire(selected, len(path), node[0])
        for i, sub in enumerate(node[1]):
            yield from visit(sub, path+(i,), select(selected, len(path), i+1))

    yield from visit(tree, (), tree)


def cycle(events, memory):
    """Find a strict edge with a return path. Return witnesses in cycle order."""
    graph = defaultdict(dict)
    for event in events:
        for x, y, cost, p, q in event.edges(memory):
            if y not in graph[x] or cost > graph[x][y][0]:
                graph[x][y] = cost, len(event.path), len(p), len(q)
    for x, out in graph.items():
        for y, row in out.items():
            if not row[0]:
                continue
            seen = {y: None}
            todo = deque([y])
            while todo and x not in seen:
                u = todo.popleft()
                for v in graph.get(u, ()):
                    if v not in seen:
                        seen[v] = u
                        todo.append(v)
            if x in seen:
                path = [x]
                while path[-1] != y:
                    path.append(seen[path[-1]])
                path.append(x)
                path.reverse()
                return [(a, b, *graph[a][b]) for a, b in zip(path, path[1:])]


# The 33 observed moves. All six demands are present after the last one.
SCRIPT = """
35 50 40 30 44 70 60 53 62 71 100 92 100
90 90 90 90 90 102 110 101 153 180 191
283 303 341 362 390 380 370 383 432
"""
SPINE = "000432100300003220000200330022220400112201111011"
SPURS = {7: ("01",), 9: ("1",), 12: ("01", "033"), 17: ("01",), 35: ("11",)}


def witness():
    """Sixty nodes suffice. Spurs precede the child on the long spine."""
    def chain(word):
        return int(word[0]), (chain(word[1:]),) if len(word) > 1 else ()

    t = hs.leaf(int(SPINE[-1]))
    for d in reversed(range(len(SPINE)-1)):
        t = int(SPINE[d]), tuple(map(chain, SPURS.get(d, ()))) + (t,)
    return t


def project(start):
    """Retain a path of three zeros and a height of at least five."""
    def heights(t, d):
        if not d:
            yield t[0]
        elif t[0] == 0:
            for child in t[1]:
                yield from heights(child, d-1)

    height = next((h for h in heights(start, 3) if h >= 5), None)
    if height is None:
        raise ValueError("missing the initial path")
    return hs.initial(height, 3)


def snapshot(start, script=SCRIPT):
    if not script.split() or ":" in script.split()[-1]:
        raise ValueError("end with an observation")
    final = project(start)
    for event in replay(final, script):
        final = event.after
    small = witness()
    if not contains(small, final):
        raise ValueError("the required branches are missing")
    return small


CYCLE = (
    (4, (0, 0, 0, 1)),
    (4, (2, 0, 0, 1)),
    (1, (0, 0, 0, 2)),
    (2, (0, 0, 1, 1)),
    (2, (1, 0, 1, 1)),
    (4, (1, 0, 0, 1)),
)


def simultaneous(start, script=SCRIPT):
    """Verify the specific cycle in note 320 from a single snapshot."""
    edges = {}
    for event in pending(snapshot(start, script)):
        for x, y, cost, p, q in event.edges():
            edges[x, y, cost] = len(event.path), len(p), len(q)
    rows = []
    for x, y, cost in zip(CYCLE, CYCLE[1:]+CYCLE[:1], (0, 1, 1, 0, 1, 0)):
        if (x, y, cost) not in edges:
            raise ValueError("missing pending edge")
        rows.append((x, y, cost, *edges[x, y, cost]))
    return rows


WIDE = Path(__file__).with_name("results") / "hydra-forcing7.txt"


def wider(start, memory=7, path=WIDE):
    """Combine the obligations of independent observations of the same run."""
    events = (event for line in path.read_text().splitlines()
              for event in replay(project(start), line))
    return cycle(events, memory)


def describe(rows):
    if not rows:
        raise ValueError("missing cycle")

    def show(key):
        return f"({key[0]},{''.join(map(str, key[1]))})"

    for x, y, strict, head, source, target in rows:
        print(show(x), ">" if strict else ">=", show(y),
              f"at head {head}, depths {source} -> {target}")


if __name__ == "__main__":
    start = hs.initial(5, 3)
    print("Three ancestors, one snapshot")
    describe(simultaneous(start))
    print("Seven ancestors, one run")
    describe(wider(start))
