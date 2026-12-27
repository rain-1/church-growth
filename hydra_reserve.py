"""A reserved priority on the last phase of the two-copy hydra (note 327).

Phases in this module are (depth - 3) % 5. The proof covers *all* trees
within the five bounds, so no finite reachability assumption is needed.
"""
from collections import Counter, defaultdict, deque
import csv
from dataclasses import dataclass
from functools import cached_property
from types import MappingProxyType
from itertools import product
from pathlib import Path

import hydra_stack as hs


TABLE = Path(__file__).parent / "results/hydra-reserve5.csv"
HEADER = ["phase", "third", "second", "parent", "label", "priority"]


def windows(height):
    """Include all matching assignments to the four positions."""
    if type(height) is not int or height < 1:
        raise ValueError("expected positive height")
    for p in range(5):
        limits = [max(0, height - ((p+i) % 5)) for i in (-3, -2, -1, 0)]
        for word in product(*(range(v+1) for v in limits)):
            if word[-1]:
                yield p, word


def marked(p, a):
    return p == 4 and a == 1


def constraints(nodes, allow=marked):
    """Yield (new, weak, strict), meaning new <= max(weak, strict - 1).

    A missing alternative has no force. Match old children by one raw
    ancestor and grandchildren by two. Keep the actual trigger in each row.
    """
    child, grand = defaultdict(list), defaultdict(list)
    for k in nodes:
        r, (i, j, w, f) = k
        child[r, w].append(k)
        grand[r, j].append(k)
    for key in nodes:
        p, (w, x, y, b) = key
        l = b-1
        for d, word in enumerate(((w, x, y, l), (x, y, l, l), (y, l, l, w))):
            if word[-1]:
                yield ((p+d) % 5, word), None, key
        r = (p+3) % 5
        for source in child[r, w]:
            f = source[1][-1]
            yield (r, (l, l, w, f)), source, key
        r = (p+4) % 5
        for source in grand[r, w]:
            f, g = source[1][-2:]
            yield (r, (l, w, f, g)), source, key if allow(r, g) else None


def synthesize(nodes, allow=marked, *, extra=()):
    """Assign the greatest remaining priority to a maximal feasible layer."""
    nodes = set(nodes)
    rows = tuple(constraints(nodes, allow)) + tuple(extra)
    return greatest_layers(nodes, rows)


def greatest_layers(nodes, rows):
    """Solve reusable rows (new, weak, strict), allowing auxiliary nodes."""
    remaining = set(nodes)
    layer = {}
    i = 0
    while remaining:
        forbid = set()
        needs = defaultdict(list)
        for v, weak, strict in rows:
            if v not in remaining or weak in layer or strict in layer:
                continue
            if weak is None:
                forbid.add(v)
            else:
                needs[weak].append(v)
        queue = deque(forbid)
        while queue:
            for v in needs[queue.popleft()]:
                if v not in forbid:
                    forbid.add(v)
                    queue.append(v)
        if remaining == forbid:
            return None
        for v in remaining - forbid:
            layer[v] = i
        i += 1
        remaining = forbid
    return {v: i-d for v, d in layer.items()}


def verify(height, ranks):
    """Independent enumeration. Do not rely on synthesis or its edge generator."""
    if set(ranks) != set(windows(height)):
        raise ValueError("incomplete or unexpected support")
    if any(type(x) is not int or x < 1 for x in ranks.values()):
        raise ValueError("invalid priority")
    stats = Counter()
    for (p, word), upper in ranks.items():
        w, x, y, b = word
        prev = (w, x, y)
        for k, a in enumerate((b-1, b-1, w)):
            if a:
                if ranks[(p+k) % 5, prev+(a,)] >= upper:
                    raise ValueError("head lost strict descent")
                stats["strict"] += 1
            prev = prev[1:]+(a,)
        for (r, history), old in ranks.items():
            d = (r-p) % 5
            if d == 3 and history[-2] == w:
                new_word = prev + history[-1:]
            elif d == 4 and history[-3] == w:
                new_word = prev[1:] + history[-2:]
            else:
                continue
            new = ranks[r, new_word]
            role = "child" if d == 3 else "grandchild"
            stats[role] += 1
            if new > old:
                if new >= upper or (d == 4 and (r, history[-1]) != (4, 1)):
                    raise ValueError("forbidden increase")
                stats[role+"_increases"] += 1
    return stats


def save(path, ranks):
    with open(path, "w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(HEADER)
        for (r, word), a in sorted(ranks.items()):
            out.writerow((r, *word, a))


def load(path=TABLE):
    with open(path, newline="") as f:
        rows = csv.reader(f)
        if next(rows, []) != HEADER:
            raise ValueError("bad header")
        ranks = {}
        for row in rows:
            p, w, x, y, b, q = map(int, row)
            key = p, (w, x, y, b)
            if key in ranks:
                raise ValueError("duplicate window")
            ranks[key] = q
    return ranks


def game_step(tree, action):
    """Ordinary rules of notes 327 and 330. No special moves in replays."""
    op, path, value = action
    tip = hs.head(tree)
    if op == "prune":
        return hs.move(tree, action)
    if path != tip[:len(path)]:
        raise ValueError("outside the active path")
    if op in ("lower", "contract", "zero"):
        if type(value) is not int:
            raise ValueError("expected an integer parameter")
        return hs.move(tree, action)
    if op not in ("reserve", "subtree") or path != tip:
        raise ValueError("expected a rightmost nested move")
    b = hs.at(tree, tip)[0]
    v = hs.base(tree, tip)
    route = tip[len(v):]
    count, changes = value
    if type(count) is not int or count < 1:
        raise ValueError("positive nesting count required")
    old = b-1, hs.at(tree, v)[1]
    ctx = old
    seen = set()
    for q, target in changes:
        cut = next((i for i in range(min(len(q), len(route)))
                    if q[i] != route[i]), None)
        if (cut is None or q[cut] >= route[cut] or
                (op == "reserve" and len(q) > cut+2) or q in seen):
            raise ValueError("invalid copied sibling change")
        seen.add(q)
        if len(q) > cut+1 and hs.at(old, q[:cut+1])[0] >= b:
            raise ValueError("sibling already protected")
        a, children = hs.at(ctx, q)
        if type(target) is not int or not a < target < b:
            raise ValueError("raise strictly below the head")
        ctx = hs.splice(ctx, q, ((target, children),))
    branch = hs.leaf(0)
    for _ in range(count):
        branch = hs.splice(ctx, route, (branch,))
    return hs.splice(tree, tip, (branch,))


def replay(tree, actions):
    for action in actions:
        tree = game_step(tree, action)
    return tree


def minimum(raw, height, ranks):
    """Three-layer maxima before adding any reserves."""
    def visit(t, word, d):
        a, f = t
        p = (d-3) % 5
        if type(a) is not int or not 0 <= a <= max(0, height-p) or (a and d < 3):
            raise ValueError("outside saturated phase bounds")
        key = p, word+(a,)
        return (ranks[key] if a else 0,
                tuple(visit(c, key[1][1:], d+1) for c in f))
    return hs.paint(visit(raw, (0, 0, 0), 0), 3)


def reserve(raw, paint):
    """Initially raise each marked child to at least its parent's paint."""
    def visit(t, s, parent, p):
        a = max(s[0], parent) if marked(p, t[0]) else s[0]
        return a, tuple(visit(x, y, a, (p+1) % 5)
                        for x, y in zip(t[1], s[1], strict=True))
    return visit(raw, paint, 0, 2)


def compatible(raw, paint, low):
    def visit(t, s, u, parent, p):
        if (type(s[0]) is not int or s[0] < u[0] or len(t[1]) != len(s[1])
                or (marked(p, t[0]) and s[0] < parent)):
            return False
        return all(visit(x, y, z, s[0], (p+1) % 5)
                   for x, y, z in zip(t[1], s[1], u[1], strict=True))
    return paint[0] == 0 and visit(raw, paint, low, 0, 2)


@dataclass(frozen=True)
class Proof:
    height: int
    ranks: dict

    def __post_init__(self):
        object.__setattr__(self, "ranks", MappingProxyType(dict(self.ranks)))

    @cached_property
    def _checked(self):
        try:
            verify(self.height, self.ranks)
            return True
        except (ValueError, KeyError):
            return False

    def valid(self):
        return self._checked

    def annotated(self, raw):
        if not self.valid():
            raise ValueError("invalid table")
        return reserve(raw, minimum(raw, self.height, self.ranks))

    def advance(self, raw, paint, n, stats=None):
        """Compile a raw step from arbitrary compatible paint, preserving slack."""
        if not self.valid():
            raise ValueError("invalid table")
        low = minimum(raw, self.height, self.ranks)
        if not compatible(raw, paint, low):
            raise ValueError("invalid input paint")
        if type(n) is not int or n < 1:
            raise ValueError("expected positive copy count")
        target, _ = hs.raw_step(raw, 3, 2, n)
        needed = minimum(target, self.height, self.ranks)
        p = hs.head(paint)
        b = hs.at(low, p)[0]
        current = paint
        actions = []

        def emit(op, path, param=0):
            nonlocal current
            action = op, path, param
            current = game_step(current, action)
            actions.append(action)

        def keep_last(path):
            while len(hs.at(current, path)[1]) > 1:
                emit("prune", path+(0,))

        if hs.at(current, p)[0] > b:
            emit("lower", p, b)
        if not b:
            emit("zero" if len(p) > 1 else "prune", p, n)
        else:
            v = hs.base(current, p)
            w = p[:-3]
            gap = len(w)-len(v)
            if gap < 0:
                raise ArithmeticError("unprotected recent ancestor")
            extra = max(0, 2-gap)
            changes = []
            # A deliberately generous rule. Raising all deficient sibling
            # roots and their marked children avoids recomputing old paints.
            for j, (a, f) in enumerate(hs.at(current, w)[1][:-1]):
                q = w[len(v):]+(j,)
                if a < b-1:
                    changes.append((q, b-1))
                if (len(w)-3) % 5 == 2:
                    for k, (z, _) in enumerate(f):
                        if hs.at(raw, w+(j,k))[0] == 1:
                            if z < b-1:
                                changes.append((q+(k,), b-1))
                            if stats is not None:
                                changed = hs.at(needed, p+(0,0,j,k))[0]
                                if changed > hs.at(low, w+(j,k))[0]:
                                    if a >= b:
                                        stats["covered_by_reserve"] += 1
                                    elif changed > z:
                                        stats["paid_in_copy"] += 1
            if stats is not None:
                stats["gap", min(gap, 3)] += 1
            emit("reserve", p, (1+extra, tuple(changes)))
            here = p
            for _ in range(extra):
                for _ in range(len(p)-len(v)-1):
                    keep_last(here)
                    emit("contract", here)
                keep_last(here)
                here += (0,)
            for _ in range(max(0, gap-2)):
                keep_last(here)
                emit("contract", here)
            for _ in range(min(2, gap)):
                keep_last(here)
                here += (0,)
            emit("prune", here+(len(hs.at(current, here)[1])-1,))
            # The two new chain nodes can shed all surplus, except for
            # the reserve on a marked second node.
            first = hs.at(needed, p)[0]
            second = hs.at(needed, p+(0,))[0]
            if marked((len(p)-2) % 5, hs.at(target, p+(0,))[0]):
                second = max(first, second)
            for path, want in ((p, first), (p+(0,), second)):
                if hs.at(current, path)[0] > want:
                    emit("lower", path, want)
        if not compatible(target, current, needed):
            raise ArithmeticError("failed to restore the invariant")
        return target, current, actions

    def step(self, t, n):
        """Single-step example with fresh paint. Use advance for traces."""
        return self.advance(t, self.annotated(t), n)[2]


def discover(height):
    ranks = synthesize(windows(height))
    if ranks is not None:
        verify(height, ranks)
        return Proof(height, ranks)


def main():
    ranks = load()
    stats = verify(5, ranks)
    print("height 5:", len(ranks), "positive windows, largest rank", max(ranks.values()))
    print(dict(stats))
    if discover(5) != Proof(5, ranks):
        raise ArithmeticError("could not reconstruct the table")
    print("height 6:", "no table under these constraints" if discover(6) is None
          else "certificate found")


if __name__ == "__main__":
    main()
