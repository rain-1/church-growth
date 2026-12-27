"""A three-phase reserve certificate for the height-seven hydra. Notes 335–336."""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from types import MappingProxyType

import hydra_frames as frames
import hydra_reserve as hr
import hydra_stack as hs
from hydra_guard import phase


TABLE = Path(__file__).parent / "results/hydra-seven.csv"
S = 16
HIGH = 37*S
MARKS = (2, 1, 0, 0, 3)


def doubled(p):
    return p in (4, 0, 1)


def marked(p, a):
    return 0 < a <= MARKS[p]


def direct(p, v, u, w, a):
    """How many future head labels a direct gap must pay for at birth."""
    k = 5 if p == 4 else 4
    if p == 0 and a >= 3:
        return 5
    return max(v, u+1, w+1, k if v >= 2 else 1)


def plans(nodes):
    """Extra strict comparisons. The other credit checks follow by verification."""
    for key in nodes:
        p, (v, u, w, a) = key
        if p not in (4, 0) or a < 2:
            continue
        r = (p+1) % 5
        for g in range(1, min(a, 1+MARKS[r])):
            for i in range(direct(p, v, u, w, a)):
                yield (r, (i, w, a-1, g)), None, key
        if p == 4 and v:
            for i in range(3):
                yield (1, (i, a-1, a-1, 1)), None, key
        if u and direct(p, v, u, w, a) < (5 if p == 4 else 4):
            yield ((p+3) % 5, (a-1, a-1, v, u)), None, key


def synthesize(height=7, marks=MARKS, *, local=False):
    """Compress the Cartesian product of old windows and triggers by minima.

    Negative keys are auxiliary unknowns. Project them away after synthesis.
    local=True tests just the transfer rules, without asserting termination.
    """
    if not local and (height != 7 or marks != MARKS):
        raise ValueError("the extra comparisons are for height seven")
    nodes = set(hr.windows(height))
    rows = [] if local else list(plans(nodes))
    aux = set()
    for key in nodes:
        p, (v, u, w, a) = key
        for d, word in enumerate(((v, u, w, a-1), (u, w, a-1, a-1), (w, a-1, a-1, v))):
            if word[-1]:
                rows.append((((p+d) % 5, word), None, key))
        # Head (p, v, *, *, a) might read children and grandchildren of v.
        trigger = -1, (p, v, a)
        child = -2, (p, w, a)
        grand = -3, (p, u, w, a)
        for group in (trigger, child, grand):
            aux.add(group)
            rows.append((group, key, None))
        r = (p-3) % 5
        if v == u and v < height-r:
            rows.append((key, child, (-1, (r, w, v+1))))
        r = (p-4) % 5
        if v < height-r:
            rows.append((key, grand, (-1, (r, u, v+1)) if a <= marks[p] else None))
    sol = hr.greatest_layers(nodes | aux, rows)
    return None if sol is None else {k: sol[k] for k in nodes}


def cost(r, p, v, f):
    """Worst new price of a child f, over the small split heads."""
    if not f:
        return 0
    return S*max(r[(p+3) % 5, (l, l, v, f)]
                 for l in ((1, 2) if p == 4 else (1,)))


def verify(r):
    """Exhaustive numerical hypotheses of notes 335–336. No solver calls."""
    if set(r) != set(hr.windows(7)) or any(type(n) is not int or n < 1 for n in r.values()):
        raise ValueError("incomplete or invalid rank table")
    if (S, HIGH, MARKS) != (16, 592, (2, 1, 0, 0, 3)):
        raise ValueError("unexpected proof policy")
    stats = Counter()

    def check(ok, name):
        if not ok:
            raise ValueError(name)
        stats[name] += 1

    # Independent of the compression in synthesize. Match every pair.
    for (p, (v, u, w, a)), b in r.items():
        path = (v, u, w)
        for d, x in enumerate((a-1, a-1, v)):
            if x:
                check(r[(p+d) % 5, path+(x,)] < b, "strict")
            path = path[1:]+(x,)
        for (j, (i, h, f, g)), old in r.items():
            if j == (p+3) % 5 and f == v:
                new = r[j, path+(g,)]
                check(new <= old or new < b, "child")
            if j == (p+4) % 5 and h == v:
                new = r[j, (a-1, v, f, g)]
                check(new <= old or (new < b and marked(j, g)), "grandchild")
                if new > old:
                    stats["rise", j, g] += 1
        if (p in (0, 1) and a >= 6) or (p in (3, 4) and v >= 6):
            check(b*S > HIGH+22, "senior")
        if p == 1 and w in (1, 2) and a == 1:
            check(b*S <= HIGH-S, "high cover")
        if p not in (0, 4) or a == 1:
            continue
        k = direct(p, v, u, w, a)
        if p == 4:
            check(k >= max(v, u+1, w+1, 5 if v >= 2 else 1), "ceiling")
            if v:
                for i in range(5 if v > 1 else max(3, u)):
                    check(r[1, (i, a-1, a-1, 1)] < b, "slide")
        else:
            check(k >= max(v, u+1, w+1, 4 if v >= 2 else 1, 5 if a > 2 else 1), "ceiling")
        for i in range(k):
            for g in range(1, min(a, 3 if p == 4 else 2)):
                check(r[(p+1) % 5, (i, w, a-1, g)] < b, "direct")
        if k < (5 if p == 4 else 4) and u:
            check(r[(p+3) % 5, (a-1, a-1, v, u)] < b, "equal sibling")
    for p in (0, 4):
        for v in (0, 1):
            for f in range(1, 8-(p+3) % 5):
                c = cost(r, p, v, f)
                check(c > cost(r, p, v, f-1), "monotone")
                for j in range(8-(p+4) % 5):
                    for q in range(2, 8-p):
                        check(S*r[(p+1) % 5, (f, j, q, v+1)]-1 >= c+1+f, "z payment")
                    if v == f == 1:
                        for q, z in product(range(8-p), range(8-(p+1) % 5)):
                            if q >= 2 or z >= 3:
                                check(S*r[(p+2) % 5, (j, q, z, 2)]-1 >= c+2, "v payment")
                    if p == 0:
                        for h, a in product(range(5), range(4, 8)):
                            check(S*r[0, (v, h, j, a)]-1 >= c+1+f, "q payment")
    for l in (1, 2):
        for f in (4, 5):
            for i in range(f):
                check(r[1, (i, l, l, 1)] <= r[2, (l, l, 1, f)], "large argument")
    return stats

def pos(path, inside=False):
    """Game path for a raw path. Doubled positions always have a single child."""
    out = ()
    for d, j in enumerate(path):
        out += (0, j) if doubled(phase(d)) else (j,)
    return out + ((0,) if inside and doubled(phase(len(path))) else ())


def inherited(p, a, parent):
    return max(0, parent-(7-p)+a) if a and doubled(p) else 0


def minimum(raw, r):
    """Prices through two edges, omitting own price on the inside."""
    def visit(t, word, d):
        a, children = t
        p = phase(d)
        if type(a) is not int or not 0 <= a <= 7-p or (a and d < 3):
            raise ValueError("outside height-seven bounds")
        own = S*r[p, word+(a,)] if a else 0
        sub = [visit(c, word[1:]+(a,), d+1) for c in children]
        one = max([own]+[x[0] for x in sub])
        under = max((x[1] for x in sub), default=0)
        kids = tuple(x[2] for x in sub)
        return own, one, (max(own, under), ((under, kids),) if doubled(p) else kids)
    return visit(raw, (0, 0, 0), 0)[2]


def freight(u):
    """A phase-0 or phase-1 six under a label of at least two."""
    return any(x >= 2 and any(y >= 6 for y, _ in xs)
               for _, ws in u[1] for x, xs in ws)


def exposed(p, u):
    """A future argument outside the small ceiling, in a younger branch."""
    return any((p == 0 and x >= 4) or (x >= 2 and any(y >= 3 for y, _ in xs))
               for _, ws in u[1] for x, xs in ws)


def ceiling(r, p, x, inside, w):
    """Recover the largest paid ceiling, without a provenance annotation."""
    j = (p+1) % 5
    for i in range(7-(p+2) % 5):
        if any(S*r[j, (i, w, x, g)] > inside-(7-j)+g
               for g in range(1, min(x, MARKS[j])+1)):
            return i
    return 7-(p+2) % 5


def gap_check(r, p, t, inside, path, ancestors):
    x, xs = t
    if not x or x > 7-p-1:
        raise ValueError("unexpected split label")
    if p == 1 or not any(y for y, _ in xs):
        return None  # no marked child can acquire a price
    w = ancestors[-1]
    k = ceiling(r, p, x, inside, w[0])
    if k == 7-(p+2) % 5:
        return k
    if not k or len(ancestors) < 3 or x > 2:
        raise ValueError(("unpaid ceiling", path, k))
    u, v = ancestors[-2], ancestors[-3]
    if v[0] > k or any(b > x or any(y > x or any(a > k for a, _ in ys)
                                     for y, ys in bs)
                       for b, bs in w[1][path[-1]:]):
        raise ValueError(("right family", path, k))
    if any(b > k+2 or any(y > k+1 for y, _ in bs)
           for _, ws in u[1][path[-2]:] for b, bs in ws):
        raise ValueError(("return through u", path, k))
    if w[0]:
        q, z = ([(0, ())]*5+list(ancestors))[-5:-3]
        if q[0] > k+2 or z[0] > k+1 or any(
                b > k+2 for _, us in v[1][path[-3]:] for _, ws in us for b, _ in ws):
            raise ValueError(("return through v", path, k))
    return k


def audit(raw, paint, r, stats=None):
    """Check all simultaneous invariants, including the two levels of credit."""
    low = minimum(raw, r)
    stats = Counter() if stats is None else stats

    def visit(t, s, m, path, ancestors, paid, high=0):
        p = phase(len(path))
        a, children = t
        outer = s[0]
        if (type(outer) is not int or outer < max(m[0], inherited(p, a, paid[-1] if paid else 0))
                or (not path and outer)):
            raise ValueError(("outer", path))
        if doubled(p):
            if len(s[1]) != 1:
                raise ValueError("expected exactly one inner node")
            s, m = s[1][0], m[1][0]
        inner, sub = s
        if type(inner) is not int or not m[0] <= inner <= outer:
            raise ValueError(("inner", path))
        if inner < outer:
            k = gap_check(r, p, t, inner, path, ancestors)
            stats["gap", p, k] += 1

        # Permit extra numerical arguments before the initial seven.
        largest = 0
        for child in reversed(children):
            if child[0] < largest and not (p == 4 and not a and child == hs.leaf(0)):
                raise ValueError(("sibling order", path))
            largest = max(largest, child[0])
        if a == 7 and not all(map(frames.pure, children)):
            raise ValueError("positive descendant of a seven")
        if p == 4 and a >= 2 and largest == 7:
            raise ValueError("seven under a large phase-four parent")
        if high:
            stats["senior", p] += 1
            if inner < HIGH + (0, 1, 7, 14)[high]+a:
                raise ValueError(("senior family", path))
        if p in (2, 3) and freight(t):
            stats["freight"] += 1
            stats["freight", p] += 1
            if inner < HIGH:
                raise ValueError(("buried six", path))

        # In the notation q,z,v,u,w,x,y, this node is v.
        if p in (1, 2) and any(u < largest and any(w > u for w, _ in us)
                               for u, us in children):
            raise ValueError(("younger descendant", path))
        if p in (1, 2) and a <= 1 and largest:
            j = (p-2) % 5
            z = ancestors[-1][0]
            q, siblings = ancestors[-2]
            big = max(c[0] for c in siblings)
            c = cost(r, j, a, largest)
            if z >= 3 or (q >= 2 and big >= 3) or q >= 4:
                stats["fund", j] += 1
                if (min(paid[-1], inner) < c+1+largest or any(
                        ss[0] < c+1+u for (u, _), ss in zip(children, sub, strict=True))):
                    raise ValueError(("family payment", path))
            for child, ss in zip(children, sub, strict=True):
                u = child[0]
                if u < largest:
                    if exposed(j, child):
                        stats["retained", j] += 1
                        if ss[0] <= c:
                            raise ValueError(("lost credit", path))

        senior = False
        for i, (child, ss, mm) in enumerate(zip(children, sub, m[1], strict=True)):
            senior |= p in (4, 0) and child[0] >= 6
            visit(child, ss, mm, path+(i,), ancestors+(t,), paid+(inner,),
                  3 if senior else max(0, high-1))

    visit(raw, paint, low, (), (), ())
    return stats

class Seven:
    """Verified rank table and one-step compiler into note 330's game."""

    def __init__(self, ranks):
        self._ranks = MappingProxyType(dict(ranks))
        self.checks = verify(self._ranks)

    @property
    def ranks(self):
        return self._ranks

    def valid(self):
        return bool(self.checks)

    def annotated(self, raw, *, uniform=False):
        """Start with minimum local paint, adding senior credit top down."""
        floor = S*max(self.ranks.values()) if uniform else 0

        def build(t, m, d, parent, high):
            a, children = t
            p = phase(d)
            value = max(m[0], inherited(p, a, parent), floor if d else 0)
            if high:
                value = max(value, HIGH+(0, 1, 7, 14)[high]+a)
            if p in (2, 3) and freight(t):
                value = max(value, HIGH)
            if doubled(p):
                m = m[1][0]
            kids = []
            senior = False
            for child, mm in zip(children, m[1], strict=True):
                senior |= p in (4, 0) and child[0] >= 6
                kids.append(build(child, mm, d+1, value, 3 if senior else max(0, high-1)))
            inside = value, tuple(kids)
            return (value, (inside,)) if doubled(p) else inside

        paint = build(raw, minimum(raw, self.ranks), 0, 0, 0)
        audit(raw, paint, self.ranks)
        return paint

    def advance(self, raw, paint, n, stats=None):
        """Retain the returned paint between calls. Counts may vary per move."""
        if type(n) is not int or n < 1:
            raise ValueError("positive repetition count required")
        audit(raw, paint, self.ranks)
        stats = Counter() if stats is None else stats
        target, _ = hs.raw_step(raw, 3, 2, n)
        path = hs.head(raw)
        a = hs.at(raw, path)[0]
        p = phase(len(path))
        tip = pos(path)
        tree, actions = paint, []

        def emit(op, q, k=0):
            nonlocal tree
            act = op, q, k
            tree = hr.game_step(tree, act)
            actions.append(act)

        def strip(q, leave=0):
            while len(hs.at(tree, q)[1]) > leave:
                emit("prune", q+(0,))

        def lower(q, value):
            if hs.at(tree, q)[0] < value:
                raise ArithmeticError(("shortfall", q, value))
            if hs.at(tree, q)[0] > value:
                emit("lower", q, value)

        def compress(q, count, distance):
            # Contract complete contexts to single edges, keeping the last.
            for _ in range(count):
                for _ in range(distance-1):
                    strip(q, 1)
                    emit("contract", q)
                strip(q, 1)
                q += (0,)
            return q

        if doubled(p):
            emit("prune", tip+(0,))
        if not a:
            lower(tip, 0)
            if len(path) == 1:
                emit("prune", tip)
            elif doubled((p-1) % 5):
                emit("zero", tip, 2)
                spare = tip[:-2]+(1,)
                strip(spare)
                lower(spare, 0)
                emit("zero", spare, n)
            else:
                emit("zero", tip, n)
        else:
            need = minimum(target, self.ranks)
            start = len(pos(path[:-2]))
            b = min(hs.at(tree, tip[:i])[0] for i in range(start, len(tip)+1))
            parent = hs.at(tree, tip[:-1])[0]
            due = inherited(p, a-1, parent)
            split = due >= b
            dest = pos(path+(0, 0), True)
            slide = (split and p in (4, 0) and
                     hs.at(need, pos(path+(0,), True))[0] < b)
            if split:
                stats["slide" if slide else "split", p] += 1
                length = 4 if slide else 2
                distance = len(tip)-len(hs.base(tree, tip))
                emit("reserve", tip, (length, ()))
                tip = compress(tip, length-1, distance)
                strip(tip)
            lower(tip, b)

            # Use the old inner W as anchor. Raise only eligible branches.
            base = hs.base(tree, tip)
            w = pos(path[:-3], True)
            if len(w) < len(base):
                raise ArithmeticError("cannot reach W")
            changes = []

            def raise_below(t, q):
                if t[0] < b-1:
                    changes.append((q, b-1))
                for i, sub in enumerate(t[1]):
                    raise_below(sub, q+(i,))

            for j, sub in enumerate(hs.at(tree, w)[1][:-1]):
                if sub[0] < b:
                    raise_below(sub, w[len(base):]+(j,))
                elif doubled((p+3) % 5) and sub[0] > sub[1][0][0]:
                    stats["read gap", (p+3) % 5] += 1

            distance = len(w)-len(base)
            required = len(dest)-len(tip)
            extra = max(0, required-distance)
            emit("subtree", tip, (1+extra, tuple(changes)))
            here = compress(tip, extra, len(tip)-len(base))
            for _ in range(max(0, distance-required)):
                strip(here, 1)
                emit("contract", here)
            while len(here) < len(dest):
                strip(here, 1)
                here += (0,)
            emit("prune", here+(len(hs.at(tree, here)[1])-1,))

            # Keep all of W's supplied inner paint. Use the retained suffix
            # to protect a six three raw edges below a newly built L2.
            for j in (0, 1):
                q = path+(0,)*j
                ph = (p+j) % 5
                outer, inner = pos(q), pos(q, True)
                inherited_due = inherited(ph, a-1, hs.at(tree, outer[:-1])[0])
                value = max(b-1, inherited_due, hs.at(need, outer)[0])
                if j == 1 and ph in (2, 3) and freight(hs.at(target, q)):
                    value = max(value, HIGH)
                    stats["retained suffix"] += 1
                    stats["suffix", ph] += 1
                lower(outer, value)
                if inner != outer:
                    lower(inner, b-1 if split and j == int(slide) else value)
            outer = pos(path+(0, 0))
            if outer != dest:
                lower(outer, hs.at(tree, dest)[0])

        if not actions:
            raise ArithmeticError("empty descent")
        audit(target, tree, self.ranks, stats)
        return target, tree, actions


@cache
def certificate():
    return Seven(hr.load(TABLE))


def certify_seven(indices):
    frames.check_indices(indices)
    proof = certificate()
    proof.annotated(hs.initial(7, 3))
    return proof


def main():
    proof = certificate()
    print("height seven:", len(proof.ranks), "positive windows, largest rank", max(proof.ranks.values()))
    print(dict(proof.checks))
    if synthesize() != proof.ranks:
        raise ArithmeticError("table reconstruction failed")
    for indices in product((1, 2), repeat=5):
        certify_seven(indices)
    print("32/32 supports, including D at seven")
    print("First positive input outside this proof: 8")


if __name__ == "__main__":
    main()
