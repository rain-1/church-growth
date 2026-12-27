"""An affine obstruction to a bounded supply of reserves. See note 329.

Use two projections of a symbolic run, j=0 and j=1. The script forces
positive b+j or constant zero. All insertions are (b-1)+j. In particular
the zero at j=0 from a positive activation can be the variable j.
"""
import hydra_forcing as hf
import hydra_stack as hs


def pair_script(script, offset):
    """The same forced moves at any nonnegative offset, retaining five copies."""
    if type(offset) is not int or offset < 0:
        raise ValueError("nonnegative offset expected")
    t = hs.initial(5+offset, 3)
    for command in script.split():
        if not command.isdecimal() or len(command) < 2:
            raise ValueError("expected depth and a single digit")
        d, b = int(command[:-1]), int(command[-1])
        event = hf.fire(t, d, b+offset if b else 0)
        yield event
        t = event.after


def together(left, right):
    """Zip the two projections, keeping the repeated branches shared."""
    memo = {}

    def visit(a, b):
        key = id(a), id(b)
        if key not in memo:
            i, j = a[0], b[0]
            if j != i+1 and (i or j):
                raise ValueError("expected constant zero or a shifted letter")
            forest = tuple(visit(x, y) for x, y in zip(a[1], b[1], strict=True))
            memo[key] = (i, j), forest
        return memo[key]

    return visit(left, right)


FIXED_SPINE = {0, 1, 2, 26, 27, 32}


def diagram(offset):
    """Only six positions in the old 60-node witness stay constant."""
    if type(offset) is not int or offset < 0:
        raise ValueError("nonnegative offset expected")

    def visit(t, d, spine):
        a, f = t
        label = a if spine and d in FIXED_SPINE else a+offset
        return label, tuple(visit(c, d+1, spine and i == len(f)-1)
                            for i, c in enumerate(f))
    return visit(hf.witness(), 0, True)


def check_diagram():
    a, b = (list(pair_script(hf.SCRIPT, j))[-1].after for j in (0, 1))
    u, v = diagram(0), diagram(1)
    if not hf.contains(together(u, v), together(a, b)):
        raise ValueError("no common ordered matching")
    return u, v


def lift(key, offset):
    r, word = key
    return r, tuple(x+offset for x in word)


class SharedEdges:
    """Present only edges whose entire windows have slope one on both sides."""
    def __init__(self, base, raised):
        if base.path != raised.path:
            raise ValueError("inconsistent observation paths")
        self.base = base
        self.raised = raised
        self.path = base.path

    def edges(self, memory):
        possible = set(self.raised.edges(memory))
        for x, y, cost, p, q in self.base.edges(memory):
            if (lift(x, 1), lift(y, 1), cost, p, q) in possible:
                yield x, y, cost, p, q


def from_diagram():
    u, v = check_diagram()
    other = {e.path: e for e in hf.pending(v)}
    for e in hf.pending(u):
        yield SharedEdges(e, other[e.path])


def wide():
    for line in hf.WIDE.read_text().splitlines():
        for a, b in zip(pair_script(line, 0), pair_script(line, 1), strict=True):
            yield SharedEdges(a, b)


def check(memory=3, offset=0):
    """Exhibit a cycle with all weak comparisons above the given cutoff."""
    if memory not in range(3, 8) or type(offset) is not int or offset < 0:
        raise ValueError("memory 3 through 7 and nonnegative offset required")
    if memory == 3:
        # Keep the original three-ancestor cycle for ease of comparison.
        edges = {}
        for e in from_diagram():
            for x, y, strict, p, q in e.edges(memory):
                edges[x, y, strict] = len(e.path), len(p), len(q)
        rows = []
        c = hf.CYCLE
        for x, y, strict in zip(c, c[1:]+c[:1], (0, 1, 1, 0, 1, 0)):
            rows.append((x, y, strict, *edges[x, y, strict]))
    else:
        rows = hf.cycle(wide(), memory)
    if not rows or not any(r[2] for r in rows):
        raise ArithmeticError("missing strict cycle")
    for row, nxt in zip(rows, rows[1:]+rows[:1]):
        if row[1] != nxt[0] or min(row[0][1][-1], row[1][1][-1]) < 1:
            raise ArithmeticError("broken chain")
    return [(lift(x, offset), lift(y, offset), *tail) for x, y, *tail in rows]


if __name__ == "__main__":
    for m in range(3, 8):
        result = check(m, 1)
        print("input six, memory", m, "edges", len(result))
        if m in (3, 7):
            hf.describe(result)
