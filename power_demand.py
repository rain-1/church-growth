"""Find a compulsory cycle through powers of tower levels. See note 270."""
from dataclasses import dataclass
from functools import lru_cache

from proof37 import homogeneous
from stack_round42 import split
from symbolic import I, app, lam
from tier35 import simplify

# A cell (i, y) asks for X_i y with i > 0. Integer tags denote the following.
# 0 is a numeral, i > 0 is a single X_i, -i is an arbitrary long power of X_i.
# All numerical indices and long power counts are >=2 of the chosen parity.
N = 0
ID = 'I'


class Wait(Exception):
    """If cell is present, exposing the result requires this cell at weak head."""
    def __init__(self, cell=None):
        super().__init__(cell)
        self.cell = cell


def spine(t):
    args = []
    while app(t):
        args.append(t[1])
        t = t[0]
    return t, tuple(reversed(args))


def propagates(body):
    """X_i y starts with (y^[r] X_{i-1}) y. Demand descends on N and I."""
    head, args = spine(body)
    if head != 0 or len(args) < 2 or args[1] != 0:
        return False
    t = args[0]
    while app(t) and t[0] == 0:
        t = t[1]
    return t == 1


class Table:
    def __init__(self, body, seed, parity):
        if spine(body)[0] != 0 or seed not in (N, ID) or parity not in (0, 1):
            raise ValueError('need an argument-headed step, N or I seed, and parity')
        self.body, self.seed, self.parity = body, seed, parity
        self.facts = {}
        self.used = set()

    def single(self, i, y):
        key = i, y
        if key not in self.facts:
            raise Wait(key)
        self.used.add(key)
        return self.facts[key]

    def apply(self, x, y):
        if x == ID:
            return y
        if x == N:
            return y if y in (ID, N) else -abs(y)
        if x > 0:
            return self.single(x, y)
        # Every represented count includes this prefix. Later calls are
        # hypothetical, so their failure cannot give a mandatory edge.
        for _ in range(2 + self.parity):
            y = self.single(-x, y)
        try:
            if self.single(-x, self.single(-x, y)) == y:
                return y
        except Wait:
            pass
        raise Wait()

    def unfold(self, key):
        i, y = key
        env = y, (i-1 if i > 1 else self.seed), N

        def run(t):
            if type(t) is int:
                return env[t]
            if t == I:
                return ID
            if not app(t):
                raise Wait()
            x = run(t[0])
            try:
                arg = run(t[1])
            except Wait:
                # A numeral can conceal the unfinished computation under λ.
                if x == N:
                    raise Wait() from None
                raise
            return self.apply(x, arg)

        return run(self.body)

    def evaluate(self, key):
        self.used.clear()
        try:
            return self.unfold(key), None
        except Wait as w:
            return None, w.cell

    def saturate(self, h):
        tags = (N, ID, *(j for i in range(1, h+1) for j in (i, -i)))
        deps = {}
        changed = True
        while changed:
            changed = False
            for i in range(1, h+1):
                for y in tags:
                    key = i, y
                    if key in self.facts:
                        continue
                    result, _ = self.evaluate(key)
                    if result is not None:
                        self.facts[key] = result
                        deps[key] = self.used.copy()
                        changed = True
        return deps


@dataclass(frozen=True)
class Proof:
    finite: tuple  # (i, argument, result) in derivation order
    path: tuple    # forced cells including the repeated endpoint


def valid_tag(tag, h):
    return tag == ID or (type(tag) is int and -h <= tag <= h)


def replay(body, seed, parity, start, proof):
    """Check a proposed derivation without search, guesses or recursive facts."""
    h, arg = start
    if h < 1 or not valid_tag(arg, h) or not proof.path or proof.path[0] != start:
        return False
    if proof.path[-1] not in proof.path[:-1]:
        return False
    table = Table(body, seed, parity)
    for i, y, z in proof.finite:
        if not (1 <= i <= h and valid_tag(y, h) and valid_tag(z, h)):
            return False
        key = i, y
        if key in table.facts or table.evaluate(key)[0] != z:
            return False
        table.facts[key] = z
    for parent, child in zip(proof.path, proof.path[1:]):
        if not (1 <= parent[0] <= h and valid_tag(parent[1], h)):
            return False
        if child is None or table.evaluate(parent)[1] != child:
            return False
    return True


@lru_cache(maxsize=2048)
def discover(body, seed, parity, start):
    h, arg = start
    if h < 1 or not valid_tag(arg, h) or spine(body)[0] != 0:
        return
    table = Table(body, seed, parity)
    deps = table.saturate(h)
    path, needed = [], set()
    key = start
    while key not in path:
        path.append(key)
        _, key = table.evaluate(key)
        if key is None:
            return
        needed.update(table.used)
    path.append(key)
    # Slice the finite proof backwards, including the two-step stability tests.
    for cell in reversed(table.facts):
        if cell in needed:
            needed.update(deps[cell])
    facts = tuple((*cell, result) for cell, result in table.facts.items() if cell in needed)
    proof = Proof(facts, tuple(path))
    if not replay(body, seed, parity, start, proof):
        raise ValueError('proof search and replay disagree')
    return proof


def clock(counts, n, cap):
    """Compute min(height,cap) for a product of homogeneous numeral indices."""
    def val(t):
        if t == 0:
            return min(n, cap)
        return min(val(t[1]) ** val(t[0]), cap)
    total = 1
    for t in counts:
        total = min(total * val(t), cap)
    return total


def shapes(t):
    for f in dict.fromkeys((t, simplify(t))):
        if not lam(f):
            continue
        for counts, op, seed, tail in split(f[0]):
            if not tail or not lam(op) or spine(op[0])[0] != 0:
                continue
            if not (seed == I or homogeneous(seed)):
                continue
            if tail[0] == I or homogeneous(tail[0]):
                yield (tuple(counts), op[0], ID if seed == I else N,
                       ID if tail[0] == I else N)


def certificate(t, *, limit=8):
    for counts, body, seed, arg in shapes(t):
        for n in range(2, limit+2):
            h = clock(counts, n, limit+1)
            lower = 1 if propagates(body) else h
            for level in range(lower, min(limit, h)+1):
                if proof := discover(body, seed, n % 2, (level, arg)):
                    return n, level, proof


def prove(t):
    if hit := certificate(t):
        n, level, proof = hit
        return 'no', f'demand-{level}-{len(proof.finite)}-{len(proof.path)-1}', n


def tag_name(t):
    if t == ID or t == N:
        return 'I' if t == ID else 'N'
    return ('X' + str(abs(t))) + ('^p' if t < 0 else '')


def cell_name(cell):
    i, y = cell
    return f'X{i}({tag_name(y)})'


def describe(proof):
    facts = ' '.join(f'{cell_name((i,y))}={tag_name(z)}' for i,y,z in proof.finite)
    path = ' -> '.join(map(cell_name, proof.path))
    return facts, path


if __name__ == '__main__':
    import sys
    import blc
    for b in sys.argv[1:]:
        hit = certificate(blc.parse(b))
        if not hit:
            print(b, 'unknown')
            continue
        n, h, proof = hit
        print(b, 'input', n, 'height', h)
        print(*describe(proof), sep='\n')
