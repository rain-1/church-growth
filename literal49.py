"""Census of 49-bit closed BLC terms containing a literal Church two.

Run python3 -BO literal49.py ../lambweh > /tmp/frontier.tsv
The mathematical arguments and exact scope are in report 393.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import subprocess
import sys
import tempfile

from verify_61 import M, app, encode, parse, require

HERE = Path(__file__).resolve().parent
MELO = "0100011010000110011000000101101100000011100111010"


class Cap(Exception):
    """No conclusion."""


class Pump(Exception):
    """A forced application of the divergence lemma."""


def shown(t):
    if t == M:
        return "M"
    if isinstance(t, int):
        return str(t)
    return "(" + ("λ" if len(t) == 1 else "") + "".join(map(shown, t)) + ")"


# R = rigid, 2 = literal index two, N = index divisible by four and at least four.
# L = closure, I = iterator applied to its function, P = ignored binders.
# Equality of these descriptions carries no numerical equality assertion.
class Actions:
    def __init__(self):
        self.budget = 2000

    def pay(self):
        self.budget -= 1
        if self.budget < 0:
            raise Cap

    def normal(self, a):
        self.pay()
        if a in ("R", "2", "N"):
            return
        if a[0] == "P":
            self.normal(a[1])
        else:
            self.normal(self.call(a, "R"))

    def call(self, f, a):
        self.pay()
        if f == "R":
            self.normal(a)
            return "R"
        if f in ("2", "N"):
            if a in ("2", "N"):
                return "N"  # positive Church exponentiation
            if a[0] == "I":
                return "I", a[1], "N"  # composition multiplies counts
            return "I", a, f
        if f[0] == "P":
            if f[2] <= 1:
                raise Cap
            return "P", f[1], f[2] - 1
        if f[0] == "I":
            _, g, n = f
            if g[0] == "L":
                u, r = g[1], 0
                while isinstance(u, tuple) and len(u) == 1:
                    u, r = u[0], r + 1
                if r > 0 and u == r + 1:
                    return "P", a, (2 if n == "2" else 4) * r
            if n == "2":
                return self.call(g, self.call(g, a))
            # For n divisible by four it suffices to find a period dividing
            # four starting no later than state four. The concrete states may
            # continue changing. Only the abstract action must close.
            states = [a]
            for i in range(1, 9):
                states.append(self.call(g, states[-1]))
                for period in (1, 2, 4):
                    start = i - period
                    if 0 <= start <= 4 and states[start] == states[i]:
                        return states[start + (4 - start) % period]
            raise Cap
        _, body, env = f
        return self.evaluate(body, (a,) + env)

    def evaluate(self, t, env):
        self.pay()
        if isinstance(t, int):
            return env[t - 1] if t else "R"
        if t == M:
            return "2"
        if len(t) == 1:
            body, = t
            if (isinstance(body, tuple) and len(body) == 2 and body[1] == 1
                    and absent(body[0], 1)):
                v = self.evaluate(body[0], ("R",) + env)
                if v != "R":
                    return v  # a represented lambda makes this a beta equality
            while env and absent(body, len(env) + 1):
                env = env[:-1]
            return "L", body, env
        return self.call(self.evaluate(t[0], env), self.evaluate(t[1], env))


def absent(t, index):
    if isinstance(t, int):
        return t != index
    return all(absent(a, index + (len(t) == 1)) for a in t)


def bounded(t):
    machine = Actions()
    try:
        machine.normal(machine.evaluate(t, ()))
        return True
    except (Cap, RecursionError):
        return False


def size(t):
    if isinstance(t, int):
        return 1
    return 1 + sum(map(size, t))


B = (M,)
STRICT = ((app(1, app(1, M, 1)),), (app(1, app(1, B, 1)),),
          (app(1, M, 1, 1),))


class Reductions:
    def __init__(self):
        self.budget = 1000
        self.goals = 40

    def pay(self):
        self.budget -= 1
        if self.budget < 0:
            raise Cap

    def shift(self, t, by, depth=0):
        self.pay()
        if isinstance(t, int):
            return t + by if t > depth else t
        return tuple(self.shift(a, by, depth + (len(t) == 1)) for a in t)

    def sub(self, t, arg, index=1):
        self.pay()
        if isinstance(t, int):
            if t == index:
                return self.shift(arg, index - 1)
            return t - (t > index)
        return tuple(self.sub(a, arg, index + (len(t) == 1)) for a in t)

    def develop(self, t, shrink):
        if isinstance(t, int):
            return t
        if len(t) == 1:
            return (self.develop(t[0], shrink),)
        f, a = (self.develop(x, shrink) for x in t)
        candidate = f if shrink else t[0]
        if isinstance(candidate, tuple) and len(candidate) == 1:
            u = self.sub(f[0], a)
            if not shrink or size(u) <= size((f, a)):
                return u
        return f, a

    def forced(self, t, seek_pump=False):
        self.goals -= 1
        if self.goals < 0 or size(t) > 400:
            raise Cap
        if not seek_pump and bounded(t):
            return
        args = []
        while isinstance(t, tuple) and len(t) == 2:
            args.append(t[1])
            t = t[0]
        if isinstance(t, int):
            require(t == 0, "unbound variable")
            for a in args:
                self.forced(a, seek_pump)
        elif t in STRICT and args and args[-1] in STRICT:
            raise Pump
        else:
            # At an unconsumed binder, 0 denotes a permanently rigid variable.
            body = self.sub(t[0], args.pop() if args else 0)
            self.forced(app(body, *reversed(args)), seek_pump)


def classify(t):
    if bounded(t):
        return "actions"
    machine = Reductions()
    u = t
    try:
        for _ in range(8):
            v = machine.develop(u, True)
            if v == u:
                break
            u = v
            if bounded(u):
                return "actions-shrink"
        Reductions().forced(u, True)
    except Pump:
        return "pump"
    except (Cap, RecursionError):
        pass
    try:
        Reductions().forced(t)
        return "actions-head"
    except Pump:
        return "pump"
    except (Cap, RecursionError):
        pass
    machine = Reductions()
    try:
        for _ in range(7):
            if size(t) > 400:
                break
            if bounded(t):
                return "actions-parallel"
            t = machine.develop(t, False)
    except (Cap, RecursionError):
        pass
    return "unknown"


# Count all contexts with a distinguished occurrence, independently of the
# C++ unmarked enumeration. Choosing either occurrence among two gives two.
@lru_cache(None)
def marked(n, d, m):
    if n < 2:
        return int(n == 0 and m == 1)
    return (int(not m and n <= d + 1) + marked(n-2, d+1, m)
            + sum(marked(i, d, a) * marked(n-2-i, d, m-a)
                  for i in range(n-1) for a in range(m+1)))

def validate_flow(bits, proof):
    """Check all post-fixed-point constraints of Lambweh note 138.

    The search binary emits postorder IDs, then active cells and transfers.
    There are no assumptions about its choice of environments or addresses.
    """
    code = [None]

    def visit(t):
        node = t if isinstance(t, int) else tuple(map(visit, t))
        code.append(node)
        return len(code) - 1

    top = visit(parse("00" + bits))
    it = iter(map(int, proof))

    def seq():
        seq0 = []
        while (item := next(it)) != -1:
            seq0.append(item)
        return tuple(seq0)

    sites, nodes, binds = {}, {}, {}
    store = {0: {0}}
    need, normal = set(), set()
    while (i := next(it)) != -1:
        x, flags, env, values = next(it), next(it), seq(), set(seq())
        require(i > 0 and i not in store and 0 <= x < len(code), "cell")
        require(flags in (0, 1, 3) and all(a >= 0 for a in env), "flags")
        store[i] = values
        if not x:
            require(not flags and not env, "address")
            continue
        require((x, env) not in sites, "duplicate site")
        nodes[i] = x, env
        sites[x, env] = i
        if flags & 1:
            need.add(i)
        if flags & 2:
            normal.add(i)
    for i in it:
        v, a = next(it), next(it)
        require(a >= 0 and a not in nodes, "binding address")
        binds[i, v] = a

    root = sites[top, ()]
    require(root in need and root not in normal, "root")
    for i, (x, env) in nodes.items():
        t = code[x]
        if isinstance(t, int):
            a = env[t-1]
            require(a not in nodes and store[a] <= store[i], "variable")
        elif len(t) == 1:
            require(i in store[i], "lambda")
        else:
            f, y = t
            for v in store[sites[f, env]]:
                if not v:
                    s = sites[y, env]
                    require(s in need and (s not in normal or 0 in store[i]), "rigid")
                    continue
                lam, captured = nodes[v]
                body, = code[lam]
                a = binds[i, v]
                if not (isinstance(code[y], int) and a == env[code[y]-1]):
                    require(a != 0, "fresh")
                    if a in store:
                        require(store[sites[y, env]] <= store[a], "operand")
                require(store[sites[body, (a,) + captured]] <= store[i], "call")
        if i in need:
            for v in store[i]:
                if not v:
                    require(i in normal, "ready")
                else:
                    lam, captured = nodes[v]
                    body, = code[lam]
                    j = sites[body, (0,) + captured]
                    require(j in need and (j not in normal or i in normal), "readback")


def batch(command, programs):
    data = "".join(b + "\n" for b in programs)
    out = subprocess.run(command, input=data, capture_output=True, check=True, text=True)
    for b, line in zip(programs, out.stdout.splitlines(), strict=True):
        src, *rest = line.split()
        require(src == b, "reply")
        yield b, rest


def flow(exe, programs, budget, policies):
    remaining = []
    cmd = [exe, "full", str(budget), *map(str, policies)]
    for offset in range(0, len(programs), 400):
        for b, data in batch(cmd, programs[offset:offset+400]):
            policy, *proof = data
            if policy == "-1":
                require(not proof, "unexpected certificate")
                remaining.append(b)
            else:
                require(int(policy) in policies, "policy")
                validate_flow(b, proof)
    return remaining


def census(tmp, lambweh):
    exe, search = tmp / "scan", tmp / "lazy"
    for src, dst in [(HERE / "literal49.cpp", exe), (lambweh / "lazy_flow.cc", search)]:
        subprocess.run(["g++", "-std=c++17", "-O3", src, "-o", dst], check=True)

    def report(*args):
        print(*args, file=sys.stderr, flush=True)

    raw = subprocess.run([exe], capture_output=True, check=True, text=True)
    rows = [list(map(int, line.split())) for line in raw.stderr.splitlines()]
    require(len(rows) == 2, "multiplicities")
    for m, n, hard, top in rows:
        report("copies, programs, cutoffs, max direct bits", m, n, hard, top)
    require(rows[0][1] + 2 * rows[1][1] == marked(33, 0, 1), "marked count")
    hard = raw.stdout.splitlines()
    require(len(hard) == len(set(hard)) == sum(row[2] for row in rows), "cutoffs")
    for b in hard:
        require(len(b) == 49 and encode(parse(b)) == b, "round trip")
    survivors = flow(search, hard, 3000, (2, 3, 4))
    report("lazy flow", len(hard) - len(survivors))
    counts = Counter()
    pending = []
    for b in survivors:
        status = classify(parse(b))
        counts[status] += 1
        if status == "unknown":
            pending.append(b)
    report("symbolic", dict(counts))
    left = []
    largest = 0
    for b, (length,) in batch([exe, "refine"], pending):
        if int(length) == -1:
            left.append(b)
        else:
            largest = max(largest, int(length))
    report("longer direct, max bits", len(pending)-len(left), largest)
    residual = flow(search, left, 7300, (1, 11, 5, 13, 22, 6))
    residual = flow(search, residual, 14000, (7, 9, 15, 17, 23, 24, 31, 32, 34))
    report("further lazy flow", len(left)-len(residual))
    require(MELO in residual, "lost reference")
    report("remaining including Melo", len(residual))
    print("blc", "term", sep="\t")
    for b in sorted(residual):
        print(b, shown(parse(b)), sep="\t")


if __name__ == "__main__":
    sys.setrecursionlimit(4000)
    require(len(sys.argv) == 2, "pass the Lambweh directory")
    with tempfile.TemporaryDirectory() as work:
        census(Path(work), Path(sys.argv[1]))
