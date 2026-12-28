"""Bound full normal-form size with iteration summaries. Report 400.

The abstract counts are powers of two. Small ones are exact, and larger
ones retain the parity of the exponent. A failure is inconclusive.
"""
from functools import lru_cache

from literal49 import Actions, Cap, size
from verify_61 import M, parse, require

# These representatives are congruent to every member of their class
# modulo 48. A large actual count is at least 64.
REP = {"2": 2, "4": 4, "8": 8, "16": 16, "32": 32, "even": 64, "odd": 128}
PERIODS = (1, 2, 3, 4, 6, 8, 12, 16)
LIMIT = 4096


def count(n):
    require(n >= 2 and not n & (n-1), "not a power of two")
    if n < 64:
        return str(n)
    return "even" if n.bit_length() % 2 else "odd"


def passive(t, env):
    """Analyze the body under one binder, without looking through more.

    S = a lambda with neutral body where the variable is never an operator.
    A denotes its argument, which must be normalizable on use.
    """
    if isinstance(t, int):
        if not t:
            return "R"
        if t == 1:
            return "A"
        v = env[t-2]
        return v if v in ("R", "S") else None
    if len(t) == 1:
        return None
    f, a = map(lambda x: passive(x, env), t)
    return "R" if f in ("R", "S") and a is not None else None


class Orbit(Actions):
    def __init__(self, periods=PERIODS):
        self.budget = LIMIT
        self.periods = periods
        self.cycles = set()
        # Successful entries can be reused for all representatives. A
        # pending entry is never accepted as a completed subderivation.
        self.call = lru_cache(None)(self.call)
        self.normal = lru_cache(None)(self.normal)

    def evaluate(self, t, env):
        if isinstance(t, tuple) and len(t) == 1 and t != M:
            if passive(t[0], env) == "R":
                self.pay()
                return "S"
        return super().evaluate(t, env)

    def normal(self, a):
        if a in REP or a == "S":
            self.pay()
        else:
            super().normal(a)

    def call(self, f, a):
        self.pay()
        if f == "S":
            self.normal(a)
            return "R"
        if f in REP:
            if a in REP:
                # The exponent is even. For exponent >=8 the result
                # is already at least 256 with even binary logarithm.
                return count(REP[a] ** REP[f]) if REP[f] < 8 else "even"
            if a[0] == "I":
                return "I", a[1], count(REP[a[2]] * REP[f])
            return "I", a, f
        if f[0] == "I":
            _, g, k = f
            n = REP[k]
            orbit = [a]
            for j in range(1, 33):
                value = self.call(g, orbit[-1])
                if j == n:  # possible only for exact counts
                    return value
                for d in self.periods:
                    if j >= d and orbit[j-d] == value:
                        self.cycles.add((j-d, d))
                        return orbit[j-d + (n-j+d) % d]
                orbit.append(value)
            raise Cap
        return super().call(f, a)


def prove(t, periods=PERIODS):
    require(all(d > 0 and 48 % d == 0 for d in periods), "unsafe period")
    if size(t) > 400:
        return None
    machine = Orbit(periods)
    try:
        machine.normal(machine.evaluate(t, ()))
        return LIMIT - machine.budget, sorted(machine.cycles)
    except (Cap, RecursionError):
        return None
    finally:
        machine.call.cache_clear()
        machine.normal.cache_clear()


if __name__ == "__main__":
    from pathlib import Path
    from csv import DictReader

    for j in range(1, 101):
        k = 2**j
        require(REP[count(k)] % 48 == k % 48, "residue")
    ledger = Path(__file__).parent / "results/residual49.tsv"
    found = set()
    with ledger.open() as stream:
        for i, row in enumerate(DictReader(stream, delimiter="\t"), 1):
            if row["status"] != "open" or row["blc"] != row["representative"]:
                continue
            t = parse(row["blc"])
            if proof := prove(t):
                found.add(i)
                print(i, *proof)
                if i == 86:
                    require(not prove(t, (1, 2, 4, 8, 16)), "period control")
    require(found == {71, 72, 86, 98}, "orbit coverage")
