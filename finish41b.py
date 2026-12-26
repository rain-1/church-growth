"""Parity and near-diagonal comparisons for the 41-bit frontier. Notes 200–202 and 211."""
from functools import cache

from blocks_bound import named
from last_loss import contract
from atlas import numeral
from tier35 import reduce_pass, simplify


PAIR = named(r"D (\a\b.(\c.b c c) (a b a))")
BLOCK = named(r"\m.(\b.b m (b b)) (\a\b.a b (b a))")
STRIP = named(r"\m.(\b.b b b) (m m (\a\b.b m a))")
GAP = named(r"\m.(\b.b b (b b) b) (\a\b.b m a)")
FAILURE = {"towers-diverge": 4, "return-block": 2, "fifteen-strip": 2}


def table(step):
    """Compute block products by height and count at input two or four."""
    m = 4 if step == GAP else 2
    cap = 256 if step == GAP else 16

    def pack(k):
        return k if k < cap else cap + k % cap

    def tower(i):
        return (i, 1) if i else (0, m)

    @cache
    def act(a, b):
        i, k = a
        if not i:
            j, p = b
            return j, pack(p * k if j else p**k)
        trail = []
        prev = tower(i-1)
        for t in range(2*cap + 1):
            if k < cap and t == k:
                return b
            if b in trail:
                start = trail.index(b)
                period = t - start
                if k >= cap and (start > cap or cap % period):
                    raise ValueError("unverified abstract cycle")
                return trail[start + (k-start) % period]
            trail.append(b)
            if step == BLOCK:
                b = act(act(prev, b), act(b, prev))
            elif step in (STRIP, GAP):
                b = act(act(b, tower(0)), prev)
            else:
                raise ValueError("unknown step family")
        raise ValueError("unverified abstract power")

    return act, tower


def small_block():
    act, y = table(BLOCK)
    try:
        # A_i=Y_i T. At input 2, A_1=(M T)Y_1=Y_3.
        a = y(3)
        trace = [a]
        for j in range(2, 7):
            a = act(a, y(j))
            trace.append(a)
        u = act(act(y(6), a), act(a, y(6)))
        return trace, u
    finally:
        act.cache_clear()


def strip(gap=15):
    """Check all base cells of the four-offset argument in note 202."""
    if gap not in (15, 255):
        raise ValueError("no strip theorem at this gap")
    act, y = table(STRIP if gap == 15 else GAP)
    powers = (4, 16) if gap == 15 else (256,)
    checked = 0
    try:
        for delta in (gap, -gap, gap+2, -gap-2):
            for i in range(7, 11+gap+2, 2):
                j = i + delta
                if not 7 <= min(i, j) <= 9:
                    continue
                for p in (1, *powers):
                    h, q = act(y(i), (j, p))
                    if delta % 4 == 1:
                        if h != j-2 or q not in powers:
                            raise ValueError("power check failed")
                    elif h or q not in powers:
                        raise ValueError("numeral check failed")
                    checked += 1
        return checked
    finally:
        act.cache_clear()


def prefix(t):
    for n in (0, 1):
        u = t, numeral(n)
        for _ in range(5000):
            v = contract(u)
            if v is None:
                if u != numeral(n):
                    return False
                break
            u = v
        else:
            return False
    return True


def prove(t):
    for f in (t, reduce_pass(t), simplify(t)):
        if f == PAIR and prefix(f):
            return "yes", "saturated-pair"
        if f == BLOCK and small_block()[1][0] == 0:
            return "no", "return-block"
        if f == GAP and strip(255) == 12:
            return "no", "towers-diverge"
        if f == STRIP and strip() == 18:
            return "no", "fifteen-strip"
    return None
