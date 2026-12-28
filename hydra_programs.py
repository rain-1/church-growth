"""Classify single occurrences of the copying operators (notes 315–317 and 340–347).

Use --census N for exact counts by size and --audit N for direct checks
of the hydra family with depth >= 3, copies >= depth through N bits.
"""
import argparse
from collections import Counter
import csv
from dataclasses import dataclass
from functools import cache
from math import comb
from pathlib import Path

import blc
from symbolic import app, lam


def operator(depth, copies, *, order=None):
    """Optionally permute just the a's, numbered from 1 at the left.

    The recognizer below still requires the original (identity) order.
    """
    if any(type(x) is not int or x < 1 for x in (depth, copies)):
        raise ValueError("positive depth and copy count required")
    slots = tuple(range(1, depth))
    if order is not None:
        order = tuple(order)
        if any(type(x) is not int for x in order) or tuple(sorted(order)) != slots:
            raise ValueError("order must permute slots 1 through depth-1")
        slots = order
    t = 0
    for i in [depth]*copies + [depth-i for i in slots] + [0]:
        t = t, i
    for _ in range(depth+1):
        t = (t,)
    return t


def program(depth, copies, clock="linear", *, order=None):
    h = operator(depth, copies, order=order)
    if clock == "linear":
        t = 0, h
    elif clock == "power":
        t = (0, 0), h
    elif clock == "square":
        t = 0, (0, h)
    else:
        raise ValueError(clock)
    for _ in range(depth+1):
        t = t, 0
    return (t,)


# Each state stores (number of right arguments capped at d+1, zero
# status, number of initial iterator leaves capped at two).
# Before the final argument, "H0" or "H1" is a suspended operator
# evaluated at a hypothetical final Z, without the final application to Z.
START = (0, "H1", 0)


def advance(depth, copies, state, side, bit, leaves):
    r, zero, count = state
    if side == "L":
        if r == 0:
            count = min(2, count + leaves)
        return r, zero if bit else "I", count
    if side != "R":
        raise ValueError(side)
    if zero in ("Z", "I"):
        z = "I" if zero == "Z" or bit else "Z"
    elif r == depth:
        z = "I" if bit or zero == "H0" else "Z"
    else:
        a = False if r == 0 else zero == "H1"
        for _ in range(copies if r == 0 else 1):
            a = not a or bit
        z = "H1" if a else "H0"
    return min(r+1, depth+1), z, count


@dataclass(frozen=True)
class Proof:
    depth: int
    copies: int
    state: tuple

    @property
    def numerical_tail(self):
        if self.state[0] <= self.depth:
            return False
        if self.state[2] == 0 or self.copies == 1 or self.copies >= self.depth-1:
            return True
        return None

    @property
    def strict(self):
        if self.numerical_tail is False or self.state[1] == "I":
            return False
        return self.numerical_tail

    @property
    def result(self):
        if self.numerical_tail is False:
            return "shape"
        if self.numerical_tail is None:
            return "open" if self.strict is None else "fails_zero_tail_open"
        return "strict" if self.strict else "I_at_zero"

    def klammer_level(self, n):
        """Largest level guaranteed by the capped initial clock, report 347."""
        if self.lower != "above_small_veblen" or n < 4:
            return None
        height = n ** self.state[2]
        return height - 5 if height >= 5 else None

    @property
    def lower(self):
        if (self.depth, self.copies) == (3, 2) and self.numerical_tail and self.state[2]:
            return "above_small_veblen"
        if self.depth == 3 and self.copies >= 3 and self.numerical_tail:
            return ("", "above_58_minus", "above_third_diagonal")[self.state[2]]
        return ""


def recognize(t):
    """One closed H leaf in a binary tree over H and the input m."""
    if not lam(t):
        return None

    def walk(w):
        if w == 0:
            return False, 1
        if lam(w):
            op = w
            d = -1
            while lam(w):
                d += 1
                w = w[0]
            args = []
            while app(w):
                w, a = w
                args.append(a)
            c = len(args)-d
            if d >= 1 and c >= 1 and op == operator(d, c):
                return Proof(d, c, START)
            return None
        if not app(w):
            return None
        a, b = map(walk, w)
        if a is None or b is None:
            return None
        if isinstance(a, Proof) and isinstance(b, Proof):
            return None
        if isinstance(a, Proof) or isinstance(b, Proof):
            p, side, sibling = (a, "R", b) if isinstance(a, Proof) else (b, "L", a)
            return Proof(p.depth, p.copies, advance(p.depth, p.copies, p.state, side, *sibling))
        return not a[0] or b[0], a[1]+b[1]

    p = walk(t[0])
    return p if isinstance(p, Proof) else None


@cache
def plain(leaves):
    """Multiplicity of input-only trees by their implication bit at zero."""
    if leaves == 1:
        return (1, 0)
    r = [0, 0]
    for k in range(1, leaves):
        for a, left in enumerate(plain(k)):
            for b, right in enumerate(plain(leaves-k)):
                r[not a or b] += left*right
    return tuple(r)


def census(depth, copies, limit, *, lower=None):
    """Count terms by the unique path from H to the root, without listing them."""
    base = 2+len(blc.encode(operator(depth, copies)))
    states = []
    for m in range((limit-base)//4+1):
        acc = Counter({START: 1}) if m == 0 else Counter()
        for k in range(1, m+1):
            for bit, freq in enumerate(plain(k)):
                if freq:
                    for side in "LR":
                        for state, mult in states[m-k].items():
                            acc[advance(depth, copies, state, side, bit, k)] += mult*freq
        states.append(acc)
        if sum(acc.values()) != comb(2*m, m):
            raise ArithmeticError("marked Catalan count failed")
        row = Counter()
        for state, mult in acc.items():
            p = Proof(depth, copies, state)
            row[p.result] += mult
            label = p.lower if lower is None else lower(p)
            if label:
                row[label] += mult
                if p.strict:
                    row["strict_"+label] += mult
        yield base+4*m, row


def families(limit, *, hydras_only=False):
    d = 3
    while 2+len(blc.encode(operator(d, d if hydras_only else 1))) <= limit:
        c = d if hydras_only else 1
        while 2+len(blc.encode(operator(d, c))) <= limit:
            yield d, c
            c += 1
        d += 1


OUT = Path("results/hydra-programs.csv")
# Preserve the original ledger schema. New growth columns for H_{3,2}
# are exported separately by hydra_veblen.py.
COLUMNS = ("shape", "strict", "I_at_zero", "open", "fails_zero_tail_open",
           "above_58_minus", "above_third_diagonal",
           "strict_above_58_minus", "strict_above_third_diagonal")


def save(limit, path=OUT):
    with path.open("w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(("depth", "copies", "bits", *COLUMNS))
        for d, c in families(limit):
            for bits, counts in census(d, c, limit):
                w.writerow((d, c, bits, *(counts[k] for k in COLUMNS)))

def trees(m, op=None):
    """Use exactly m ordinary leaves, and one distinguished leaf if supplied."""
    if not m:
        if op is not None:
            yield op
        return
    if op is None and m == 1:
        yield 0
    for k in range(m+1):
        for a, b in ([(None, None)] if op is None else [(None, op), (op, None)]):
            if k == 0 and a is None or k == m and b is None:
                continue
            for x in trees(k, a):
                for y in trees(m-k, b):
                    yield x, y


def audit(limit):
    from atlas import numeral
    from last_loss import contract, literal

    def reduce(t):
        for _ in range(500):
            v = contract(t)
            if v is None:
                return t
            t = v
        raise TimeoutError("no decision from a timeout")

    totals = Counter()
    for d, c in families(limit, hydras_only=True):
        op = operator(d, c)
        for m, (size, expected) in enumerate(census(d, c, limit)):
            got = Counter()
            for body in trees(m, op):
                t = (body,)
                bits = blc.encode(t)
                if len(bits) != size or blc.parse(bits) != t:
                    raise ArithmeticError(bits)
                p = recognize(t)
                one = reduce((t, numeral(1)))
                if p.numerical_tail is False:
                    if literal(one):
                        raise ArithmeticError(("unexpected numeral", bits))
                elif one != numeral(1) or reduce((t, numeral(0))) != (
                        numeral(0) if p.strict else (0,)):
                    raise ArithmeticError(("boundary mismatch", bits))
                got[p.result] += 1
                if p.lower:
                    got[p.lower] += 1
                    if p.strict:
                        got["strict_"+p.lower] += 1
            if got != expected:
                raise ArithmeticError((d, c, m, got, expected))
            totals.update(got)
    return totals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=int)
    parser.add_argument("--census", type=int)
    parser.add_argument("terms", nargs="*")
    args = parser.parse_args()
    if args.census:
        save(args.census)
    if args.audit:
        print(audit(args.audit))
    for bits in args.terms or [blc.encode(program(3, c, clock)) for c in (1, 2, 3, 4)
                               for clock in ("linear", "power")]:
        p = recognize(blc.parse(bits))
        print(len(bits), bits, p.result if p else "unsupported", p.lower if p else "")
