"""Compile Schütte symbols to 61-bit hydra projections, reports 346–347.

Use the same checked edits, parenthesis handling and outer readout as
the finite-slot compiler. A position is now itself a list, with one
higher raw label stored at its root.
"""
import csv
from dataclasses import dataclass, replace
from functools import cached_property

import sys

import hydra_programs as hp
import hydra_stack as hs
import klammer as k
from hydra_projection import M, S, Play, append
from hydra_veblen import Compiler as FiniteCompiler, singleton


@dataclass(frozen=True)
class Cell:
    items: tuple = ()
    slot: object = None       # a position cell if this node is a header
    headers: tuple = ()
    level: int = -1           # >= 0 for a principal summand
    root: int = 1             # > 1 for a position cell
    compact: bool = False     # position 1 may be just the trigger

    @property
    def atom(self):
        return self.level >= 0

    @cached_property
    def raw(self):
        if self.compact:
            if self.root < 2 or self.body != k.ONE:
                raise ValueError("only a position one may be compact")
            return hs.leaf(self.root)
        pos = (self.slot.raw,) if self.slot else ()
        return self.root, pos + tuple(t.raw for t in self.headers + self.items) + (S,)

    @cached_property
    def body(self):
        return sum((t.value for t in self.items), k.ZERO)

    @cached_property
    def slots(self):
        return tuple((h.slot.value, h.value) for h in self.headers)

    @cached_property
    def value(self):
        return k.symbol(self.level, self.slots, self.body) if self.atom else self.body

    def change(self, items):
        return normalize(replace(self, items=items))


UNIT = Cell(level=0)


def normalize(t):
    """Prune to groups when the value equals a position or an entry."""
    if not t.atom:
        return t
    if not t.headers and t.level:
        if t.body:
            raise ValueError("positive base needs a new position")
        return UNIT
    if t.value == (k.Atom(t.level, t.slots, t.body),):
        return t
    if t.value == t.body:
        return Cell(t.items)
    for h in t.headers:
        if t.value == h.value:
            return Cell((Cell(h.items),))
        if t.value == h.slot.value:
            return Cell((Cell((Cell(h.slot.items),)),))
    raise ValueError("unrecognized absorption")


def encode(a, root=1, compact=True):
    """Normal expression to a list. A position retains its higher root."""
    items = []
    for level, slots, b in a:
        heads = []
        for p, c in slots:
            q = encode(p, level + 2, compact)
            heads.append(Cell(encode(c, compact=compact).items, slot=q))
        body = encode(b, compact=compact).items
        items.append(Cell(body, headers=tuple(heads), level=level))
    return Cell(tuple(items), root=root, compact=compact and root > 1 and a == k.ONE)


class Compiler(FiniteCompiler):
    notation = k
    unit = UNIT

    def position(self, p, q):
        """At P--A--R, step the position Q within R and fire its copy."""
        if q.compact:
            self.counts["compact"] += 1
            lower = None
        else:
            self.trim(p + 2, (1, (q.raw,)))
            self.x += 1
            try:
                self.fan(p + 4)
                lower = self.visit(p + 3, q)
                if lower.value != k.step(q.value, self.x) or lower.root != q.root:
                    raise ValueError("wrong position step")
            finally:
                self.x -= 1
            self.repeat(p + 4)
            self.counts["position"] += 1
            if not lower.value:
                lower = None
        # The last copy of Q supplies its high root as a bare trigger.
        self.trim(p + 2, (1, ((lower.raw,) if lower else ()) + (hs.leaf(q.root),)))
        self.raw(p + 3, q.root)
        self.counts[f"fire_{q.root}"] += 1
        return lower

    def fold(self, d, node, atom):
        header = atom.headers[-1]
        higher = atom.headers[:-1]
        pos = header.slot
        p_succ = k.successor(pos.value)
        a_succ = k.successor(header.value)
        turns = self.x if p_succ and a_succ else 1
        self.counts["pos_succ" if p_succ else "pos_limit"] += 1
        self.counts["entry_succ" if a_succ else "entry_limit"] += 1
        rounds = []
        p = d
        for _ in range(turns):
            self.trim(p + 1, (1, tuple(h.raw for h in atom.headers)))
            self.fan(p + 3)
            lower = self.visit(p + 2, header)
            if lower.value != k.step(header.value, self.x):
                raise ValueError("wrong entry step")
            self.fan(p + 3)
            headers = higher + singleton(lower)
            # Leave older copies in A to fund the position request.
            newpos = self.position(p, pos)
            rounds.append((headers, newpos))
            p += 5

        if atom.body:
            previous = self.predecessor(p + 1, atom)
            self.repeat(p + 2)
            seed = Cell((previous, UNIT))
        elif not p_succ or (pos.value == k.ONE and a_succ):
            seed = Cell((UNIT,))
        else:
            seed = Cell()
        result = self.finish(p, seed)
        while rounds:
            headers, newpos = rounds.pop()
            # With no higher slots, a positive base acting on t must
            # produce a lower-level symbol with entry one at position t.
            diagonal = atom.level > 0 and not headers and newpos is None
            self.repeat(p + 1)
            p -= 1
            result = self.finish(p, Cell(singleton(result)))
            self.repeat(p + 1)
            p -= 1
            root = atom.level + 1 if diagonal else 1
            result = self.finish(p, Cell(singleton(result), root=root))
            self.repeat(p + 1)
            p -= 1
            if diagonal:
                if not result.value:
                    raise ValueError("expected a positive diagonal seed")
                trigger = Cell((UNIT,), slot=result)
                self.counts["diagonal"] += 1
            else:
                trigger = Cell(singleton(result), slot=newpos)
            result = self.finish(p, trigger)
            self.repeat(p + 1)
            p -= 1
            if diagonal:
                child = Cell(headers=(result,), level=atom.level - 1)
            elif newpos is not None:
                child = Cell(headers=headers + singleton(result), level=atom.level)
            else:
                child = Cell(singleton(result), headers=headers, level=atom.level)
            result = self.finish(p, normalize(child))
            self.repeat(p + 1)
            p -= 1
            parent = Cell((result,)) if rounds else node.change(node.items[:-1] + (result,))
            result = self.finish(p, parent)
        return result


def replay(a, x, n=7, operand=M, compact=True):
    code = a if isinstance(a, Cell) else encode(a, compact=compact)
    c = Compiler(hs.apply(code.raw, operand), n, x)
    return c.project(code), c.counts

def launch(n, level=None, height=None):
    """Project D to (M^[n] code(L_level)) M M M, keeping a high sibling."""
    height = n if height is None else height
    if level is None:
        level = height - 5
    if n < 4 or not 0 <= level <= height - 5:
        raise ValueError("need n >= 4 and 0 <= level <= height-5")
    p = Play(hs.initial(height, 3), n, n)
    for i in range(3):
        p.raw(3 + i, height - i)
        if i < 2:
            p.trim(4 + i, hs.leaf(height - i - 1))
    # Depth seven is a copy of the third zero. The first copy of
    # depth six will keep its high label. Only the last one works.
    p.raw(7, 0)
    p.raw(6, height - 3)
    p.repeat(8)
    p.trim(6, append(UNIT.raw, S))
    p.repeat(7)
    code = encode(k.landmark(level))
    atom = code.items[0]
    p.trim(5, append(atom.headers[0].raw, S))
    p.repeat(6)
    p.trim(4, append(atom.raw, S))
    p.fan(5, n + 2)
    p.trim(3, append(code.raw, *((M,) * n)))
    return p


def ledger(stream):
    def tag(proof):
        if proof.klammer_level(5) is None:
            return ""
        return "quadratic" if proof.state[2] == 2 else "linear"

    w = csv.writer(stream, lineterminator="\n")
    keys = ("linear", "strict_linear", "quadratic", "strict_quadratic")
    w.writerow(("bits", "level_n_minus_5", "strict_level_n_minus_5",
                "level_n_squared_minus_5", "strict_level_n_squared_minus_5"))
    for bits, counts in hp.census(3, 2, 100, lower=tag):
        if counts["linear"] or counts["quadratic"]:
            w.writerow((bits, *(counts[k] for k in keys)))


if __name__ == "__main__":
    if sys.argv[1:] == ["--csv"]:
        ledger(sys.stdout)
        sys.exit(0)
    if sys.argv[1:]:
        sys.exit("usage: python3 hydra_klammer.py [--csv]")
    for n in (5, 6, 7, 8, 12, 16, 24, 32, 61):
        level = n - 5
        p = launch(n)
        result, costs = replay(k.landmark(level), n, n=n)
        print(f"D({n}) L_{level} via {level+2}, launch {sum(p.counts.values())}, "
              f"diagonals {costs['diagonal']}, step {costs['expand']} copies, "
              f"{costs['fan']} fans, {costs['repeat']} repeats")
