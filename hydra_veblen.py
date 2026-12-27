"""Compile a finitary Veblen step to a checked hydra projection.

Reports 343 and 344. A Box is an annotation on a raw tree, not an
extra move. Gamma_steps supplies the independent target for each step.
"""
import csv
from dataclasses import dataclass
from functools import cached_property
import sys

import gamma_steps as g
import hydra_programs as hp
import hydra_stack as hs
from hydra_projection import M, S, TWO, Play, append, block, launch, program, widen


@dataclass(frozen=True)
class Box:
    # slot m > 0 marks a header, atom denotes a principal summand.
    # An unmarked non-atom groups a list without changing its sum.
    items: tuple = ()
    slot: int = 0
    headers: tuple = ()
    atom: bool = False

    @cached_property
    def raw(self):
        return 1, (TWO,) * self.slot + tuple(
            t.raw for t in self.headers + self.items) + (S,)

    @cached_property
    def body(self):
        return sum((b.value for b in self.items), ())

    @cached_property
    def args(self):
        n = self.headers[0].slot if self.headers else 0
        args = [g.ZERO] * (n + 1)
        for h in self.headers:
            args[h.slot] = h.value
        args[0] = self.body
        return tuple(reversed(args))

    @cached_property
    def value(self):
        return g.phi(*self.args) if self.atom else self.body

    def change(self, items):
        return normalize(Box(items, self.slot, self.headers, self.atom))


UNIT = Box(atom=True)


def normalize(t):
    """Prune vacuous groups and convert fixed points to transparent groups."""
    if not t.atom or t.value == (t.args,):
        return t
    if t.body == t.value:
        return Box(t.items)
    for h in t.headers:
        if h.value == t.value:
            # Turn its header into a group by discarding the slot markers.
            return Box((Box(h.items),))
    raise ValueError("unrecognized absorption")


def encode(a, slot=0):
    """Encode a normal notation, highest occupied slot first."""
    items = []
    for args in a:
        heads = tuple(encode(b, len(args) - i - 1)
                      for i, b in enumerate(args[:-1]) if b)
        items.append(Box(encode(args[-1]).items, 0, heads, True))
    return Box(tuple(items), slot)


def singleton(b):
    return (b,) if b.value else ()


class Compiler(Play):
    prefix = ()
    notation = g
    unit = UNIT

    def layout(self, d, node):
        if d == 1:
            return 1, self.prefix + node.raw[1]
        return node.raw

    def finish(self, d, node, top=False):
        # Return a ready code with an extra disposable child. At the
        # outer successor the x zeros instead iterate the whole code.
        extra = (M,) * self.x if top else (S,)
        self.trim(d, append(self.layout(d, node), *extra))
        return node

    def predecessor(self, d, node, top=False):
        """Remove a trailing 1, even inside groups. Root spare is spent."""
        u = node.items[-1]
        rest = node.items[:-1]
        if u.atom:
            if u != self.unit:
                raise ValueError("not a final one")
        else:
            self.trim(d + 1, (1, u.raw[1][:-1]))
            rest += singleton(self.predecessor(d + 1, u))
        # The last child is either 1[1] or a restored group with an extra.
        if top:
            self.fan(d + 2)
        else:
            self.repeat(d + 2)
        return self.finish(d, node.change(rest), top)

    def visit(self, d, node):
        """One step in the content. The node's trailing spare is absent."""
        a, children = self.layout(d, node)
        if self.get(d) != (a, children[:-1]):
            raise ValueError("wrong active code")
        if node.body[-1:] == self.notation.ONE:
            return self.predecessor(d, node, d == 1)
        item = node.items[-1]
        rest = node.items[:-1]
        self.fan(d + 2)
        if not item.atom or (item.body and item.body[-1:] != self.notation.ONE):
            # Descend a parenthesis or a limit final argument.
            child = self.visit(d + 1, item)
            self.repeat(d + 2)
            return self.finish(d, node.change(rest + singleton(child)))
        if not item.headers:
            # The last power has a successor exponent.
            unit = self.predecessor(d + 1, item)
            self.fan(d + 2)
            return self.finish(d, node.change(rest + (unit,) * self.x))
        return self.fold(d, node, item)

    def fold(self, d, node, atom):
        """Positive non-final slot. Prepare one fresh trigger per turn."""
        header = atom.headers[-1]
        higher = atom.headers[:-1]
        m = header.slot
        succ = header.value[-1:] == self.notation.ONE
        turns = self.x if succ else 1
        self.counts["slot_successor" if succ else "slot_limit"] += 1
        levels = []
        p = d
        for _ in range(turns):
            self.trim(p + 1, (1, tuple(h.raw for h in atom.headers)))
            self.fan(p + 3)
            lower = self.visit(p + 2, header)
            self.repeat(p + 3)
            headers = higher + singleton(lower)
            # Its first m markers survive even when its value is zero.
            trigger = 1, (TWO,) * m
            self.trim(p + 1, (1, tuple(h.raw for h in headers) + (trigger,)))
            self.raw(p + 3, 2)
            levels.append(headers)
            p += 5

        if atom.body:
            reduced = self.predecessor(p + 1, atom)
            self.repeat(p + 2)
            seed = Box((reduced, UNIT))
        else:
            seed = Box((UNIT,)) if succ and m == 1 else Box()
        result = self.finish(p, seed)
        while levels:
            headers = levels.pop()
            # Climb through the two decremented labels and the trigger.
            # The trigger becomes slot m-1 or a transparent group.
            for slot in (0, 0, m - 1):
                self.repeat(p + 1)
                p -= 1
                result = self.finish(p, Box(singleton(result), slot))
            self.repeat(p + 1)
            p -= 1
            if m > 1:
                child = Box((), 0, headers + singleton(result), True)
            else:
                child = Box(singleton(result), 0, headers, True)
            result = self.finish(p, normalize(child))
            self.repeat(p + 1)
            p -= 1
            parent = Box((result,)) if levels else node.change(node.items[:-1] + (result,))
            result = self.finish(p, parent)
        return result

    def project(self, node):
        """Spend the outer spare, replay a step, then check its value."""
        if node.atom or node.slot or not node.value:
            raise ValueError("expected a nonempty outer list")
        self.trim(1, (1, self.layout(1, node)[1][:-1]))
        self.counts["ordinal_step"] += 1
        result = self.visit(1, node)
        if node.value[-1:] == self.notation.ONE:
            if self.get(1) != append(self.layout(1, result), *((M,) * self.x)):
                raise ValueError("missing iteration")
        else:
            self.trim(1, self.layout(1, result))
        target = self.notation.step(node.value, self.x)
        if result.value != target or self.notation.compare(target, node.value) >= 0:
            raise ValueError("wrong ordinal transition")
        return result


def replay(a, x, n=7, operand=M, js=()):
    """One local induction instance. A Box may retain earlier parentheses."""
    code = a if isinstance(a, Box) else encode(a)
    prefix = tuple(map(block, js))
    c = Compiler(hs.apply((1, prefix + code.raw[1]), operand), n, x)
    c.prefix = prefix
    return c.project(code), c.counts


def diagonal(x, n=7, j=0, operand=M):
    """Step through the rightmost blocks, widen and project theta(x+1)."""
    js = (j,)
    c = Compiler(hs.apply(program(js), operand), n, x)
    while js[-1]:
        c.trim(1, (1, program(js)[1][:-1]))
        c.fan(3)
        js = js[:-1] + (js[-1] - 1,) * x
        c.trim(1, program(js))
    c.prefix = tuple(map(block, js[:-1]))
    widen(c, 4, c.prefix)
    code = encode(g.theta(x + 1))
    c.trim(1, c.layout(1, code))
    result = c.project(code)
    return result, c.counts


def ledger(stream):
    w = csv.writer(stream, lineterminator="\n")
    w.writerow(("bits", "above_small_veblen", "strict_above_small_veblen", "I_at_zero_above_small_veblen"))
    for bits, counts in hp.census(3, 2, 100):
        total = counts["above_small_veblen"]
        if total:
            strict = counts["strict_above_small_veblen"]
            w.writerow((bits, total, strict, total - strict))


if __name__ == "__main__":
    if sys.argv[1:] == ["--csv"]:
        ledger(sys.stdout)
        sys.exit(0)
    if sys.argv[1:]:
        sys.exit("usage: python3 hydra_veblen.py [--csv]")
    for n in (7, 8, 9, 12):
        print(f"D({n}) launch", dict(launch(n, n).counts))
    for x in (2, 3, 5, 9, 16, 32):
        result, costs = diagonal(x, j=x)
        print(f"blocks to theta({x+1})[{x}]", dict(costs))
