"""Finite replays for reports 366 and 367. No expansion of huge powers."""
import unittest
from itertools import permutations

import blc
from atlas import numeral
from hydra_permutation import atlas, countdown, height_two, swap_bits
from hydra_programs import operator, program, recognize
from last_loss import contract


def nf(t):
    for _ in range(4000):
        u = contract(t)
        if u is None:
            return t
        t = u
    raise TimeoutError("large literal beta replay")


def spine(t):
    args = []
    while isinstance(t, tuple) and len(t) == 2:
        t, a = t
        args.append(a)
    return t, args[::-1]


def binders(t):
    n = 0
    while isinstance(t, tuple) and len(t) == 1:
        n += 1
        t = t[0]
    return n


def head_run(order, h, t, limit=20000):
    """Independent literal one-copy combinator rules, no cycle arithmetic."""
    d = len(order)+1
    return reduce_head(h, [0]*d, order, t, limit)


def reduce_head(head, stack, order, t, limit=20000):
    d = len(order)+1
    for _ in range(limit):
        while isinstance(head, tuple):
            head, z = head
            stack.append(z)
        if head == 0 and not stack:
            return 0, 0, []
        if head == 0:
            f, head = stack.pop(), stack.pop()
            for _ in range(t):
                head = f, head
        elif len(stack) < d:
            return d-len(stack), head, stack[::-1]
        else:
            args = [stack.pop() for _ in order]
            head, lower = stack[-1], head-1
            stack.extend(args[i-1] for i in reversed(order))
            stack.append(lower)
    raise TimeoutError((order, h, t))


class PermutationTests(unittest.TestCase):
    def test_syntax(self):
        for d in range(2, 7):
            self.assertEqual(program(d, 2, order=range(1, d)), program(d, 2))
            self.assertIsNotNone(recognize(program(d, 2)))
        for bad in [(0, 1), (2, 2), (1,), (True, 2)]:
            with self.assertRaises(ValueError):
                operator(3, 2, order=bad)
        rows = atlas(100)
        self.assertEqual(len({r["blc"] for r in rows}), 197)
        self.assertEqual(sum(bool(r["binders_at_two"]) for r in rows), 133)
        self.assertEqual(sum(bool(r["all_h_t_ge_2"]) for r in rows), 113)
        for row in rows:
            p = blc.parse(row["blc"])
            self.assertIsNone(recognize(p))
            self.assertEqual(nf((p, numeral(1))), numeral(1))
            self.assertEqual(nf((p, numeral(0))), numeral(0) if row["d"] % 2 == 0 else (0,))

    def test_probes(self):
        m = numeral(1)
        for d in range(3, 6):
            for order in permutations(range(1, d)):
                for c in (1, 2, d+1):
                    e = nf((operator(d, c, order=order), m))
                    for i in range(1, d):
                        u = e
                        for z in range(1, d+1):
                            u = u, e if z == i else m
                        j = order.index(i)+1
                        self.assertEqual(binders(nf(u)), j)
                        if j > i:
                            for _ in range(i):
                                u = u, m
                            self.assertEqual(binders(nf(u)), j-i)

    def test_height_two(self):
        m = numeral(2)
        p = program(3, 1, order=(2, 1))
        output = nf((p, m))
        self.assertEqual((binders(output), len(blc.encode(output))), (1, 752))
        self.assertIsNone(height_two(3, 2, (2, 1)))
        self.assertIsNone(height_two(3, 3, (2, 1)))
        self.assertEqual(height_two(6, 3, (3, 4, 2, 5, 1)), 1)
        self.assertEqual(height_two(6, 3, (3, 4, 5, 1, 2)), 1)

    def test_76(self):
        m = numeral(2)
        for order in [(2, 3, 1), (3, 2, 1)]:
            self.assertEqual(height_two(4, 2, order), 1)
            e = nf((operator(4, 2, order=order), m))
            self.assertEqual(len(blc.encode(e)), 68)
            # Reduce only the closed head until the first M after expanding E.
            u = program(4, 2, order=order), m
            for _ in range(30):
                f, args = spine(u)
                if f == m and len(args) == 7:
                    break
                u = blc.subst(f[0], args[0])
                for a in args[1:]:
                    u = u, a
            else:
                self.fail("missing tower prefix")
            self.assertEqual([nf(a) for a in args], [m]*4 + [nf((e, e)), m, m])
            layer = m
            for r in range(1, 6):
                layer = nf(((e, e), layer))
                self.assertEqual(len(blc.encode(layer)), 16+123*r)
                answer = nf((layer, m))
                self.assertEqual(binders(answer), 1)
                self.assertEqual(len(blc.encode(answer)), 27+123*r)

    def test_swapped_size(self):
        for h in range(2, 11):
            missing, head, args = head_run((2, 1), h, 2)
            self.assertEqual((missing, head), (1, 1))
            # Measure directly on the final underapplied combinators.
            def size(z):
                _, k, children = reduce_head(z, [], (2, 1), 2)
                return 16+25*k+sum(size(a)-(6-i) for i, a in enumerate(children))

            a, b, t, e = swap_bits(h, 2)
            self.assertEqual(size(((head, args[0]), args[1])), a+b*t**e)

    def test_cycles(self):
        self.assertIsNone(countdown((1, 3, 2)))
        self.assertIsNone(countdown((4, 5, 2, 1, 3)))
        self.assertEqual(countdown((3, 5, 1, 2, 4)), (2, 3))
        self.assertEqual(countdown((4, 3, 2, 1)), (2, 4))
        for d in range(3, 7):
            for order in permutations(range(1, d)):
                rule = countdown(order)
                if not rule:
                    continue
                for h in (2, 3, 4, 5, 6):
                    orbit = []
                    pos = 1
                    for _ in range(h-1):
                        pos = order.index(pos)+1
                        if pos != 1:
                            orbit.append(pos)
                    if min(orbit) > 3:
                        continue  # literal steps can require a tower
                    missing, _, _ = head_run(order, h, 2)
                    self.assertEqual(missing, min(orbit)-1, (order, h))


if __name__ == "__main__":
    unittest.main()
