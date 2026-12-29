"""Tests for the independent certificate checker. Run python3 -BO test_semantic.py."""
from itertools import product
import json
import unittest

from composition_pilot import operator
from relay49 import power
from semantic_blocks import identities, mixed
from semantic_check import balanced, develop, replay
from semantic_types import attempts, search
from tick_census import contexts
from verify_61 import encode


def slow_balanced(graph):
    for start in range(len(graph)):
        seen = set()
        todo = [(start, 0)]
        while todo:
            u, sign = todo.pop()
            if (u, sign) not in seen:
                if u == start and sign:
                    return False
                seen.add((u, sign))
                todo.extend((v, sign ^ flip) for v, flip in graph[u])
    return True


def named(t):
    # Independent compatible pass. Use monotonically allocated variable
    # names, then translate back to relative indices.
    supply = iter(range(10000))

    def replace(u, x, v):
        if type(u) is int:
            return v if x == u else u
        if u[0] == "lam":
            return "lam", u[1], replace(u[2], x, v)
        return "app", replace(u[1], x, v), replace(u[2], x, v)

    def visit(u, env):
        if type(u) is int:
            return env[u-1]
        if len(u) == 1:
            name = next(supply)
            return "lam", name, visit(u[0], (name,)+env)
        f, v = (visit(a, env) for a in u)
        if type(f) is tuple and f[0] == "lam":
            return replace(f[2], f[1], v)
        return "app", f, v

    def indices(u, env):
        if type(u) is int:
            return 1+env.index(u)
        if u[0] == "lam":
            return (indices(u[2], (u[1],)+env),)
        return indices(u[1], env), indices(u[2], env)

    return indices(visit(t, ()), ())


class Semantic(unittest.TestCase):
    def test_graphs(self):
        edges = list(product(range(3), range(3), range(2)))
        for mask in range(1 << len(edges)):
            g = [set() for _ in range(3)]
            for i, (x, y, b) in enumerate(edges):
                if mask >> i & 1:
                    g[x].add((y, b))
            try:
                balanced(g)
                ok = True
            except ValueError:
                ok = False
            self.assertEqual(ok, slow_balanced(g), g)

    def test_passes(self):
        count = 0
        for n in range(4, 24):
            for t in contexts(n, 0, 0):
                self.assertEqual(develop(t), named(t))
                count += 1
        self.assertEqual(count, 10474)

    def test_omega(self):
        omega = "010001101000011010"
        self.assertIsNone(search(omega))
        self.assertIsNone(search("00"+omega))
        for bad in ([], iter(())):
            with self.assertRaises(ValueError):
                replay("00"+omega, dict(passes=0, proof=dict(
                    kind="meet", rows=[[]], tree=[0, bad], carrier=None)))
        # Erasure is allowed. A certificate proves existence of a beta-NF.
        self.assertIsNotNone(search("01000010"+omega))

    def test_tamper(self):
        bits = "0100011000011100110100010"
        w, stats = search(bits)
        self.assertEqual(stats["cycles"], [1])
        w = json.loads(json.dumps(w))
        self.assertEqual(replay(bits, w)["cycles"], [1])
        with self.assertRaises(ValueError):
            replay(bits, w, iterate=True)
        with self.assertRaises(ValueError):
            replay(bits, dict(w, passes=7))
        label = w["proof"]["tree"][1][0]
        w["proof"]["rows"][label] = []
        with self.assertRaises(ValueError):
            replay(bits, w)

    def test_operators(self):
        for r in range(1, 10):
            for w, m in (("a"+"b"*r, 1), ("b"+"a"*r, 2)):
                f = operator(w)
                t = f if m == 1 else (power(f, m, 1),)
                proofs = list(attempts(t, iterate=True, passes=0, contexts=(0,)))
                self.assertEqual(len(proofs), 2)
                for obj, _ in proofs:
                    replay(encode(t), json.loads(json.dumps(obj)), iterate=True)
                    with self.assertRaises(ValueError):
                        replay(encode(t), obj)

    def test_mixed(self):
        self.assertIsNone(mixed(3, 24))
        self.assertIsNone(mixed(24, 23))
        self.assertEqual(mixed(24, 24), ("H", "L"))
        identities(24, 24, 2)


if __name__ == "__main__":
    unittest.main()
