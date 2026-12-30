"""Finite open-term and arithmetic checks for the 90-bit enumerator."""
import hashlib
from importlib import import_module
from itertools import product
import unittest

import fold552 as c
from fold552 import sk

check = import_module("paper.93.check")
S, K, I, Z = check.S, check.K, check.I, check.Z
app, lam, nf = check.app, check.lam, check.nf
STEP = lam(3, app(2, app(2, 1, app(0, S, K)), lam(1, (0, 1))))
SOURCE = lam(1, app(0, STEP, I, 0, 0))
TURN = lam(2, (0, 1))


def walk(bits, x):
    for d in bits:
        x = app(x, S, K) if d == "0" else (TURN, x)
    return x


def head(t):
    args = []
    while True:
        if isinstance(t, tuple):
            args.append(t[1])
            t = t[0]
        elif t == "K" and len(args) >= 2:
            t = args.pop()
            args.pop()
        elif t == "S" and len(args) >= 3:
            f, g, x = args.pop(), args.pop(), args.pop()
            t = sk.app(f, x, (g, x))
        else:
            return t, args


def parse(word, atoms):
    stack = []
    for d in reversed(word):
        if d == "A":
            pair = stack.pop(), stack.pop()
            stack.append(atoms.get(pair, pair))
        else:
            stack.append(d)
    tree, = stack
    return tree


def trace(a, b):
    """Symbolically reduce the actual SK payload on two small quotation inputs."""
    tree = parse(c.payload_code(), {c.COUNT: "count"})

    def digits(t):
        if t == sk.BIT["0"] or t == sk.BIT["1"]:
            return "0" if t == sk.BIT["0"] else "1"
        return (digits(t[0]), digits(t[1])) if isinstance(t, tuple) else t

    t = sk.app(digits(tree), parse(sk.quote(a), {}), parse(sk.quote(b), {}), "target")
    op, args = head(t)
    if op != "count" or len(args) != 3 or head(args[0]) != ("target", []) or head(args[1]) != ("K", []):
        raise ValueError("unexpected outer operation")
    t = args[2]
    bits = []
    while True:
        op, args = head(t)
        if (op, args) == head(sk.ZERO):
            return "".join(reversed(bits))
        if op not in ("0", "1") or len(args) != 1:
            raise ValueError("unexpected digit")
        bits.append(op)
        t = args[0]


class Enumerator(unittest.TestCase):
    def test_open_instructions(self):
        x = "free"
        self.assertEqual(len(c.BITS), 90)
        self.assertEqual(check.blc(SOURCE), c.BITS)
        cases = {c.IDENTITY: x, c.RESET: I, c.HEADER: I,
                 c.PUSH_S: (x, S), c.PUSH_K: (x, K), c.LEFT_S: (S, x),
                 c.PUSH_Z: (x, Z), c.APPLICATION: lam(2, (x, (1, 0)))}
        for bits, target in cases.items():
            self.assertEqual(nf(walk(bits, x)), nf(target), bits)
        self.assertEqual(int(c.HEADER, 2) % 5, 1)
        for key, op in (("S", c.PUSH_S), ("K", c.PUSH_K), ("A", c.APPLICATION)):
            bits = c.BLOCK[key]
            self.assertEqual(nf(walk(bits, x)), cases[op])
            self.assertEqual(int("1"+bits, 2) % 5, 1)

    def test_fold_and_selection(self):
        for j in range(5):
            leaves = [walk(w, "x") for w in product("01", repeat=j)]
            self.assertEqual(nf(app(check.church(j), STEP, I, "t", "x")), nf(app("t", *leaves)))
        for n in (9, 14, 19, 24):
            m = check.church(n)
            x0, x1 = walk("0"*n, m), walk("0"*(n-1)+"1", m)
            self.assertEqual(nf(x0), K)
            self.assertEqual(nf(x1), nf((TURN, Z)))
            leaves = [f"leaf{i}" for i in range(n+5)]
            self.assertEqual(nf(app(m, K, nf(x1), *leaves[2:])),
                             app(leaves[n+2], Z, leaves[n+3], leaves[n+4]))
            self.assertEqual(1+len(range(n+3, 2**n)), 2**n-n-2)

    def test_arithmetic(self):
        for m in range(3, 9):
            num = parse(sk.from_blc(check.blc(check.church(m))), {})
            t = sk.app(c.COUNT, num, "f", "x")
            for _ in range(max(0, 2**(m-2)-m)):
                op, args = head(t)
                self.assertEqual((op, len(args)), ("f", 1))
                t = args[0]
            self.assertEqual(head(t), ("x", []))
        for a, b in [("", ""), ("SA", "K"), ("K", "AASKK")]:
            self.assertEqual(trace(a, b), c.HEADER + c.encode(sk.packet(a, b)))

    def test_sizes(self):
        sk.validate(c.payload_code())
        self.assertEqual(len(c.payload_code()), 44307)
        self.assertEqual(c.sizes(), (79024610, {"A": 1879, "K": 1755, "S": 1617}))
        for invalid in ("", "AA", "AK", "KK", "ASX"):
            self.assertRaises(ValueError, c.address, invalid)
        digits = c.address("AASKK")
        self.assertEqual(len(digits), 79033495)
        self.assertEqual(int(digits, 2) % 5, 4)
        self.assertEqual(hashlib.sha256(digits.encode("ascii")).hexdigest(),
                         "e06ff1fe1119498fa69e18e50c5f4dd0237b410b8c7e2b243a9fda58b5c71540")


if __name__ == "__main__":
    unittest.main()
