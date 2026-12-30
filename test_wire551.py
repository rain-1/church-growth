"""Independent SK replay of the direct argument channel."""
from functools import lru_cache
from hashlib import sha256
import unittest

import wire551 as c
from test_fold552 import check, walk, parse, S, K
from fold552 import COUNT, sk


def decode(bits, prefix):
    """Read the actual selected word in the phase where each block acts."""
    q = prefix + c.RESET
    if not bits.startswith(q) or int(bits, 2) % 5 != 1:
        raise ValueError("header or selector")
    pos = len(q)

    def tree():
        nonlocal pos
        slots = 1
        chars = []
        while slots:
            for d, e in c.RAW.items():
                if bits.startswith(e, pos):
                    pos += len(e)
                    chars.append(d)
                    slots += 1 if d == "A" else -1
                    break
            else:
                raise ValueError("missing SK instruction")
        return "".join(chars)

    a = tree()
    args = []
    for _ in range(4):
        while not bits.startswith("1100", pos):
            if bits.startswith("0", pos):
                args.extend(["S", "K"])
                pos += 1
            elif bits.startswith("100", pos):
                args.extend(["S", ("K", "S"), "K"])
                pos += 3
            elif bits.startswith("10100", pos):
                args.extend(["S", ("K", "S"), ("K", "S"), "K"])
                pos += 5
            else:
                raise ValueError("bad stream")
        args.extend(["K", "S"])
        pos += 4
    b = tree()
    if pos != len(bits):
        raise ValueError("extra digits")
    return a, args, b


def trace(a, args):
    """Execute the reader as ordinary S and K. Keep the final count symbolic."""
    # Replace COUNT first. The two digit constructors also occur inside it.
    t = parse(a, {COUNT: "count"})

    @lru_cache(None)
    def digits(t):
        if t == sk.BIT["0"] or t == sk.BIT["1"]:
            return "0" if t == sk.BIT["0"] else "1"
        return (digits(t[0]), digits(t[1])) if isinstance(t, tuple) else t

    def node(t):
        return [node(t[0]), node(t[1])] if isinstance(t, tuple) else t

    def head(t):
        # Share the third operand of S. Indirections update every use
        # of an already-contracted application, including future digits.
        stack = []
        while True:
            while isinstance(t, list):
                if t[0] is None:
                    t = t[1]
                else:
                    stack.append(t)
                    t = t[0]
            if t == "K" and len(stack) >= 2:
                t = stack.pop()[1]
                stack.pop()[:] = None, t
            elif t == "S" and len(stack) >= 3:
                f, g = stack.pop()[1], stack.pop()[1]
                site = stack.pop()
                x = site[1]
                site[:] = [f, x], [g, x]
                t = site
            else:
                return t, [p[1] for p in reversed(stack)]

    t = node(digits(t))
    for arg in args:
        t = [t, node(arg)]
    op, rest = head([t, "target"])
    if op != "count" or len(rest) != 3 or head(rest[2]) != ("target", []) or head(rest[1]) != ("K", []):
        raise ValueError("wrong return operation")
    t, out = rest[0], []
    while True:
        op, rest = head(t)
        if op == "K" and len(rest) == 1 and head([rest[0], "x"]) == ("x", []):
            return "".join(reversed(out))
        if op not in ("0", "1") or len(rest) != 1:
            raise ValueError("wrong digit")
        out.append(op)
        t = rest[0]


class Direct(unittest.TestCase):
    def test_instructions(self):
        for j in range(9):
            terms = [S] + [(K, S)]*j + [K]
            self.assertEqual(check.nf(walk("10"*j+"0", "free")),
                             check.nf(check.app("free", *terms)))
        self.assertEqual(check.nf(walk("1100", "free")), check.app("free", K, S))
        self.assertEqual(c.pad_table(6),
                         {0: "AAAAAA", 2: "KAAA", 1: "AKAA", 3: "AAKA", 4: "AAAK"})
        for r, pad in c.pad_table(6).items():
            self.assertEqual(int(c.send(pad)[:-4], 2) % 5, r)

    def test_shapes(self):
        self.assertEqual(len(c.payload_code()), 7611)
        self.assertEqual(len(c.raw(c.payload_code())), 191364)
        self.assertEqual(len(c.send(c.payload_code()))-4, 18907)
        for word in ("K", "S", "AASKK", "AKASK"):
            for prefix in ("1", "111111", "10000", "101101"):
                size = (210296 + 2*prefix.count("0") + 4*prefix.count("1") +
                        35*word.count("A") + 28*word.count("K") + 12*word.count("S"))
                self.assertEqual(c.unpadded(word, prefix), size)
                self.assertRaises(ValueError, c.address, word, prefix, size+5)
                for extra in range(6, 12):
                    d = c.address(word, prefix, size+extra)
                    self.assertTrue(len(d) == size+extra and d.startswith(prefix))
                    self.assertEqual(int(d, 2) % 5, 4)
        for p in ("", "0", "01", "12"):
            self.assertRaises(ValueError, c.address, "K", p)
        for t in ("", "AIK", "SASK", "AA"):
            self.assertRaises(ValueError, c.address, t)

    def replay(self, word, prefix, extra):
        d = c.address(word, prefix, c.unpadded(word, prefix)+extra)
        m = bin(int(d, 2)+2)[2:]
        a, args, b = decode(m, prefix)
        self.assertTrue(a == c.payload_code() and b == word)
        self.assertTrue(trace(a, args) == m)
        return d

    def test_identity(self):
        d = self.replay(sk.from_blc("0010"), "1", 6)
        self.assertEqual(len(d), 210444)
        self.assertEqual(sha256(d.encode("ascii")).hexdigest(),
                         "5c9e8ee3f65171490a50ac5be8461b14285e8400269c91ec327a718d92cbc42f")

    def test_omega(self):
        d = sk.lam("x", ("x", "x"))
        self.replay(sk.emit((d, d)), "100010100110011", 45)


if __name__ == "__main__":
    unittest.main()
