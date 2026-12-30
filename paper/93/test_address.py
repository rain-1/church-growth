"""Replay the symbolic arithmetic trace of an actual 93-bit address.

Uses only the Python standard library. The slow tests read all the digits
of the two examples in the compiled SK calculations. They stop at
the arithmetic operations and never run U on the unary numeral.
"""
import hashlib
import unittest
from pathlib import Path

import address as c
import check
import window


def parse(word, atoms=None):
    """Parse from the right, optionally treating whole closed SK subtrees as atoms."""
    stack = []
    for ch in reversed(word):
        if ch == "A":
            t = stack.pop(), stack.pop()
            if atoms:
                t = atoms.get(t, t)
            stack.append(t)
        elif ch in "SK":
            stack.append(ch)
        else:
            raise ValueError(ch)
    t, = stack
    return t


def expand(t):
    if t == "S":
        return check.S
    if t == "K":
        return check.K
    return expand(t[0]), expand(t[1])


def whnf(t):
    """Head reduction in SK with inert symbols. Pair order is function, argument."""
    pending = []
    while True:
        if isinstance(t, tuple):
            pending.append(t[1])
            t = t[0]
        elif t in ("0", "1") and len(pending) >= 3:
            # When a prefix selects a header, expand just those digit calls.
            t = c.BIT[t]
        elif t.startswith("cons") and len(pending) >= 2:
            # One checked macro rule for the quotation constructor.
            proj = c.SELECT[t[-1]]
            tail, t = pending.pop(), pending.pop()
            pending.append((tail, t))
            pending.append(proj)
        elif t == "K" and len(pending) >= 2:
            t = pending.pop()
            pending.pop()
        elif t == "S" and len(pending) >= 3:
            f, g, x = pending.pop(), pending.pop(), pending.pop()
            t = f
            pending.append((g, x))
            pending.append(x)
        else:
            return t, pending


def data(word):
    # Recognize the actual emitted quotation one whole node at a time.
    # This avoids long chains of delayed identity applications on the fold.
    t = parse(c.quote(word))
    for d in word:
        if t[0] != c.CONS[d]:
            raise ValueError("unexpected cons code")
        t = t[1]
    if t != c.EMPTY:
        raise ValueError("unexpected empty code")
    for d in reversed(word):
        t = ("cons" + d, t)
    return t


def trace(a, b, quotation=data, extra=()):
    # Recognize the arithmetic in T only. Matching COUNT before its nested BIT
    # requires two passes. The quotations admit the macro rule checked below.
    code = window.payload_code() if extra else c.payload_code()
    t = parse(code, {c.COUNT: "count"})
    def mark(u):
        if u == c.BIT["0"] or u == c.BIT["1"]:
            return "0" if u == c.BIT["0"] else "1"
        return (mark(u[0]), mark(u[1])) if isinstance(u, tuple) else u

    full = c.app(mark(t), *(quotation(w) for w in (a, b, *extra)), "target")
    op, args = whnf(full)
    if op != "count" or len(args) != 3 or whnf(args[1]) != ("K", []) or whnf(args[0]) != ("target", []):
        raise ValueError("unexpected payload result")
    value = args[2]
    buf = bytearray()
    while value != c.ZERO:
        op, args = whnf(value)
        if op == "K" and (op, args) == whnf(c.ZERO):
            break
        if op not in ("0", "1") or len(args) != 1:
            raise ValueError("not a chain of digit operations")
        buf.append(ord(op))
        value = args[0]
    return buf[::-1].decode("ascii")


class Tests(unittest.TestCase):
    def test_syntax(self):
        manuscript = Path(__file__).with_name("enumerator.typ").read_text(encoding="utf-8")
        self.assertIn(f'#let program = "{check.BITS}"', manuscript)
        self.assertEqual(c.BLOCK, check.CODES)
        self.assertEqual(c.HEADER, check.PREFIX)
        self.assertEqual(c.from_blc("0010"), "AASKK")
        for b in ["", "AAKK", "AK", "KK", "X"]:
            self.assertRaises(ValueError, c.validate, b)
        for bits in ["", "0", "10", "00110", "00100", "1a"]:
            self.assertRaises(ValueError, c.from_blc, bits)
        for t in (check.K, check.S, check.I, check.U, check.church(3)):
            # Use only small normalizing examples in this comparison.
            self.assertEqual(check.nf(expand(parse(c.from_blc(check.blc(t))))), check.nf(t))

    def test_arithmetic(self):
        def read(t):
            t = ((t, "f"), "x")
            for j in range(100):
                op, args = whnf(t)
                if op == "x" and not args:
                    return j
                if op != "f" or len(args) != 1:
                    raise ValueError("unexpected numeral body")
                t = args[0]
            raise ValueError("oversized test result")

        for i in range(9):
            m = parse(c.from_blc(check.blc(check.church(i))))
            for bit in "01":
                self.assertEqual(read((c.BIT[bit], m)), 2*i+int(bit))
            self.assertEqual(read((c.PRED, m)), max(0, i-1))
            self.assertEqual(read((c.COUNT, m)), max(0, 2**max(0, i-3)-i))

    def test_constructors(self):
        for d in c.ALPHABET:
            lhs = c.app(expand(c.CONS[d]), "t", "f")
            rhs = c.app("f", expand(c.SELECT[d]), ("t", "f"))
            self.assertEqual(check.nf(lhs), check.nf(rhs))

    def test_digits(self):
        for a, b in [("", ""), ("SA", "K"), ("K", "AASKK")]:
            expected = c.HEADER + c.encode(c.packet(a, b))
            self.assertTrue(trace(a, b) == expected)
            self.assertTrue(trace(a, b, lambda w: parse(c.quote(w))) == expected)

    def test_window(self):
        for prefix in ("1", "10", "11", "100", "101"):
            h = window.header(prefix)
            self.assertTrue(h.endswith("111000"))
            self.assertEqual(int(h, 2) % 320, 312)
            extra = (window.letters(prefix), "KSS")
            self.assertTrue(trace("S", "K", extra=extra) ==
                            h + c.encode(window.packet("S", "K", *extra)))
        for slack in range(688800, 688800 + 801):
            d = window.padding(slack)
            self.assertEqual(d.count("K")*862 + d.count("S")*801, slack)
        for prefix in ("", "01", "12"):
            self.assertRaises(ValueError, window.header, prefix)
        self.assertRaises(ValueError, window.padding, 688799)

    def test_window_address(self):
        a, b, prefix = window.payload_code(), "AASKK", "101"
        c.validate(a)
        length = 50995803
        digits = window.address(b, prefix, length)
        self.assertEqual(len(a), 56339)
        self.assertEqual(window.unpadded(b, prefix), 50300096 + 4440 + 3 + 2*801 + 862)
        self.assertEqual(hashlib.sha256(digits.encode("ascii")).hexdigest(),
                         "372cb292c3ded9dd1fe261a33ec9d87e3bbb0f5f255301bef4c7eb21274f3a4d")
        extra = (window.letters(prefix), window.padding(688800))
        self.assertTrue(trace(a, b, extra=extra) == bin(int(digits, 2)+3)[2:])

    def test_omega(self):
        delta = check.lam(1, (0, 0))
        b = c.from_blc(check.blc((delta, delta)))
        self.assertEqual(b, "A" + "AASAASKKAASKK"*2)
        digits = c.address(b)
        self.assertEqual(len(digits), 26883367)
        self.assertEqual(hashlib.sha256(digits.encode("ascii")).hexdigest(),
                         "0892eed38521183c6fa61091d89da8da2519bab6020a4184b67d7563d604d28e")

    def test_address(self):
        b = c.from_blc("0010")
        a = c.payload_code()
        c.validate(a)
        self.assertEqual(len(a), 30083)
        self.assertEqual(c.sizes(), (26859266, {"A": 941, "K": 870, "S": 818}))
        digits = c.address(b)
        self.assertEqual(len(digits), 26863706)
        self.assertEqual(hashlib.sha256(digits.encode("ascii")).hexdigest(),
                         "caeb5539c4b4c9a9b6522da532e6da26dae0d33a20143a7e35dde4a22ce06511")
        n = int(digits, 2)
        self.assertEqual(n % 5, 4)
        self.assertTrue(trace(a, b) == bin(n + 3)[2:])


if __name__ == "__main__":
    unittest.main()
