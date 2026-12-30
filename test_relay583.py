"""Independent cuts through the indexed selector of report 583.

The emitted suffix can be very long. Its instructions, parsed SK tree,
normal components and arithmetic are checked at separate interfaces.
"""
from hashlib import sha256
import unittest

import blc
import fold552
import relay583 as r
from observe565 import head
from tree570 import D, I, K, S, Z, app, lam, nf, lc, walk, CODES, HEADER

DELTA = ((0, 0),)
OMEGA = DELTA, DELTA


def expand(t):
    if t == "K":
        return K
    if t == "S":
        return S
    if type(t) != tuple:
        return t
    return tuple(map(expand, t))


def parse_prefix(word):
    # Independent forward recursive parser for the emitted prefix program.
    it = iter(word)

    def visit():
        token = next(it)
        if token == "A":
            return visit(), visit()
        return token

    value = visit()
    assert next(it, None) is None
    return value


class Relay(unittest.TestCase):
    def test_literal_source(self):
        self.assertEqual(len(fold552.BITS), 90)
        self.assertEqual(blc.encode(r.SOURCE),
                         "00010101010101100000000101111001011110110010110000000010111101001110100000110000110110001010101010")
        self.assertEqual(len(blc.encode(r.SOURCE)), 98)
        self.assertEqual(nf(walk(HEADER, "x")), I)
        self.assertEqual(nf(walk(fold552.IDENTITY, "x")), "x")
        for ch, target in [("A", lam(2, ("x", (1, 0)))), ("S", ("x", S)), ("K", ("x", K))]:
            self.assertEqual(nf(walk(CODES[ch], "x")), target)

    def test_open_transition(self):
        self.assertEqual(nf(r.R), r.R)
        step = app(r.R, "r", "u", "t")
        x = app("r", "r", "u", (r.SUCC, "t"))
        for a, b in [("a", (D, "b")), (OMEGA, (D, OMEGA))]:
            self.assertEqual(nf(app(step, a, b)), nf(x))
        for n in (1, 2, 5, 14):
            self.assertEqual(nf(app(step, OMEGA, lc.church(n))), app("u", I, "t"))
        # Even with no extra arguments the payload is under a variable head.
        self.assertEqual(nf(step), lam(2, app(0, (K,),
                         (app(0, 0, "u", nf((r.SUCC, "t"))),),
                         app("u", I, "t"), "r")))

    def test_emitted_components(self):
        for word in ("AASKK", "S", r.tr.sk.from_blc(blc.encode(OMEGA))):
            target = parse_prefix(word)
            for mode in ("native", "indexed"):
                raw = r.tr.sk.emit(r.code(target, mode))
                outer, rest = parse_prefix(raw)
                self.assertEqual(outer, "K")
                self.assertEqual(rest[0], "K")
                ((delta, loop), body), zero = rest[1]
                self.assertEqual(nf(expand(delta)), DELTA)
                self.assertEqual(nf(expand(loop)), r.R)
                self.assertEqual(nf(expand(zero)), Z)
                u = expand(r.delayed(target, mode == "indexed"))
                self.assertEqual(nf(expand(body)), u)
                self.assertEqual(nf(u), u)
                self.assertEqual(head(app(r.R, r.R, u, Z)), ("lambda", 0))
        for i in range(5):
            self.assertEqual(nf(app(r.delayed(I), I, lc.church(i))),
                             lc.church(i.bit_length()+1))

    def test_scanner(self):
        for size in (0, 1, 2, 5, 9):
            trap = [OMEGA, (D, OMEGA)] * size
            n = lc.church(14)
            # Replay the SK that will actually occupy the selected leaf.
            for mode in ("constant", "native"):
                leaf = expand(r.code(r.parse_sk("AASKK"), mode))
                # Normalize the closed components before allowing self-application
                # to duplicate them, a beta-valid shortcut for the replay.
                state = leaf[1][1]
                if mode == "constant":
                    st = nf(state[0]), nf(state[1])
                else:
                    ((delta, loop), body), zero = state
                    st = app(nf(delta), nf(loop), nf(body), nf(zero))
                ready = leaf[0], (leaf[1][0], st)
                result = nf(app(ready, Z, OMEGA, *trap, n, n))
                want = I if mode == "constant" else lc.church(size.bit_length()+1)
                self.assertEqual(result, want)
            # The complete marker-free normal form for a symbolic receiver.
            a = app(r.R, r.R, "u", lc.church(0), *trap)
            b = app(r.R, r.R, "u", lc.church(size))
            self.assertEqual(nf(a), nf(b))

    def test_arithmetic(self):
        c = lc.church
        for i in range(32):
            self.assertEqual(nf((r.HALF, c(i))), c(i//2))
            self.assertEqual(nf((r.FIFTH, c(i))), c(i//5))
            self.assertEqual(nf((r.MATCH, c(i))), K if i == 28 else Z)
        for i in range(16):
            self.assertEqual(nf((r.DECODE, c(i))), c(i.bit_length()+1))
        for i in (0, 1, 3, 5, 8, 13):
            self.assertEqual(nf((r.INDEX, c(i))), c(r.strip(i+2)//5))
        for a, b in [(28, 39), (60, 69), (5, 26)]:
            nxt = (a//32, b//64) if a % 32 == 28 else (a, b)
            self.assertEqual(nf((r.STEP, app(r.PAIR, c(a), c(b)))),
                             nf(app(r.PAIR, c(nxt[0]), c(nxt[1]))))
        for n in range(14, 1000, 10):
            k = (2**n - n - 4)//2
            self.assertEqual(k.bit_length()+1, n)
            self.assertEqual((n+2) + 2 + 2*k, 2**n)

    def test_addresses(self):
        digests = {
            "constant": (2165, "d4374c3b937eb9cc23bac79f04a8fd833c9cec8c08a60e0f2ea2d49a2e60dd29"),
            "native": (27648, "fed75052cf2778214a9ff3920af55e113742ebff75c9258276ca14b3fefa25f8"),
            "indexed": (1422420, "0ba3f01c82e8fc1f8dbd99a207bc52a48df9bd589a81f50946fb240001272e73"),
        }
        for mode, (d, digest) in digests.items():
            prog = r.progression("AASKK", mode)
            self.assertEqual(prog.step, 5 << d)
            self.assertEqual(sha256(bin(prog.first)[2:].encode()).hexdigest(), digest)
            self.assertLess(prog.first, prog.step)
            spelling = HEADER + "".join(CODES[x] for x in r.tr.sk.emit(
                r.code(parse_prefix("AASKK"), mode)))
            if mode == "indexed":
                spelling += "11100" * len(spelling)
            for i in (0, 1, 7, 2**129+11):
                n = prog.address(i)
                self.assertEqual(n % 10, 4)
                self.assertTrue(bin(n+2).endswith(spelling))
                if mode == "indexed":
                    self.assertEqual(r.strip(n+2)//5, i)
        for invalid in ("", "A", "KSK", "I"):
            with self.assertRaises(ValueError):
                r.progression(invalid)


if __name__ == "__main__":
    unittest.main()
