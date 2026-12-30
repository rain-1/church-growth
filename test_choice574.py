"""Cross-check the proof selection, size arithmetic and both vertex compilers."""
from hashlib import sha256
import csv
import unittest

import blc
import choice574 as proof
import counters571 as counter
import fold552
import middle569 as mid
import tree570 as tr
import vertex573 as short
from test_fold552 import parse, head, sk

lc = tr.lc


class Seven(unittest.TestCase):
    def test_decisions(self):
        rows = list(proof.decisions())
        with proof.PATH.open() as f:
            self.assertEqual(list(csv.DictReader(f)), rows)
        seven = [r for r in rows if r["previous"] == "open"]
        self.assertEqual(len(seven), 7)
        self.assertEqual(sum(bool(r["domain"]) for r in seven), 5)
        self.assertEqual(sum(bool(r["relay"]) for r in seven), 4)
        self.assertTrue(all(r["proof"] != "open" for r in rows))
        for t in (blc.parse(fold552.BITS), lc.U):
            self.assertEqual(proof.methods(t), (None, None, None))

    def test_domains(self):
        mid.checks()
        self.assertEqual(counter.classify((counter.X, counter.X)), "counter-pair")
        self.assertIsNone(counter.classify((counter.X, lc.K)))
        self.assertEqual(counter.check_run(3), (295, 181))
        # n=2: the two head schemes checked on atoms, with the X bodies
        # reduced on actual operands. The induction is in report 571.
        v = 'v'
        L = (lc.app(lc.church(2), counter.X, (1,)),)
        R = (lc.app(lc.church(2), L, (1,)),)
        # A saved copy of the free operator is literally λx.u x. The
        # comparison uses beta only, so retain the forwarding lambda.
        forwarded = (('u', 0),)
        for src in (R, (lc.app(lc.church(2), R, (1,)),)):
            self.assertEqual(lc.nf(lc.app(src, 'u', v)),
                             lc.app('u', (lc.app(v, forwarded, (1,)),), v))
            self.assertEqual(lc.nf(lc.app(src, ('u',), v)), ('u', v))

    def test_independent_size_sums(self):
        # Recount by the unsimplified wrapper sums rather than updating
        # by a_j -> a_{j+1}. No giant normal forms are constructed.
        a = [31]
        for j in range(1, 1025):
            s = [0]
            for k in reversed(range(j)):
                s.append(s[-1] + a[k] + 2)
            v = [2] + [9 + w for w in s[1:]]
            a.append(6 + (8 + v[j] + s[j-1]) + s[j] + (8 + v[j-1])
                     + sum(5 + x for x in v[:j-1]))
        self.assertEqual(a[1024], mid.size("wrap-5", 4))
        self.assertEqual(len(str(a[1024])), 2650)
        p, c = [2], [1]
        for j in range(1, 28):
            p.append(23 + 14*(j-1) + sum((k+1)*(p[k]+2) + (3*k+2)*c[k]
                                          for k in range(j)))
            c.append(1 + sum((k+1)*c[k] for k in range(j)))
        self.assertEqual(2 + p[-1], mid.size("wrap-5", 3))


class Vertex(unittest.TestCase):
    def test_trees(self):
        tr.check_root()
        tr.check_paths()
        short.checks()
        self.assertEqual(short.costs(), (40138961, dict(A=1944, K=1815, S=1677)))
        for src, digest in [(short, "b3774c91d311b16329564760680a2f67fec200a66ff981902ecdbd4aa4886010"),
                            (tr, "8c195cab2cfbcc2ee0c2153496b8a639310417e1f65c7fc1274d4d6052d015c4")]:
            self.assertEqual(sha256(src.address("AASKK").encode()).hexdigest(), digest)
            self.assertRaises(ValueError, src.address, "KK")

    def test_symbolic_sk_arithmetic(self):
        # Keep the largest complete arithmetic operations opaque. Check
        # the two traversals of the quoted data in the compiled SK tree.
        triple = sk.lam("mfz", sk.app("m", "f", sk.app("m", "f", sk.app("m", "f", "z"))))
        atoms = {triple: "triple", sk.PRED: "pred", sk.BIT["0"]: "0", sk.BIT["1"]: "1"}

        def mark(t):
            if t in atoms:
                return atoms[t]
            return tuple(map(mark, t)) if isinstance(t, tuple) else t

        for src in (tr, short):
            compiled = mark(parse(src.arithmetic(), {}))
            for a, b in [("", "K"), ("KS", "ASK")]:
                path = src.HEADER + "".join(src.CODES[c] for c in sk.packet(a, b))
                h, args = head(sk.app(compiled, parse(sk.quote(a), {}), parse(sk.quote(b), {})))
                self.assertEqual((h, len(args), head(args[0])), ("triple", 2, ("K", [])))
                t = args[1]
                for step in ["pred"]*len(path) + list(reversed(path)):
                    h, args = head(t)
                    self.assertEqual((h, len(args)), (step, 1))
                    t = args[0]
                op, args = head(sk.app(t, "f", "x"))
                self.assertEqual((op, len(args)), ("f", 1))
                self.assertEqual(head(args[0]), ("x", []))


if __name__ == "__main__":
    unittest.main()
