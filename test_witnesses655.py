import unittest

from atlas import numeral
import blc
from blocks_bound import named
from shortlist35 import nf
import witnesses655 as w


def power(f, k, x):
    for _ in range(k):
        x = (f, x)
    return x


R = named(r"\a\b.b a")
T = named(r"\m\b\c.c b m")


class Witnesses(unittest.TestCase):
    def test_programs(self):
        w.check()
        for size, bits in {
            29: "01000110100000010101101101010",
            32: "00010110000101100000011011011010",
            34: "0001011000011000000101101101111010",
            37: "0001011000010110100000010110110111010",
            41: "00010101011000000001010110111011010101010",
            45: "000101010110011000000001010110111011010101010",
            61: "0001010101011000000000010101010110111101111011101101010101010",
            69: "000101010101011001100000000001010101011011110111101110110101010101010",
        }.items():
            self.assertEqual(w.PROGRAMS[size], blc.parse(bits))

    def test_mixed_readout(self):
        for n in range(2, 7):
            m = numeral(n)
            a = (T, m)
            for i in range(1, 7):
                for phase, t in {
                    "power": (numeral(i), a),
                    "G": power(a, i, a),
                    "H": power(a, i, m),
                    "numeral": numeral(i),
                }.items():
                    self.assertEqual(w.fixed_bits(n, phase, i), len(blc.encode(nf(t))))
                for k in range(1, 6):
                    t = (numeral(k), power(R, i, m))
                    self.assertEqual(w.reversal_bits(n, i, k), len(blc.encode(nf(t))))
        for size in (32, 34):
            for n in range(3):
                answer = nf((w.PROGRAMS[size], numeral(n)))
                if n == 0:
                    self.assertEqual(answer, numeral(n))
                elif n == 2:
                    self.assertEqual(
                        len(blc.encode(answer)),
                        (
                            w.reversal_bits(2, 1, 2)
                            if size == 32
                            else w.fixed_bits(2, "G", 2)
                        ),
                    )

    def test_cancellation(self):
        # Keep M an unknown variable. Compare beta normal forms under its binder.
        m = 0
        a = (T, m)
        for i in range(1, 7):
            x = power(R, i, m)
            for k in range(1, 7):
                y = power(R, k, m)
                self.assertEqual(
                    nf(((x, y),)), nf(((power(R, i - 1, m), power(R, k - 1, m)),))
                )
                left = (power(a, i, a), power(a, k, m))
                right = (((power(a, i - 1, a), power(a, k - 1, m)), m), m)
                self.assertEqual(nf((left,)), nf((right,)))

    def test_power_rule(self):
        # The special first W row on a D symbol, with X left neutral.
        x = 0
        y = (T, x)
        for t in range(2, 6):
            w1 = (y, (numeral(t), y))
            for s in range(1, 5):
                left = (w1, power(y, s, x))
                right = ((power(y, s + t - 1, x), x), x)
                self.assertEqual(nf((left,)), nf((right,)))

    def test_phases(self):
        for n in range(17, 40):
            j = w.bounds(w.PROGRAMS[32], n)
            b = w.bounds(w.PROGRAMS[34], n)
            p = w.bounds(w.PROGRAMS[37], n)
            if n % 2:
                self.assertEqual(j, w.Bound("omega", (2, n), (2, n + 1)))
                self.assertEqual(b.lower, ((n - 3) // 4, n))
                self.assertEqual(p.lower, (1, n))
                self.assertEqual(p.eventual_upper, (2, n))
            else:
                self.assertEqual(j.lower, (n // 3, n))
                self.assertEqual(b.upper, (n // 3, n))
                self.assertEqual(p.lower, (n // 2, n))
        self.assertIsNone(w.bounds(w.PROGRAMS[34], 16))
        self.assertIsNone(w.bounds(named(r"\m.m (\a.a (\b\c.c b a)) m"), 50))


if __name__ == "__main__":
    unittest.main()
