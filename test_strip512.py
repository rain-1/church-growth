"""Finite controls for report 512. The lower strip inductions are in test_odd37."""
import unittest

import blc
from blocks_bound import named
from odd37 import reject
from ranges import program
from strip512 import BOT, N, pair, prove, strip, w


def source(body):
    return named(r"\m." + body.replace("T", r"(\a\b.b m a)"))


class Strip(unittest.TestCase):
    def test_examples(self):
        for rank, body in [
            (22418570, r"m (m (\x.x T) m)"),
            (26471957, r"m (\x.m x x) T"),
            (28874078, r"m (\x.x T) Z"),
            (32117806, r"m (\x.x (x T)) m"),
            (32202022, r"m (m (\x.x T)) m"),
        ]:
            b = source(body)
            self.assertEqual(blc.parse(program(38, rank)), b)
            self.assertIsNone(reject(b))
            self.assertEqual(prove(b), "strip")

    def test_bottom(self):
        lost = "(m D T)"
        for p in (lost, rf"\x.{lost}", f"m {lost}", f"(T T) {lost}",
                  f"m D {lost}", "(T (T T)) (T (T (T T)))"):
            self.assertEqual(prove(source(p)), "strip", p)
        for p in (f"T {lost}", f"K I {lost}", rf"\x.x {lost}",
                  f"m (K I) {lost}", "T T", "(T T) (T T)",
                  "(T (T T)) (T T)", "m T T"):
            self.assertIsNone(prove(source(p)), p)
        with self.assertRaises(ValueError):
            prove(0)
        self.assertEqual(strip(source("(T T) T")), ("n", "n", ("^", "n", ("^", "n", "n"))))

    def test_gaps(self):
        for q in (8, 9, 16, 27, 256):
            for i in range(2, 32):
                for j in range(2, 32):
                    if i != 2 and i != j and abs(i-j) < 6:
                        continue
                    self.assertEqual(pair(w(N, i), w(N, j)), BOT)
                    a, b = i, j
                    seen = set()
                    while (a, b) not in seen:
                        seen.add((a, b))
                        if b == 1:
                            b = q+a-1  # enclosing W_a
                        elif a == 1:
                            self.assertGreaterEqual(b, 7)
                            break
                        else:
                            a, b = b-1, a-1
                    else:
                        self.assertEqual(q % 2, 0)
        # Exact heights matter even when both lower bounds are huge.
        self.assertIsNone(pair(w(N, "n"), w(N, ("+", "n", 1))))
        self.assertIsNone(pair(w(N, 2), w(("n", "n", ("^", "n", "n")), 2)))


if __name__ == "__main__":
    unittest.main()
