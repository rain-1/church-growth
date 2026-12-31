import unittest

from frontier650 import SQUARE, SWAP, check, last_hit, status


class Scope(unittest.TestCase):
    def test_incoming(self):
        check()

    def test_progressions(self):
        for n in range(600):
            answer = status(SQUARE, n)["source"]
            if n % 6 == 3:
                self.assertEqual(answer, "no-full-621")
            elif n < 10 or n % 2:
                self.assertEqual(answer, "unknown")
            elif n % 6 == 2:
                self.assertEqual(answer, "no-full-644b")
            else:
                self.assertEqual(answer, "numerical-647")

    def test_record_cutoffs(self):
        last = None
        for n in range(600):
            if status(SQUARE, n)["source"] == "numerical-647":
                last = n
            self.assertEqual(last_hit(n), last)
            if last:
                self.assertLessEqual(n-last, 3)

    def test_no_whole_verdict_from_an_orbit(self):
        for n in range(200):
            self.assertEqual(status(SWAP, n)["source"], "unknown")
        self.assertEqual(status(SWAP, 9)["finite_iterates_through_W"], 6)
        self.assertEqual(status(SWAP, 11)["finite_iterates_through_W"], 9)
        self.assertEqual(status(SWAP, 12)["finite_iterates_through_W"], 4)
        self.assertNotEqual(status(SWAP, 11)["W2_orbit_from_M"],
                            status(SWAP, 12)["W2_orbit_from_M"])
        self.assertEqual(status("00"+SWAP, 101), {"source": "unknown"})
        with self.assertRaises(ValueError):
            status(SQUARE, -1)
