import unittest

import atlas
import domains
import orbits
import positive


class Orbits(unittest.TestCase):
    def test_rigid(self):
        # The input can discard the entire argument. A fresh binder cannot.
        f = ((0, (atlas.OMEGA,)),)
        self.assertEqual(domains.cutoff(f)[0], 1)
        self.assertEqual(atlas.point(f, 0), 4)
        self.assertEqual(domains.cutoff((((0, atlas.OMEGA),),))[0], 0)

    def test_peel(self):
        seed = atlas.DUP
        for k in range(6):
            f = (((0, atlas.DUP), seed),)
            self.assertEqual(domains.cutoff(f)[0], k + 1)
            for n in range(k + 1):
                self.assertEqual(atlas.point(f, n), 8 + 2 * (k - n))
            self.assertEqual(atlas.point(f, k + 1), "D")
            seed = (seed,)

    def test_knot(self):
        f = (orbits.KNOT, orbits.KNOT)
        self.assertEqual(domains.cutoff(f), (1, "knot"))
        self.assertEqual(atlas.point(f, 0), 4)

    def test_growth(self):
        for n in range(1, 7):
            self.assertEqual(atlas.point(atlas.diagonal(orbits.THREAD), n),
                             (10 + 9*n) * 2**(n-1) - 2)

    def test_thread(self):
        f = (orbits.THREAD, orbits.THREAD)
        self.assertEqual(positive.search(f)["rule"], "thread-diagonal")
        for n in range(5):
            self.assertEqual(atlas.point(f, n), atlas.point(atlas.diagonal(orbits.THREAD), n))

    def test_delayed_input(self):
        for k in range(6):
            seed = k
            for _ in range(k):
                seed = (seed,)
            f = (((0, ((0, atlas.DUP),)), seed),)
            self.assertEqual(domains.cutoff(f)[0], k + 2)
            for n in range(k+2):
                expected = 5*n + 6 + 2*(k-n) if n <= k else 4 * 2**n
                self.assertEqual(atlas.point(f, n), expected)
            self.assertEqual(atlas.point(f, k+2), "D")

    def test_constant_self(self):
        f = ((((0, (1,)),), (0, atlas.DUP)),)
        self.assertEqual(domains.cutoff(f), (2, "constant-self"))
        self.assertEqual([atlas.point(f, n) for n in range(4)], [6, 8, "D", "D"])
