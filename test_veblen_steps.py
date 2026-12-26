import unittest

from veblen_steps import ONE, ZERO, advance, certify, iterate, phi, step


class Descent(unittest.TestCase):
    def test_sequences(self):
        for j in range(6):
            for x in range(2, 6):
                for arg in (ZERO, ONE, phi(j + 1, ONE) + ONE, phi(0, ONE)):
                    a = phi(j + 1, arg)
                    u = step(a, x)
                    self.assertTrue(certify(phi(j, u), u, x))
                    for t in range(2, x + 1):
                        self.assertTrue(certify(u, step(a, t), x))
        # The raw step out of epsilon_0 fails the safety requirement.
        e = phi(1, ZERO)
        self.assertFalse(certify(e, step(e, 2), 2))
        self.assertFalse(certify(ONE, ONE * 2, 2))
        with self.assertRaises(ValueError):
            step(ZERO, 3)

    def test_restart(self):
        # The two branches needed by U_1 g_j. Try both the minimally
        # sufficient iteration count and a larger one, at several rows.
        for j in range(6):
            for x in range(2, 6):
                for rho in (None, ZERO, ONE, phi(0, ONE), phi(j + 2, ZERO)):
                    b = ZERO if rho is None else phi(j + 1, rho) + ONE
                    limit = phi(j + 1, ZERO if rho is None else rho + ONE)
                    for count in (x + 1, x + 3):
                        upper = iterate(lambda a: advance(j, a), count, b)
                        middle = iterate(lambda a: phi(j, a), count - (rho is None), b or ONE)
                        self.assertTrue(certify(upper, middle, x), (j, x, rho))
                        self.assertTrue(certify(middle, step(limit, x), x), (j, x, rho))

    def test_diagonal_contexts(self):
        for x in range(2, 6):
            for j in range(1, 5):
                for a in (phi(0, ONE), phi(j, ZERO), phi(j + 1, ONE)):
                    lower = step(a, x)
                    for k in (0, 0, j, j + 1):
                        lower = phi(k, lower)
                        a = phi(k, a)
                        self.assertTrue(certify(lower, step(a, x), x))
                # Both the exceptional first step and the regular route.
                for t in (x, x + 1):
                    for exp in (ZERO, ONE, phi(j, ZERO)):
                        self.assertTrue(certify(phi(0, exp) * t,
                                                step(phi(0, exp + ONE), x), x))
