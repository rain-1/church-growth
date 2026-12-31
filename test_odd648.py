from unittest import TestCase
from odd648 import Machine, N, X, W, Marked, Budget, Collision, check


class TestOrbit(TestCase):
    def test_cells(self):
        _, _, third = check()
        self.assertEqual({k for k in third if "*" in third[k]}, {"g"})

    def test_three_initial_power_rows(self):
        for n in (3, 5, 7, 10):
            a = Machine(n)
            for i in (1, 2, 3, 7):
                self.assertEqual(a.orbit(i, 1), (1, W(i - 1, n ** (n + 1))))
            self.assertEqual(a.app(W(0), N(n)), X(N(n)))
            self.assertEqual(a.app(W(2), N(n + 2)), W(1, (n + 2) * n ** (n + 2)))

    def test_stops(self):
        a = Machine(7)
        with self.assertRaises(Marked):
            a.app(W(0, a.w), W(1, a.w))
        with self.assertRaises(Budget):
            a.orbit(2, 2)
        with self.assertRaises(AssertionError):
            a.orbit((a.w - 3) // 2 + 1, 1)

    def test_whole_source_stops(self):
        from unittest.mock import patch
        from odd648 import Restart

        a = Machine(7)
        with self.assertRaises(Budget):
            a.source()
        with patch.object(a, "app", side_effect=Collision(3, 3)):
            self.assertIsInstance(a.source(), Collision)
        with patch.object(a, "app", side_effect=Collision(3, 1)):
            self.assertIsInstance(a.source(), Restart)
        with patch.object(a, "app", side_effect=[W(0), N(20), Collision(3, 3)]):
            self.assertIsInstance(a.source(), Restart)

    def test_restarts(self):
        a = Machine(3)
        limit = (a.w - 3) // 2
        for i in range(1, limit + 1):
            for h in (i, 1, a.w):
                with self.assertRaises(Collision):
                    a.app(W(i), W(h))
            # The smaller of the two lower bounds from the large restart.
            self.assertGreaterEqual(a.w - i - 2, limit)
