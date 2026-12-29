import unittest

from gate49 import below, check, distance, search
from phase49 import balanced, boundary, equations, even_cycles, solutions, source


class PhaseTests(unittest.TestCase):
    def test_wrapper(self):
        source()

    def test_minimal(self):
        self.assertEqual(list(solutions(1)), [])
        self.assertEqual(list(solutions(2)), [(1, 0)])
        self.assertEqual(balanced(equations((1, 0))), [2, 2])

    def test_staging(self):
        graph = equations((1, 0))
        # Artificially insist that all signs agree across components.
        for i, edges in enumerate(list(map(list, graph))):
            for j, flip in edges:
                graph[j].append((i, flip))
        with self.assertRaisesRegex(ValueError, "negative recursive type"):
            balanced(graph)

    def test_cycles(self):
        for pred in [(1, 0, 0), (1, 0, 3, 2), (1, 2, 3, 0)]:
            self.assertTrue(even_cycles(pred))
            balanced(equations(pred))
        for pred in [(1, 2, 0), (1, 0, 2), (1, 0, 3, 4, 2)]:
            self.assertFalse(even_cycles(pred))
            with self.assertRaisesRegex(ValueError, "negative recursive type"):
                balanced(equations(pred))
        for pred in [(), (2, 0), (-1,), (True,)]:
            with self.assertRaisesRegex(ValueError, "wiring"):
                equations(pred)

    def test_arrow_variance(self):
        fact = ("U", ("M", "H"))
        self.assertTrue(below((("M", "H"), "R"), ("U", "O"), fact))
        self.assertFalse(below(("U", "O"), (("M", "H"), "R"), fact))
        self.assertFalse(below((("M", "H"), "R"), ("U", "O"), ("J", "M")))
        with self.assertRaisesRegex(ValueError, "fixed end pairs"):
            check("HRLO")

    def test_change_the_second_pair(self):
        for p in (3, 4, 11):
            a, b, c = search(p)
            self.assertEqual(a, (0, 1, []))
            self.assertEqual(b, (1, 4*(2*p-4), []))
            self.assertEqual(c[:2], (2, 8*(2*p-4)*(2*p-5)))
            self.assertEqual(set(c[2]), {"HR"+x+y+"HR"*(p-2)
                                         for x in "RL" for y in "OAH"})
            self.assertEqual(c[2][0], "HRLO"+"HR"*(p-2))
            self.assertLess(distance(c[2][0]), distance(c[2][1]))

    def test_boundary(self):
        bits, paths = boundary()
        self.assertEqual(bits, "0000011000000101100001101000011010")
        self.assertEqual(len(paths), 6)


if __name__ == "__main__":
    unittest.main()
