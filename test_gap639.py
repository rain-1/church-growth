from unittest import TestCase

from gap635 import SOURCE, discover
from gap639 import check, evaluator, height_product, prove, tail, universal, verify


class OddTower(TestCase):
    def test_certificate(self):
        check()
        self.assertEqual(prove(SOURCE), 'partial')
        self.assertEqual(prove((SOURCE[1], SOURCE[1])), 'partial')
        self.assertEqual(prove((((SOURCE, (0, 0)), 0),)), 'partial')
        self.assertIsNone(prove(SOURCE[1]))

    def test_mixed(self):
        verify({(5, 40): 0, (5, 42): -2})
        _, finite = discover()
        for h in range(40, 77, 2):
            self.assertEqual(finite(5, h), -(h % 4))
        with self.assertRaises(AssertionError):
            verify({(25, -2): 0})  # no weight premise
        with self.assertRaises(AssertionError):
            verify({(5, 42): 0})

    def test_arbitrary_heights(self):
        call, count = universal()
        self.assertEqual(count, 2137)
        with self.assertRaises(ValueError):
            call(90, -2)
        self.assertEqual(call(90, -2, power_count=40), -9)
        self.assertEqual(call(90, -2, power_count=46), -1)
        _, finite = discover()
        for i in range(1, 76):
            for j in range(1, 76):
                self.assertEqual(call(i, j), finite(i, j))
                # Here 2p >= 80, so the P_2 condition is sufficient too.
                self.assertEqual(call(i, -j), finite(i, -j))

    def test_literal_height_api(self):
        _, finite = discover()
        for i in range(1, 76):
            for j in range(1, 76):
                for col in (j, -j):
                    self.assertEqual(height_product(i, col), -finite(i, col))
        large = 10**80
        self.assertEqual(height_product(large, large+2), large-3)
        self.assertEqual(height_product(large+17, -(large+17)), large+16)
        self.assertEqual(height_product(large+52, -(large+37)), 0)
        self.assertEqual(height_product(large, -2, 40), large-81)
        with self.assertRaises(ValueError):
            height_product(large, -2)

    def test_odd_literal_heights(self):
        mul = evaluator(1, {})
        for i in range(33, 54, 2):
            x = 'd'*i+'M'
            self.assertEqual(mul('dH', 'd'+x), 'ph'+x)

    def test_loop(self):
        i, loop = tail('M')
        self.assertEqual((i, len(loop)), (4, 9))
        self.assertEqual(loop[0], ('hhdddddM', 'dphhhdddddM'))
        self.assertEqual(tail('pddM'), (i, loop))
