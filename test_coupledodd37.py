"""Finite checks for the odd-input appender stack in report 305."""
from itertools import product
import unittest


def kind(word):
    """O = B | A I, I = A O | B I. The last B is the base."""
    if not word.endswith('B'):
        return None
    t = 'O'
    for ch in reversed(word[:-1]):
        if ch == 'A':
            t = 'I' if t == 'O' else 'O'
        elif ch != 'B' or t != 'I':
            return None
    return t


def weight(word, n):
    return word.count('A') + (n*n + 1)*(word.count('B')-1)


def shift(op, arg, n):
    """Return next operator, argument and optional stack run (operator, count).

    A None operator means that the phase has returned a new argument.
    """
    x, y = op[1:], arg[1:]
    if arg[0] == 'B':
        return 'A'*(n*n)+y, x, None
    if y == 'B':
        return None, 'B'*(n**n)+x, None
    return y, x, (y, n**n-1)


class OddStack(unittest.TestCase):
    def checked(self, u, v, n):
        self.assertEqual((kind(u), kind(v)), ('O', 'I'))
        a, b = weight(u, n), weight(v, n)
        self.assertGreater(a, 0)
        self.assertEqual((a % 2, b % 2), (0, 1))
        z, t, pending = shift(u, v, n)
        self.assertEqual(kind(t), 'I')
        if z is None:
            self.assertEqual(b, 1)
            self.assertGreaterEqual(weight(t, n), n*n+2)
            self.assertIsNone(pending)
        else:
            self.assertEqual(kind(z), 'O')
            self.assertEqual((weight(z, n), weight(t, n)), (b-1, a-1))
            self.assertNotEqual(z, 'B')
            if pending:
                self.assertEqual(pending, (z, n**n-1))
        return z, t, pending

    def test_short_words(self):
        forms = {'O': [], 'I': []}
        for length in range(10):
            for chars in product('AB', repeat=length):
                word = ''.join(chars) + 'B'
                if tag := kind(word):
                    forms[tag].append(word)
        self.assertNotIn('BB', forms['O'] + forms['I'])
        for n in (3, 5):
            long_inputs = 0
            for u, v in product(forms['O'][1:], forms['I']):
                if weight(u, n) < 4 or weight(v, n) < n*n+2:
                    self.checked(u, v, n)
                    continue
                long_inputs += 1
                stack = []
                for _ in range(3):
                    u, v, p = self.checked(u, v, n)
                    if p:
                        stack.append(p)
                self.assertTrue(any(weight(w, n) >= 4 and k >= 2 for w, k in stack))
            self.assertGreater(long_inputs, 500)

    def test_actual_entrance(self):
        n = 5
        u, v = 'A'*(n-1)+'B', 'A'*(n-2)+'B'
        stack = [(u, n**n-1)]
        for _ in range(8):
            # Eight phases suffice to exercise both transitions and returns.
            while u is not None:
                u, v, p = self.checked(u, v, n)
                if p:
                    stack.append(p)
            self.assertTrue(any(weight(w, n) >= 4 for w, _ in stack))
            u, count = stack.pop()
            if count > 1:
                stack.append((u, count-1))

    def test_long_entrances(self):
        for n in range(7, 40, 2):
            u, v = 'A'*(n-1)+'B', 'A'*(n-2)+'B'
            for _ in range(n-3):
                u, v, _ = self.checked(u, v, n)
            self.assertEqual((u, v), ('AAB', 'AB'))


if __name__ == '__main__':
    unittest.main()
