"""Finite checks for the odd-input 35-bit construction in note 279."""
import blc
from atlas import numeral
from negative42 import observe
from residue42 import Machine
from symbolic import I

SOURCE = "00010101100000010111001101101101010"
STEP = ((((1, (0, 1)), 1),),)  # G a b = a (b a) a


def head(t):
    for _ in range(100):
        if len(t) == 1:
            return t
        stack = []
        while len(t) == 2:
            stack.append(t[1])
            t = t[0]
        t = blc.subst(t[0], stack.pop())
        while stack:
            t = t, stack.pop()
    raise ValueError("head reduction budget")


def check(limit=14):
    source = blc.parse(SOURCE)
    assert source == ((((0, STEP), 0), 0),) and len(SOURCE) == 35
    assert head((source, numeral(0))) == I
    assert observe(source, 1, 4096) == 1
    pairs = 0
    for n in range(2, limit + 1):
        m = Machine(budget=150000, modulus=60)
        try:
            op = m.visit(STEP, (m.put("N", n),))
            levels = [m.put("N", n)]
            for _ in range(n):
                levels.append(m.call(op, levels[-1]))
            assert m.evaluate(source, n) == m.call(levels[n], levels[0])
            assert m.check(source, n) == ("numeral" if n % 2 else "short")
            for i, x in enumerate(levels[1:], 1):
                for a in (x, m.call(levels[0], x)):
                    for y in levels:
                        for b in (y, m.call(levels[0], y)):
                            v = m.values[m.call(a, b)]
                            if i % 2:
                                assert v[0] == "N" and v[1] >= 2
                            else:
                                assert v[:2] == ("P", levels[i-1])
                            pairs += 1
        finally:
            m.close()
    return pairs


if __name__ == "__main__":
    print(SOURCE, check(), "application checks")
