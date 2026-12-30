"""The single occurrence of the last variable in a numeral. Report 488."""
from blocks_bound import named
from clocks34 import tree
from symbolic import app, lam

SOURCE = named(r"\m.m (\a\b\c.a c a b) m")
RANK = 5029597


def trapped(f):
    """No literal index for n>=2. Return False when the theorem does not apply.

    λm.Q (λa b c.a u1 ... ur b) V. The terms u are either c (at
    least once) or application trees of a. Q,V are input trees.
    """
    if not lam(f) or not app(f[0]) or not app(f[0][0]):
        return False
    (q, op), seed = f[0]
    if not (tree(q) and tree(seed) and lam(op) and lam(op[0]) and lam(op[0][0])):
        return False
    b = op[0][0][0]
    if not app(b) or b[1] != 1:
        return False

    def closed_operand(t):
        return t == 2 or app(t) and closed_operand(t[0]) and closed_operand(t[1])

    b = b[0]
    size = copies = 0
    while app(b):
        b, arg = b
        if arg == 0:
            copies += 1
        elif not closed_operand(arg):
            return False
        size += 1
    return b == 2 and size >= 2 and copies > 0
