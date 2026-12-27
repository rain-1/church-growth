"""Numerical domains and early returns for the exchange programs, report 280."""

import blc
from reversal_table import Reversals, moving, pack, require


P = "00010110010110000001101101010"
Q = "00010101011000000110110101010"


def numerical(n):
    """The two exact success predicates, including the small exceptions."""
    if n < 0:
        raise ValueError("nonnegative input required")
    return (
        n in (1, 2) or (n % 2 == 0 and n % 12 != 2),
        n in (1, 2, 8) or n % 6 == 0,
    )


def audit(n):
    """Exact input 2..23, or the progression n + 12t for 24..35."""
    require(2 <= n < 36)
    table = Reversals(pack(n), stride=6 if n == 32 else 3)
    apply = table.predict
    m = table.X(0)
    top = table.X(moving(n) if n >= 24 else n)
    try:
        p = apply(table.power(top, pack(n)), m)
        q = apply(apply(top, m), m)
        require((p[0] == 0, q[0] == 0) == numerical(n))
        # The lower growth estimate needs a second pair after a return.
        first = None
        if n >= 24 and not n % 2:
            state = m
            for i in range(1, 5):
                state = apply(top, state)
                if state[0] == 0:
                    first = i
                    break
            require(first == (3, 4, 2)[n % 6 // 2])
        rows = table.verify()
        return p[0], q[0], first, rows
    finally:
        table.clear()


def check():
    r = (((0, 1),),)
    x = ((0, r), 0)
    require(blc.parse(P) == (((0, x), 0),))
    require(blc.parse(Q) == (((x, 0), 0),))
    # Inputs zero and one are by direct reduction in the report.
    print("base P-height Q-height first-return rows")
    for n in range(2, 36):
        print(n, *audit(n))


if __name__ == "__main__":
    check()
