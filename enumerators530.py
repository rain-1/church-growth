"""Finite replays for report 530. Run python3 -B enumerators530.py.

A budget exit aborts the check. No timeout or bounded test certifies the
unbounded statements about enumerators, record growth or divergence.
"""
from itertools import product

import blc
import fold499
import tick_census
import universal492 as stream
import universal496
import verify_61
from atlas import numeral
from blocks_bound import named
from shortlist35 import nf


EXACT = named(r"\n.n (\s.s K) (n A Z) Z".replace(
    "A", stream.PREPEND).replace("F", stream.STEP).replace("S", stream.S_DEF))
WRAPPED = named(r"\n\f.n G I n n f".replace(
    "G", fold499.BODY).replace("S", fold499.S_DEF))


def small_number(digits):
    """Build C_[digits] from two shared doubling operations. MSB first."""
    if set(digits) - set("01"):
        raise ValueError(digits)
    term = numeral(0)
    for d in digits:
        term = (1 if d == "0" else 0), term
    double, odd = universal496.DOUBLE
    return ((((term,),), double), odd)


def full(t):
    # Reuse the independent one-based closure evaluator, via literal BLC.
    positive = verify_61.parse(blc.encode(t))
    result = tick_census.normalize(positive, fuel=2_000_000)
    return blc.parse(verify_61.encode(result))


def check():
    for length, t in [(93, fold499.U), (94, universal496.U), (102, WRAPPED),
                      (157, stream.PROGRAM), (161, EXACT)]:
        bits = blc.encode(t)
        assert len(bits) == length and blc.parse(bits) == t
        if t in (WRAPPED, EXACT):
            print(length, bits)

    # The change of seed repairs address one, which originally missed C_0.
    assert full((stream.PROGRAM, numeral(1))) != numeral(0)
    for n in range(511):  # All Jot words through eight digits.
        w = stream.word(n)
        assert stream.address(w) == n
        assert full((EXACT, numeral(n))) == nf(stream.interpret(w)), (n, w)
    assert stream.address("11111000") == 503
    assert full((EXACT, numeral(503))) == stream.S
    print("All 511 addresses through eight digits agree. Address 503 returns S.")

    # For any closed x, W x contracts to lambda f.(body_U[x]) f.
    # Check the de Bruijn shifts on examples without evaluating body_U.
    for x in [stream.I, stream.K, stream.S, *map(numeral, range(10))]:
        a = blc.subst(fold499.U[0], x)
        assert blc.subst(WRAPPED[0], x) == ((a, 0),)
    assert tuple(len(blc.encode(t)) for t in universal496.DOUBLE) == (30, 35)
    for k in range(9):
        for word in product("01", repeat=k):
            digits = "".join(word)
            m = small_number(digits)
            assert len(blc.encode(m)) == 79 + 5*k - digits.count("1")
            assert full(m) == numeral(int("0" + digits, 2))
    print("Wrapper substitutions and 511 compressed numerals checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
