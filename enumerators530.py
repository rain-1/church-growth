"""Finite replays for report 530. Run python3 -B enumerators530.py.

A budget exit aborts the check. No timeout or bounded test certifies the
unbounded statements about enumerators, record growth or divergence.
"""
from itertools import product
from pathlib import Path
import re

import binary581
import blc
import fold499
import relay583
import short586
import tick_census
import universal492 as stream
import universal496
import verify_61
import wire551
from atlas import numeral
from blocks_bound import named
from shortlist35 import nf


STEP = r"(\g\t\x.g (g t (x S K)) (\a.a x))".replace("S", stream.S_DEF)
U = named(r"\n.n G I n n".replace("G", STEP))
W = named(r"\n.n G n I n".replace("G", STEP))
V = named(r"\n.n G I n n n n".replace("G", STEP))
WRAPPED_W = named(r"\n\f.n G n I n f".replace("G", STEP))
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


def check_addresses():
    """Compare address costs and test the additive bound from report 592."""
    target = "AASKK"
    assert len(wire551.address(target)) == 210444
    assert len(binary581.suffix(target)) == 135
    for compiler, costs in [(short586, (12168, 12369, 987543)),
                            (relay583, (2167, 27650, 1422422))]:
        for mode, digits in zip(short586.MODES, costs):
            prog = compiler.progression(target, mode)
            assert 0 < prog.first < prog.step
            assert prog.first.bit_length() == digits
            print(compiler.__name__, mode, "first address bits", digits)
    prog = short586.progression(target)
    extra = (prog.step-1).bit_length()
    assert extra == 987543
    # j is 1 followed by an arbitrary binary word, including its initial zeroes.
    for k in range(9):
        for letters in product("01", repeat=k):
            word = "".join(letters)
            j = int("1"+word, 2)
            assert bin(j)[3:] == word
            n = prog.address(j)
            assert n.bit_length() <= extra + k + 1
            assert divmod(n, prog.step) == (j, prog.first)
    for j in (0, 1, 2, 256, 511):
        assert relay583.strip(prog.address(j)+2)//5 == j
    print("Additive address bound checked on all 511 words through eight bits.")


def check():
    assert U == relay583.BASE and W == short586.SOURCE and V == relay583.SOURCE
    assert blc.encode(binary581.source()) == binary581.BITS
    report = Path(__file__).parent / "reports" / "530-enumerators.md"
    literals = re.findall(r"^[01]{70,}$", report.read_text(), re.M)
    assert literals == list(map(blc.encode, [U, W, fold499.U, EXACT, WRAPPED_W, WRAPPED]))
    for length, t in [(90, U), (90, W), (93, fold499.U), (94, universal496.U),
                      (98, V), (99, WRAPPED_W), (102, WRAPPED),
                      (127, binary581.source()), (157, stream.PROGRAM), (161, EXACT)]:
        bits = blc.encode(t)
        assert len(bits) == length and blc.parse(bits) == t
    print("Eight enumerators, two wrappers and the six displayed BLC strings checked.")
    for i, u, w in [(0, stream.I, numeral(0)), (1, stream.I, stream.I),
                    (2, numeral(4), (numeral(4),))]:
        assert full((U, numeral(i))) == u
        assert full((W, numeral(i))) == w
    check_addresses()

    # The change of seed repairs address one, which originally missed C_0.
    assert full((stream.PROGRAM, numeral(1))) != numeral(0)
    for n in range(511):  # All Jot words through eight digits.
        w = stream.word(n)
        assert stream.address(w) == n
        assert full((EXACT, numeral(n))) == nf(stream.interpret(w)), (n, w)
    assert stream.address("11111000") == 503
    assert full((EXACT, numeral(503))) == stream.S
    print("All 511 addresses through eight digits agree. Address 503 returns S.")

    # Each wrapped body becomes lambda f.(body[x]) f for closed x.
    # Check the de Bruijn shifts on examples without evaluating body_U.
    for x in [stream.I, stream.K, stream.S, *map(numeral, range(10))]:
        for t, wrapper in [(W, WRAPPED_W), (fold499.U, WRAPPED)]:
            a = blc.subst(t[0], x)
            assert blc.subst(wrapper[0], x) == ((a, 0),)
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
