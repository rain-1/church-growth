"""Finite checks for the 157-bit enumeration in note 492.

The compiler emits word syntax consumed by a Church-input program. It
does not try to evaluate the enormous Church input of a general word.
"""

from ait_replay import output
from atlas import numeral
import blc
from blocks_bound import named
from shortlist35 import literal, nf
from symbolic import D, I, K

BITS = (
    "000101011000011000001100101100000010110011100101111000000000010110000101100"
    "1111101111100000011111100111010010111000000001011110100111010000011010001010000010"
)
S_DEF = r"(\x\y\z.x z (y z))"
STEP = r"(\g\t\x\c.c (\d.d (t g) (\a\b.x (a b))) (x S K))"
PREPEND = r"(\u\c.c (u (n F c)) I)"
CODE = r"\n.n (\s.s K) (n A n) Z"
PROGRAM = named(CODE.replace("A", PREPEND).replace("F", STEP).replace("S", S_DEF))
S = named(S_DEF)
B = named(r"\m\a\b.m (a b)")
BLOCK = "000110011111110000"
LOOP = "00011001111111110000111111100000"


def word(i):
    if i < 0:
        raise ValueError(i)
    return bin(i + 1)[3:]


def address(w):
    if set(w) - set("01"):
        raise ValueError(w)
    return int("1" + w, 2) - 1


def interpret(w, m=I):
    for bit in w:
        if bit == "0":
            m = (m, S), K
        elif bit == "1":
            m = B, m
        else:
            raise ValueError(bit)
    return m


def abstract(t):
    """Bracket abstraction, leaving the two closed atoms as strings."""
    if t == 0:
        return ("S", "K"), "K"
    if isinstance(t, str):
        return "K", t
    if isinstance(t, int):
        return "K", t - 1
    return ("S", abstract(t[0])), abstract(t[1])


def translate(t):
    if t == S:
        return "S"
    if t == K:
        return "K"
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return abstract(translate(t[0]))
    return translate(t[0]), translate(t[1])


def emit(t):
    if t == "K":
        return "11100"
    if t == "S":
        return "11111000"
    if isinstance(t, int):
        raise ValueError("free variable in quoted term")
    return "1" + emit(t[0]) + emit(t[1])


def quote(t):
    return emit(translate(t))


def observe(t):
    try:
        return output(t, limit=1_000_000)
    except ValueError:
        return "wrong shape"


def initial_records():
    """All extensions of BLOCK are excluded by the infinite-lambda lemma."""
    pre = named(r"\a\b.a (\c\d.a d (b d)) (b (\c\d.a d (b d)))")
    m = named(r"\x\y.x y x")
    h = (m,)
    assert nf(interpret(BLOCK[:-1])) == pre
    assert nf(named(r"\c\d.S d (K d)".replace("S", S_DEF))) == h
    assert nf((h, 0)) == m
    # Also check a pure weak-head loop, whose extensions lack a full NF.
    a = (S, m), S
    from last_loss import contract
    t = interpret(LOOP[-1], nf(interpret(LOOP[:-1])))
    goal = (a, (a,)), K
    assert contract(t) == goal
    t = goal
    for _ in range(6):
        t = contract(t)
    assert t == goal
    seen = {I}
    frontier = {I: ""}
    records, skipped = [], []
    for _ in range(20):
        later = {}
        for t, w in frontier.items():
            for b in "01":
                u = w + b
                if u == BLOCK:
                    assert t == pre
                    skipped.append(u)
                    continue
                v = nf(interpret(b, t))
                if v not in seen:
                    seen.add(v)
                    later[v] = u
                    z = literal(v)
                    if z is not None and address(u) >= 2 and (not records or z > records[-1][1]):
                        records.append((address(u), z))
        frontier = later
    assert skipped == [BLOCK]
    assert records == [(2, 1), (588825, 2)]
    print(len(seen), "normal forms through 20 word bits. Records", records)


def verify():
    assert len(BITS) == 157 and blc.encode(PROGRAM) == BITS
    assert blc.parse(BITS) == PROGRAM
    assert nf((PROGRAM, numeral(0))) == I
    assert nf((PROGRAM, numeral(1))) == nf(named(
        r"\x\c.c (\d.d (Z K) (\a\b.x (a b))) (x S K)".replace("S", S_DEF)))
    assert nf(interpret("0")) == numeral(0)
    assert nf(interpret("1")) == numeral(1)
    assert nf(interpret(emit("K"), 0)) == (0, K)
    assert nf(interpret(emit("S"), 0)) == (0, S)
    for t in (I, K, S, D, numeral(0), numeral(1), numeral(2), (S, (K, I))):
        w = quote(t)
        assert word(address(w)) == w
        assert nf(interpret(w, 0)) == (0, nf(t))
    records = []
    for i in range(255):
        w = word(i)
        assert address(w) == i
        t = PROGRAM, numeral(i)
        v = observe(t)
        if i >= 2:
            assert v == observe(interpret(w))
            if i < 12:
                assert nf(t) == nf(interpret(w))
        if type(v) is int and (not records or v > records[-1][1]):
            records.append((i, v))
    assert records == [(2, 1)]
    print(len(BITS), "bits. Checked inputs 0 through 254. Records", records)
    initial_records()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    verify()
