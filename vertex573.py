"""Report 573. One address, a common subtree, two different roots."""
from functools import cache
from hashlib import sha256
import blc
import tree570 as tr

lc, sk = tr.lc, tr.sk
SOURCE = lc.lam(1, lc.app(0, tr.STEP, 0, 0))
BITS = "000101011000000101110010110000000010111101001110100000110011100001101101010"
HEADER = "1" + tr.HEADER
OFFSETS = {"A": 1, "K": 4, "S": 2}
CODES = {c: w[:i] + tr.fold.IDENTITY + w[i:]
         for c, i in OFFSETS.items() for w in [tr.CODES[c]]}


@cache
def arithmetic():
    return tr.make_arithmetic(HEADER, CODES)


def address(b):
    """Binary index. Only the indexed subtree is a universal readout."""
    sk.validate(b)
    return "1" + HEADER + "".join(CODES[d] for d in sk.packet(arithmetic(), b))


def costs():
    def weight(w):
        return sum(len(CODES[c]) for c in w)
    unit = {c: weight(c + sk.PREFIX[c]) for c in sk.ALPHABET}
    fixed = 1 + len(HEADER) + weight("AAA") + 2 * weight(sk.END)
    return fixed + sum(unit[c] * arithmetic().count(c) for c in unit), unit


def expected(n):
    v = lc.app(0, *([lc.Z] * n))
    return lc.lam(2, v)


def checks():
    assert len(BITS) == 75 and blc.parse(BITS) == SOURCE
    x = "x"
    assert int('1' + HEADER, 2) % 5 == 4 and lc.nf(tr.walk(HEADER, x)) == tr.I
    for c, word in CODES.items():
        assert int('100' + word, 2) % 5 == 4
        assert lc.nf(tr.walk(word, x)) == lc.nf(tr.walk(tr.CODES[c], x))
    # Root calculation on literal inputs and on the symbolic left spine.
    for n in (9, 14, 19, 24):
        num = lc.church(n)
        a = lc.nf(tr.walk('0'*n, num))
        b = lc.nf(tr.walk('0'*(n-1)+'1', num))
        assert a == tr.K and b == lc.nf((tr.D, tr.Z))
        inert = [f'R{i}' for i in range(n-1)]
        assert lc.nf(lc.app(num, a, (num, b), *inert)) == expected(n)
        assert len(lc.blc(expected(n))) == 8*n+6
        if n <= 14:
            assert lc.nf((SOURCE, num)) == expected(n)
    # Arbitrary P, exact count even with the numeral at each leaf.
    for h in range(1, 7):
        seed = 'P'
        for _ in range(3*h):
            seed = tr.K, seed
        for n in (1, 2, 5):
            assert lc.nf(lc.app(lc.church(h), tr.STEP, lc.church(n), seed)) == 'P'
    sk.validate(arithmetic())
    fixed, unit = costs()
    print("Fixed SK nodes:", len(arithmetic()))
    print("Digits:", fixed, "+ per target symbol", unit)
    digits = address("AASKK")
    assert len(digits) == fixed + sum(unit[c] for c in "AASKK")
    assert int(digits, 2) % 5 == 4
    print("Identity:", len(digits), sha256(digits.encode("ascii")).hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit('Run without -O')
    checks()
