"""The 94-bit universal fold, report 496.

This is a finite replay of the fold, five-cycle, selector, compiler and
suffix arithmetic. The self-describing lambda program inside the proof is
an existence argument. We do not execute astronomical Church inputs.
"""
from functools import cache

import blc
from blocks_bound import named
from universal492 import I, K, S, S_DEF, interpret as jot, nf, numeral, quote

BITS = (
    "00010101011000000001011110010111101100101100000000101111010011101000"
    "00110000001110111000101010"
)
BODY = r"(\g\t\x.g (g t (x S K)) (\a\b.a x))"
F = named(BODY.replace("S", S_DEF))
U = named(r"\n.n F I n n".replace("F", BODY).replace("S", S_DEF))
Z = numeral(0)
R = named(r"\x\a\b.a x")
ONE = "110010"
SHIFT = "1000"
DOUBLE = tuple(named(r"\u\f\x." + body) for body in ("u f (u f x)", "f (u f (u f x))"))


def interpret(w, t=I):
    for b in w:
        t = ((t,S),K) if b == "0" else (R,t)
    return t


def expand(w):
    return w.replace("1", ONE)


def pad(w):
    """Convert standard Jot to the short basis. Force residues 2 and 1."""
    u = expand(w)
    j = 5 + pow(3 * pow(2, len(u), 5), -1, 5)
    k = (len(u) + 4*j - 2) % 5
    k += 5 * (k % 2)
    return SHIFT*j + expand("1010")*k + u


def address(w):
    return int(pad(w), 2) - 2


@cache
def push_digit(d):
    return "1" + quote(DOUBLE[int(d)])


def push_number(w):
    """Uniform Jot push of the Church numeral with binary representation 1w."""
    return "".join(push_digit(d) for d in reversed("1"+w)) + quote(Z)


def payload(decoder, target):
    """Decoder and target are Jot push codes, not the underlying terms."""
    return "111" + decoder + push_number(decoder) + push_number(target) + target


def controls():
    assert len(BITS) == 94 and blc.encode(U) == BITS and blc.parse(BITS) == U
    # Compare full beta normal forms at a free accumulator and free root.
    for j in range(6):
        x = 1
        for i in range(1 << j):
            word = format(i, f"0{j}b") if j else ""
            x = x, interpret(word, 0)
        assert nf(((((numeral(j), F), I), 1), 0)) == nf(x)
    for n in range(5):
        x = numeral(n)
        for i in range(1 << n):
            word = format(i, f"0{n}b") if n else ""
            x = x, interpret(word, numeral(n))
        assert nf((U, numeral(n))) == nf(x)


def bootstrap():
    m = named(r"\x\y.x y x")
    states = [I, Z, K, S, m, I]
    for x, y in zip(states, states[1:]):
        assert nf(interpret("0", x)) == y
    assert nf(interpret("1", Z)) == nf((R,Z))
    for a in range(7, 14):
        assert nf(interpret("00", numeral(a))) == I
    for a in (9, 14):
        # Keep distinct free arguments to identify the exact index selected.
        n = numeral(a)
        x, y = nf(interpret("0"*a, n)), nf(interpret("0"*(a-1)+"1", n))
        assert (x, y) == (K, nf((R,Z)))
        t = (n, x), y
        for i in range(2, a+6):
            t = t, i
        assert nf(t) == (((a+2,Z), a+4), a+5)


@cache
def normal_prefix(prefix):
    if not prefix:
        return I
    return nf(interpret(prefix[-1], normal_prefix(prefix[:-1])))


def compiler():
    from itertools import product
    assert nf(interpret(ONE, 0)) == nf(jot("1", 0))
    for p in (expand("1010"), SHIFT):
        assert nf(interpret(p)) == I
    for length in range(10):
        for bits in product("01", repeat=length):
            w = "".join(bits)
            u = pad(w)
            n = address(w)
            assert u[0] == "1" and len(u) % 5 == 2 and n % 5 == 4
            assert n >= len(u)+2 and n+2 == int(u, 2)
            assert (n-2-len(u)) % 5 == 0
            assert normal_prefix(u[:len(u)-len(expand(w))]) == I
            if length <= 3:
                assert nf(jot(w)) == nf(interpret(u))
    for k in range(7):
        for b in range(2):
            assert nf((DOUBLE[b], numeral(k))) == numeral(2*k+b)
    # Check that the generated number is supplied as the correct argument.
    for w in ("", "0", "1", "011", "1101"):
        q = numeral(int("1"+w, 2))
        t = Z
        for d in "1"+w:
            t = DOUBLE[int(d)], t
        assert nf(t) == q
        assert push_number(w) == quote(t)
    # Check the three nested application markers with four small push codes.
    sample = "111" + "".join(map(quote, (K, K, S, I)))
    assert nf(jot(sample, 0)) == (0, nf((((K, K), S), I)))
    for target in (I, K, S, numeral(2)):
        alpha, beta = quote(I), quote(target)
        w = payload(alpha, beta)
        n = address(w)
        assert n % 5 == 4 and (n-2-len(pad(w))) % 5 == 0
        # The suffix has 2**n - n - 3 entries. Don't materialize it.
        assert n.bit_length() <= 6*len(w)+162
    omega = named("D D")
    for count in range(1, 13):
        t = (numeral(count), K), numeral(3)
        for _ in range(count):
            t = t, omega
        assert nf(t) == numeral(3)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    controls()
    bootstrap()
    compiler()
    print(len(BITS), "bits. Fold, bootstrap, residue padding and arithmetic checked.")
