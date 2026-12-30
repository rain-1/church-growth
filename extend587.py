"""Report 587. Extend a successful address of U90 inside its residue class.

The caller supplies an n with a known answer I, positive Church numeral
or zero. This conditional compiler never tests a halting claim.
"""
import argparse
from hashlib import sha256
from math import lcm
from pathlib import Path

import wire551 as wire
from fold552 import IDENTITY, sk
from tree570 import D, I, K, Z, app, lam, lc, nf, walk

a, f = sk.app, sk.lam
ADD = f("uvgx", a("u", "g", a("v", "g", "x")))
MUL = f("uvgx", a("u", ("v", "g"), "x"))
POW2 = f("u", a("u", sk.BIT["0"], sk.ONE))
SUB = f("uv", a("v", sk.PRED, "u"))


def num(n):
    return sk.append_bits(sk.ZERO, bin(n)[2:])


def handler(n, zero=False, zeros=1):
    """Given the frame value, K and the target, return the common parent y."""
    p = sk.append_bits("m", IDENTITY+"0"*zeros)
    width = POW2, num(n)
    start = a(MUL, "p", width)
    size = POW2, a(ADD, start, num(n))
    count = a(SUB, size, a(ADD, start, width))
    erasers = a(ADD, count, num(2*n-(8 if zero else 4)))
    body = f("sc", a("c", num(n), a(erasers, "k", "t")))
    if zeros > 1:
        body = a(num(2*(zeros-1)), "k", body)
    return f("mkt", (f("p", body), p))


def frame(h, word, odd):
    """Tune p to a multiple of odd, changing only a field read as padding."""
    t = 3
    while pow(2, t, odd) != 1:
        t += 1
    # A costs one zero. K followed by t-3 A's costs 10...0 of width t.
    pad = "A" * ((odd-1)*t)
    m0 = int(wire.frame(h, word, "1", pad), 2)
    tail = len(wire.END) + len(wire.raw(word)) + len(IDENTITY) + 1
    weight = pow(2, t-1+tail, odd)
    k = (-(64*m0+56)*pow(weight, -1, odd)) % odd
    pad = ("K"+"A"*(t-3))*k + "A"*((odd-1-k)*t)
    m = wire.frame(h, word, "1", pad)
    assert (64*int(m, 2)+56) % odd == 0
    return m


def extend(n, word, modulus=1, zero=False):
    """Return digits of an index N > n with N = n mod modulus and mod 2^n."""
    if n < 9 or n % 5 != 4 or modulus <= 0:
        raise ValueError("need n >= 9, n = 4 mod 5 and a positive modulus")
    odd = modulus // (modulus & -modulus)
    zeros = max(1, (modulus & -modulus).bit_length()-1-n)
    sk.validate(word)
    h = sk.emit(wire.payload(handler(n, zero, zeros)))
    m = frame(h, word, lcm(odd, 5))
    return m + IDENTITY + "0"*zeros + format(n, f"0{n}b")


def checks():
    from test_wire551 import decode, trace
    from test_relay583 import expand
    # Open boundary equation. No assumptions on the protected term.
    y = lam(2, app(0, "old", "b"))
    assert nf(walk("0", y)) == "old"
    assert nf(walk("1000", y)) == app("b", lc.S, nf((K, lc.S)), K)
    for n in (9, 14):
        old = lc.church(n)
        assert nf(walk("0"*n, old)) == K
        assert nf(walk("0"*(n-1)+"1", old)) == nf((D, Z))
        for zero in (False, True):
            for length in (4, 9):
                b = lam(length+2*n-(8 if zero else 4), "target")
                parent = lam(2, app(0, old, b))
                assert nf(walk("0", parent)) == old
                first = [walk("1" + format(j, f"0{n}b"), parent) for j in range(3)]
                for result in ([Z] if zero else [I, lc.church(1), lc.church(4)]):
                    assert nf(app(result, *first, *(["junk"]*(length-3)))) == "target"
    assert nf((expand(POW2), lc.church(4))) == lc.church(16)
    for fn, x, y, z in ((ADD, 3, 4, 7), (MUL, 3, 4, 12), (SUB, 7, 3, 4)):
        assert nf(app(expand(fn), lc.church(x), lc.church(y))) == lc.church(z)
    # Test the literal SK wire of a sample lift. No success at 9 is assumed.
    for zero, modulus, target in [(False, 1, "AASKK"), (True, 7*2**12, "S")]:
        n = 9
        bits = extend(n, target, modulus, zero)
        p, tail = int(bits[:-n], 2), int(bits[-n:], 2)
        assert p % 5 == 0 and tail == n and (p << n) % modulus == 0
        zeros = 3 if zero else 1
        m = bits[:-n-len(IDENTITY)-zeros]
        assert (int(m, 2)*32+28) << zeros == p
        assert nf(walk("0"*(zeros-1), lam(2*(zeros-1), "y"))) == "y"
        h, args, b = decode(m, "1")
        assert b == target
        # The existing symbolic reader stops at COUNT. Check the replacement
        # is literal, then replay all its arguments including both code fields.
        finish = sk.emit(handler(n, zero, zeros))
        assert h.count(finish) == 1
        raw = h.replace(finish, sk.emit(wire.COUNT))
        assert raw == wire.payload_code()
        assert trace(raw, args) == m
        print("Template", n, target, modulus, zero, len(bits), sha256(bits.encode()).hexdigest())
    print("Copied boundary, three readouts, arithmetic and symbolic SK replay passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--n", type=int)
    parser.add_argument("--modulus", type=int, default=1)
    parser.add_argument("--zero", action="store_true", help="source hit was Church zero")
    parser.add_argument("--sk", default="AASKK")
    parser.add_argument("--output", type=Path)
    opts = parser.parse_args()
    if opts.check:
        checks()
    if opts.n is not None:
        try:
            bits = extend(opts.n, opts.sk, opts.modulus, opts.zero)
        except ValueError as exc:
            parser.error(str(exc))
        print("Binary digits", len(bits), "SHA-256", sha256(bits.encode()).hexdigest())
        if opts.output:
            opts.output.write_bytes(bits.encode("ascii"))
    elif not opts.check:
        parser.error("provide --n or --check")


if __name__ == "__main__":
    main()
