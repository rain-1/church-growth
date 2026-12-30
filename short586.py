"""Report 586. A 90-bit direct simulator on arithmetic progressions.

Python 3.10+. Only the binary address is emitted, never its Church numeral.
"""
import argparse
from hashlib import sha256
from pathlib import Path

import relay583 as old
from tree570 import D, I, K, S, Z, HEADER, digits, lc, sk, app, lam, nf, walk

c = lc.church
F = lam(3, app(2, app(2, 1, app(0, S, K)), lam(1, (0, 1))))
SOURCE = lam(1, app(0, F, 0, I, 0))
DOUBLE = lam(3, app(2, 1, app(2, 1, 0)))
DELTA = lam(1, (0, 0))
MODES = ("constant", "native", "indexed")


def handler(p, mode):
    """H_i under the three binders r, i, b of the controller."""
    if mode == "constant":
        q = p
    elif mode == "native":
        q = p, 3  # i under b, y and v
    elif mode == "indexed":
        q = p, (old.INDEX, 3)
    else:
        raise ValueError(mode)
    return lam(2, app(3, DOUBLE, c(1), K, app(3, K, q), *([I] * 6)))


def resume(h):
    return lam(3, app(0, h, app(2, 2, (old.SUCC, 1))))


def controller(p, mode):
    return resume(handler(p, mode))


def encode(r, indexed):
    leaf = old.as_sk(app(DELTA, r, Z))
    w = HEADER + digits(sk.emit(leaf))
    assert w.endswith("00") and not w.endswith(old.fold552.IDENTITY)
    return w + (old.fold552.IDENTITY * len(w) if indexed else "")


def path(word, mode):
    return encode(controller(old.parse_sk(word), mode), mode == "indexed")


def place(s):
    v, unit = int(s, 2), 1 << len(s)
    q = (1-v) * pow(unit, -1, 5) % 5
    return old.Progression(q * unit + v - 2, 5 * unit)


def progression(word, mode="indexed"):
    return place(path(word, mode))


def checks():
    assert len(lc.blc(SOURCE)) == 90
    assert old.BASE == lam(1, app(0, F, I, 0, 0))
    assert nf(app(F, "g", "t", "x")) == app(
        "g", app("g", "t", walk("0", "x")), nf(walk("1", "x")))
    for h in range(4):
        t = "t"
        for i in range(1 << h):
            x = walk(format(i, f"0{h}b") if h else "", "x")
            t = app("base", t, x)
        assert nf(app(c(h), F, "base", "t", "x")) == nf(t)
    for n in (14, 24, 34):
        N, m = c(n), n+2
        assert nf(walk("0"*n, N)) == K
        assert nf(walk("0"*(n-1)+"1", N)) == nf((D, Z))
        t = nf(app(N, I, K))
        t = nf(app(N, t, (D, Z)))
        for _ in range(n):
            t = nf(app(N, t, (DELTA, DELTA)))
        assert t == nf((D, Z))
        assert nf(app(N, t, "x")) == app("x", *([Z]*n))
        # Compare syntax here. The parent might have no normal form.
        assert walk(format(m+1, f"0{n}b"), N) == (
            D, walk(format(m//2, f"0{n-1}b"), N))
    # Force the entire second stage on mock streams including unsolvable terms.
    for n in range(4, 8):
        for mode in MODES:
            r = controller("p", mode)
            a = app(DELTA, r, Z, *([Z]*n))
            t = nf(app(c(n), a, (D, (DELTA, DELTA))))
            want = {"constant": "p", "native": ("p", c(n)),
                    "indexed": ("p", c(old.strip(n+2)//5))}[mode]
            assert t == lam(2**n-n-4, want)
            for _ in range(2**n-n-4):
                t = nf(app(c(n), t, (DELTA, DELTA)))
            assert t == want
    for mode in MODES:
        s = path("AASKK", mode)
        p = progression("AASKK", mode)
        assert 14 <= p.first < p.step == 5 << len(s)
        for j in (0, 1, 7, 2**65):
            n = p.address(j)
            assert n % 10 == 4 and bin(n+2).endswith(s)
            if mode == "indexed":
                assert old.strip(n+2)//5 == j
        print(mode, "suffix", len(s), "first address", p.first.bit_length(),
              sha256(bin(p.first)[2:].encode()).hexdigest())
    print("Fold, open transitions, controller, final erasers and addresses passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--sk", default="AASKK")
    source.add_argument("--blc")
    parser.add_argument("--mode", choices=MODES, default="indexed")
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    print("Source", len(lc.blc(SOURCE)), lc.blc(SOURCE))
    if args.check:
        checks()
    try:
        p = progression(args.sk if args.blc is None else sk.from_blc(args.blc), args.mode)
        bits = bin(p.address(args.index))[2:]
    except ValueError as exc:
        parser.error(str(exc))
    print("Mode", args.mode, "step 5 * 2^", p.step.bit_length()-3, "digits", len(bits))
    print("SHA-256", sha256(bits.encode()).hexdigest())
    if args.output:
        args.output.write_bytes(bits.encode())


if __name__ == "__main__":
    main()
