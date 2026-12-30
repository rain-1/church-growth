"""Report 591. Compile two independent Church programs into one progression.

First target P is returned by V98, guarded by U90. Second target Q is
returned directly by W90. Targets are prefix SK or literal closed BLC.
"""
import argparse
from hashlib import sha256
from pathlib import Path

import relay583 as old
import short586 as new
from tree570 import D, I, K, Z, lc, sk, app, lam, nf

c = lc.church


def combine(slow, fast):
    # The outer binder order is r i b. Only b's first operand changes.
    even = app(1, old.FLIP, K)
    return new.resume(app(even, fast, lam(2, slow)))


def controller(p, q):
    scanner = app(new.DELTA, old.R, old.delayed(p, True), Z)
    return combine(scanner, new.handler(q, "indexed"))


def progression(p, q):
    r = controller(old.parse_sk(p), old.parse_sk(q))
    return new.place(new.encode(r, True))


def checks():
    omega = new.DELTA, new.DELTA
    nxt = lambda r, i: app(new.DELTA, r, c(i))
    for i in range(9):
        assert nf(app(c(i), old.FLIP, K)) == (K if i % 2 == 0 else Z)
    # Original call. Supply one Z and a neighbour containing a diverger.
    # Check every remaining pair transition and both readouts with open u.
    scanner = app(new.DELTA, old.R, "u", Z)
    r = combine(scanner, new.handler(omega, "indexed"))
    for k in (0, 1, 2, 5):
        suffix = [omega, (D, omega)] * k
        u90 = app(nxt(r, 0), Z, (D, omega), *suffix)
        assert nf(u90) == nf(app(new.DELTA, old.R, "u", c(k)))
        assert nf(app(u90, c(14), c(14))) == app("u", I, c(k))
    # Swapped call. An actual divergent scanner may occupy the unused field.
    for n in (4, 6):
        r = combine(omega, new.handler("q", "indexed"))
        a = app(nxt(r, 0), *([Z]*n))
        t = nf(app(c(n), a, (D, omega)))
        for _ in range(2**n-n-4):
            t = nf(app(c(n), t, omega))
        assert t == ("q", c(old.strip(n+2)//5))
    # Both targets occur in the assembled controller at the promised sites.
    r = controller("p", "q")
    assert nf(app(nxt(r, 0), Z, (D, omega), c(14), c(14))) == ("p", c(0))
    assert nf(app(nxt(r, 4), (D, omega))) == lam(14, ("q", c(1)))
    print("Parity dispatcher, pair scanner, suspended divergers and eraser counts passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--p", default="AASKK")
    parser.add_argument("--q", default="K")
    parser.add_argument("--blc", action="store_true", help="read both targets as BLC")
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        checks()
    try:
        p, q = args.p, args.q
        if args.blc:
            p, q = sk.from_blc(p), sk.from_blc(q)
        prog = progression(p, q)
        n = prog.address(args.index)
    except ValueError as exc:
        parser.error(str(exc))
    for j in (0, 1, 7, 2**65, args.index):
        m = prog.address(j)
        assert m % 10 == 4 and old.strip(m+2)//5 == j
    bits = bin(n)[2:].encode()
    print("Step 5 * 2^", prog.step.bit_length()-3, "address digits", len(bits))
    print("SHA-256", sha256(bits).hexdigest())
    if args.output:
        args.output.write_bytes(bits)


if __name__ == "__main__":
    main()
