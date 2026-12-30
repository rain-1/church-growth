"""Prescribe the prefix and binary length of a 93-bit address (q = 1).

An exact padding solution is guaranteed once slack is at least 688800.
Uses only the Python standard library.
"""
import argparse
from functools import lru_cache
import hashlib
from pathlib import Path

import address as c


def tail(i):
    # Nine bits suffice for every required suffix, with room for a borrow.
    t = (312 - (i << 9)) % 320 or 320
    return f"{t:09b}"


def header(prefix):
    if not prefix.startswith("1") or set(prefix) - set("01"):
        raise ValueError("use a nonempty binary prefix beginning with 1")
    return prefix + tail(int(prefix, 2) % 5)


def letters(prefix):
    return prefix.translate(str.maketrans("01", "KS"))


@lru_cache(None)
def payload_code():
    # c uses K for 0 and S for 1. Its A action is immaterial.
    bits = c.step([c.BIT["0"], c.BIT["0"], c.BIT["1"]])
    p = c.app("p", bits, c.ZERO)
    rot = c.lam("zabcde", c.app("z", *"bcdea"))
    first = c.lam("abcde", "a")
    tails = [c.lam("x", c.append_bits("x", tail(i))) for i in range(5)]
    seed = c.app(p, rot, first, *tails, p)

    basic = [c.action(d) for d in c.ALPHABET]
    raw = c.step("aks")
    quoted = c.step([c.action_word(c.PREFIX[d]) for d in c.ALPHABET])
    finish = c.action_word(c.END)
    t = c.append_bits(seed, c.encode("AAAAA"))
    t = c.app("u", raw, t)
    for var in "uvpd":
        t = finish, c.app(var, quoted, t)
    t = c.app("v", raw, t)
    return c.emit(c.app(c.lam("aksuvpdr", c.app(c.COUNT, t, "K", "r")), *basic))


def packet(a, b, p, d):
    return "AAAAA" + a + c.quote(a) + c.quote(b) + c.quote(p) + c.quote(d) + b


def unpadded(b, prefix):
    c.validate(b)
    fixed = len(header(prefix)) + c.weight("AAAAA") + 4*c.weight(c.END)
    raw = payload_code() + b
    quoted = raw + letters(prefix)
    return fixed + c.weight(raw) + sum(quoted.count(d)*c.weight(c.PREFIX[d]) for d in c.ALPHABET)


def padding(slack):
    # 862 K and 801 S. Solve 862*x + 801*y = slack, with x in [0,800].
    k, s = (c.weight(c.PREFIX[d]) for d in "KS")
    x = (slack * pow(k, -1, s)) % s
    y = (slack - k*x) // s
    if y < 0:
        raise ValueError("insufficient slack for this padding, try at least 688800")
    return "K"*x + "S"*y


def address(b, prefix, length):
    d = padding(length - unpadded(b, prefix))
    w = packet(payload_code(), b, letters(prefix), d)
    digits = bin(int(header(prefix) + c.encode(w), 2) - 3)[2:]
    if len(digits) != length or not digits.startswith(prefix) or int(digits, 2) % 5 != 4:
        raise ValueError("address check failed")
    return digits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sk", default="AASKK")
    parser.add_argument("--prefix", default="101")
    parser.add_argument("--length", type=int)
    parser.add_argument("--output", type=Path)
    opt = parser.parse_args()
    try:
        base = unpadded(opt.sk, opt.prefix)
        length = base + 688800 if opt.length is None else opt.length
        print("Digits without padding:", base)
        digits = address(opt.sk, opt.prefix, length)
    except ValueError as exc:
        parser.error(str(exc))
    if opt.output:
        opt.output.write_bytes(digits.encode("ascii"))
    print("Fixed SK nodes:", len(payload_code()))
    print("Address digits:", len(digits))
    print("Address SHA-256 (ASCII, no newline):", hashlib.sha256(digits.encode()).hexdigest())


if __name__ == "__main__":
    main()
