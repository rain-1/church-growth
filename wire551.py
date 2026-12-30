"""Direct argument channel for the 90-bit enumerator, reports 551 and 554.

Build an exact binary address, optionally with a prescribed prefix and length.
No attempt is made to expand a Church numeral at the resulting index.
"""
import argparse
import hashlib
from functools import lru_cache
from pathlib import Path

from fold552 import COUNT, RESET, APPLICATION, PUSH_K, PUSH_S, sk

app, lam = sk.app, sk.lam
RAW = dict(A=APPLICATION, K=PUSH_K, S=PUSH_S)
WIRE = dict(A="0", K="100", S="10100")
END = "1100"
CORRECTION = 6


def raw(w):
    return "".join(map(RAW.__getitem__, w))


def send(w):
    return "".join(map(WIRE.__getitem__, w)) + END


# Both tests are closed. K selects the first alternative, Z the second.
IS_S = lam("t", app("t", "K", "K", sk.ZERO, sk.I, ("K", "K"), sk.ZERO))
IS_KS = lam("t", app("t", lam("xy", sk.ZERO), lam("xy", "K"), sk.I, sk.I))
EMPTY = lam("aksx", "x")
PUSH = {d: lam("laksx", (d.lower(), app("l", *"aksx"))) for d in sk.ALPHABET}


def reader():
    """Read an SK-letter field into a left fold, then call a continuation."""
    def take(letter):
        return app("r", "r", (PUSH[letter], "l"), "c")

    # S K -> A. S (K S) K -> K. S (K S) (K S) K -> S.
    # At K S the field is complete. Unused final tokens are consumed lazily.
    more = lam("v", app(IS_KS, "v", ("K", take("S")), take("K")))
    first = lam("u", app(IS_KS, "u", more, take("A")))
    rec = lam("rlct", app(IS_S, "t", first, ("K", ("c", "l"))))
    return lam("r", app("r", "r", EMPTY)), rec


READ = reader()
# Collect four fields p,a,b,d in order, then take the target verbatim.
MORE = lam("rtc", ("r", lam("l", ("t", ("c", "l")))))
THREE = lam("fx", ("f", ("f", ("f", "x"))))
READ_FOUR = lam("r", app(THREE, (MORE, "r"), "r")), READ


def action(bits):
    # e and o stand for appending a binary zero and one, respectively.
    t = "x"
    for b in bits:
        t = ("o" if b == "1" else "e"), t
    return lam("x", t)


@lru_cache(None)
def payload(finish=COUNT):
    """The reader and arithmetic, constructed without using their own code."""
    # p represents binary digits using A for 0 and K for 1.
    t = app("p", "e", "o", "e", sk.ZERO)
    t = action(RESET), t
    t = app("u", *"aks", t)
    for var in "puvd":
        t = "z", app(var, *"fgh", t)
    t = app("v", *"aks", t)
    task = lam("puvd", app(finish, t, "K"))
    with_actions = app(lam("aksfghz", task),
                       *(action(x) for x in [*RAW.values(), *WIRE.values(), END]))
    return app(READ_FOUR, app(lam("eo", with_actions), sk.BIT["0"], sk.BIT["1"]))


@lru_cache(None)
def payload_code():
    return sk.emit(payload())


def frame(a, b, prefix, pad):
    p = prefix.translate(str.maketrans("01", "AK"))
    return prefix + RESET + raw(a) + send(p) + send(a) + send(b) + send(pad) + raw(b)


def unpadded(b, prefix="1"):
    sk.validate(b)
    if not prefix.startswith("1") or set(prefix) - set("01"):
        raise ValueError("use a nonempty binary prefix beginning with one")
    return len(frame(payload_code(), b, prefix, ""))


def pad_table(k):
    """Fixed-width representatives of all achievable residues mod 5."""
    words = [{0: ""}]
    for j in range(1, k+1):
        curr = {}
        for d, e in WIRE.items():
            if len(e) <= j:
                for r, w in words[j-len(e)].items():
                    curr.setdefault((r*2**len(e) + int(e, 2)) % 5, w+d)
        words.append(curr)
    return words[-1]


def address(b, prefix="1", length=None):
    base = unpadded(b, prefix)
    if length is None:
        length = base + CORRECTION
    slack = length - base
    if slack < CORRECTION:
        raise ValueError("need at least six padding bits")
    a = payload_code()
    # Reserve the last six bits for a correction. All other padding is A.
    d = "A" * (slack-CORRECTION)
    parts = frame(a, b, prefix, d)
    tail = END + raw(b)
    start = parts[:-len(tail)]
    r = ((1 - int(tail, 2)) * pow(2, -len(tail), 5) - (int(start, 2) << CORRECTION)) % 5
    digits = start + send(pad_table(CORRECTION)[r]) + raw(b)
    n = int(digits, 2) - 2
    result = bin(n)[2:]
    if n % 5 != 4 or len(result) != length or not result.startswith(prefix):
        raise ValueError("bad selector or prefix")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    args = cli.add_mutually_exclusive_group()
    args.add_argument("--sk", default="AASKK")
    args.add_argument("--blc")
    cli.add_argument("--prefix", default="1")
    cli.add_argument("--length", type=int)
    cli.add_argument("--output", type=Path)
    opt = cli.parse_args()
    try:
        tree = opt.sk if opt.blc is None else sk.from_blc(opt.blc)
        digits = address(tree, opt.prefix, opt.length)
    except ValueError as exc:
        cli.error(str(exc))
    print("Fixed SK nodes", len(payload_code()))
    print("Binary digits", len(digits))
    print("Address SHA-256", hashlib.sha256(digits.encode("ascii")).hexdigest())
    if opt.output:
        opt.output.write_bytes(digits.encode("ascii"))
