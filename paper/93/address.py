"""A concrete binary address compiler for the 93-bit lambda enumerator.

Python 3.10+, standard library only. Prefix SK uses A for application.
The compiled target need not normalize. The output encodes the *index* n,
not the Church numeral C_n and not the exponentially longer argument spine.
"""
import argparse
from functools import lru_cache
import hashlib
from pathlib import Path

HEADER = "100111000"
BLOCK = {"A": "101110010100110000", "K": "11001000", "S": "10110011000010100"}
ALPHABET = "AKS"


# SK syntax during compilation: a variable name, atom or pair (function, operand).
# The strings S and K denote the two closed atoms. Binders use lowercase.
def app(f, *args):
    for a in args:
        f = (f, a)
    return f


def lam(names, t):
    for name in reversed(names):
        t = abstract(name, t)
    return t


def free(x, t):
    return t == x if isinstance(t, str) else free(x, t[0]) or free(x, t[1])


def abstract(x, t):
    """Eliminate one binder without eta contraction."""
    if t == x:
        return app("S", "K", "K")
    if not free(x, t):
        return "K", t
    return app("S", abstract(x, t[0]), abstract(x, t[1]))


def emit(t):
    if isinstance(t, str):
        if t not in ("K", "S"):
            raise ValueError(f"unbound {t}")
        return t
    return "A" + emit(t[0]) + emit(t[1])


def validate(word):
    slots = 1
    for ch in word:
        if not slots or ch not in ALPHABET:
            raise ValueError("expected exactly one prefix SK tree")
        slots += 1 if ch == "A" else -1
    if slots:
        raise ValueError("incomplete SK tree")


def from_blc(bits):
    """Translate a closed BLC target, with no bound on bracket abstraction blowup."""
    i = 0

    def go(depth):
        nonlocal i
        if bits.startswith("00", i):
            i += 2
            return abstract(f"x{depth}", go(depth + 1))
        if bits.startswith("01", i):
            i += 2
            return go(depth), go(depth)
        end = bits.find("0", i)
        v = end - i
        if not 1 <= v <= depth:
            raise ValueError("free variable or incomplete input")
        i = end + 1
        return f"x{depth-v}"

    if set(bits) - set("01"):
        raise ValueError("BLC requires binary digits")
    t = go(0)
    if i != len(bits):
        raise ValueError("extra BLC digits")
    return emit(t)


def encode(word):
    return "".join(BLOCK[d] for d in word)


# Fold data for an alphabet of three symbols, represented by projections.
EMPTY = lam("fx", "x")
SELECT = {d: lam("aks", d.lower()) for d in ALPHABET}
CONS = {d: lam("tf", app("f", SELECT[d], ("t", "f"))) for d in ALPHABET}
PREFIX = {d: "A" + emit(CONS[d]) for d in ALPHABET}
END = emit(EMPTY)


def quote(word):
    return "".join(PREFIX[d] for d in word) + END


# Closed arithmetic over literal Church numerals.
ZERO = lam("fx", "x")
ONE = lam("fx", ("f", "x"))
I = lam("x", "x")
EVEN = app("m", "f", app("m", "f", "x"))
BIT = {"0": lam("mfx", EVEN), "1": lam("mfx", ("f", EVEN))}
PRED = lam("mfx", app("m", lam("gh", ("h", ("g", "f"))), lam("u", "x"), I))
COUNT = lam("m", app("m", PRED, app((PRED, (PRED, (PRED, "m"))), BIT["0"], ONE)))


def append_bits(t, digits):
    for d in digits:
        t = BIT[d], t
    return t


def action(word):
    return lam("x", append_bits("x", encode(word)))


def action_word(word):
    # The free variables a,k,s will be bound to the three numeral operations.
    t = "x"
    for d in word:
        t = d.lower(), t
    return lam("x", t)


def step(actions):
    return lam("dlx", ("l", app("d", *actions, "x")))


@lru_cache(None)
def payload_code():
    """Emit T before using its code. The function has no target parameter."""
    basic = [action(d) for d in ALPHABET]
    raw = step("aks")
    quoted = step([action_word(PREFIX[d]) for d in ALPHABET])
    finish = action_word(END)
    t = append_bits(ZERO, HEADER + encode("AAA"))
    t = app("u", raw, t)
    t = finish, app("u", quoted, t)
    t = finish, app("v", quoted, t)
    t = app("v", raw, t)
    return emit(app(lam("aksuvr", app(COUNT, t, "K", "r")), *basic))


def packet(a, b):
    return "AAA" + a + quote(a) + quote(b) + b


def address(b):
    validate(b)
    word = packet(payload_code(), b)
    return bin(int(HEADER + encode(word), 2) - 3)[2:]


def weight(w):
    return sum(len(BLOCK[d]) for d in w)


def sizes():
    costs = {d: weight(d) + weight(PREFIX[d]) for d in ALPHABET}
    constant = 9 + weight("AAA") + 2 * weight(END)
    constant += sum(costs[d] * payload_code().count(d) for d in ALPHABET)
    return constant, costs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    args = parser.add_mutually_exclusive_group()
    args.add_argument("--sk", default="AASKK", help="prefix SK expression (default SKK)")
    args.add_argument("--blc", help="closed binary lambda term to translate first")
    parser.add_argument("--output", type=Path, help="write the binary index n without a newline")
    parser.add_argument("--payload", type=Path, help="write the fixed prefix SK program T")
    opt = parser.parse_args()
    try:
        b = from_blc(opt.blc) if opt.blc is not None else opt.sk
        digits = address(b)
    except ValueError as error:
        parser.error(str(error))
    if opt.output:
        opt.output.write_bytes(digits.encode("ascii"))
    if opt.payload:
        opt.payload.write_bytes(payload_code().encode("ascii"))
    print("Fixed SK nodes:", len(payload_code()))
    print("Address costs (constant and per target node):", sizes())
    print("Address digits:", len(digits))
    print("Address SHA-256 (ASCII, no newline):", hashlib.sha256(digits.encode()).hexdigest())


if __name__ == "__main__":
    main()
