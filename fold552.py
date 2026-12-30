"""Report 552. Compile a prefix SK tree to the 90-bit enumerator's index.

Only the binary index n is produced. Neither C_n nor its enormous fold is built.
Run test_fold552 for open beta identities and a replay on smaller inputs.
"""
import argparse
import hashlib
from functools import lru_cache
from importlib import import_module
from pathlib import Path

# Reuse the string folds, SK abstraction and binary operations of paper 02.
sk = import_module("paper.93.address")

BITS = (
    "00010101011000000001011110010111101100101100000000101111010011101000"
    "0011000011011000101010"
)
IDENTITY = "11100"
RESET = "111010100"
LIFT = "110"
PUSH_S = LIFT * 2 + "0"
LEFT_S = "1" + PUSH_S
PUSH_Z = LIFT + LEFT_S + "0"
PUSH_K = LIFT + "1" + LEFT_S + PUSH_Z + "0"
APPLICATION = "1" + PUSH_K + LEFT_S

# Inserting an open identity can tune the residue at an internal position.
HEADER = RESET[:2] + IDENTITY + RESET[2:]
BLOCK = {"A": APPLICATION[:5] + IDENTITY + APPLICATION[5:],
         "K": IDENTITY + PUSH_K, "S": PUSH_S}


def encode(word):
    return "".join(BLOCK[d] for d in word)


def action(word):
    return sk.lam("x", sk.append_bits("x", encode(word)))


# The full binary word gives m = n+2. The suffix has 2^(m-2) - m arguments.
COUNT = sk.lam("m", sk.app("m", sk.PRED,
                          sk.app((sk.PRED, (sk.PRED, "m")), sk.BIT["0"], sk.ONE)))


@lru_cache(None)
def payload_code():
    """Emit the fixed suffix eraser before using its own code as data."""
    basic = [action(d) for d in sk.ALPHABET]
    raw = sk.step("aks")
    quoted = sk.step([sk.action_word(sk.PREFIX[d]) for d in sk.ALPHABET])
    finish = sk.action_word(sk.END)
    t = sk.append_bits(sk.ZERO, HEADER + encode("AAA"))
    t = sk.app("u", raw, t)
    t = finish, sk.app("u", quoted, t)
    t = finish, sk.app("v", quoted, t)
    t = sk.app("v", raw, t)
    return sk.emit(sk.app(sk.lam("aksuvr", sk.app(COUNT, t, "K", "r")), *basic))


def address(b):
    sk.validate(b)
    word = sk.packet(payload_code(), b)
    return bin(int(HEADER + encode(word), 2) - 2)[2:]


def weight(w):
    return sum(len(BLOCK[d]) for d in w)


def sizes():
    costs = {d: weight(d) + weight(sk.PREFIX[d]) for d in sk.ALPHABET}
    constant = len(HEADER) + weight("AAA") + 2 * weight(sk.END)
    constant += sum(costs[d] * payload_code().count(d) for d in sk.ALPHABET)
    return constant, costs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    args = parser.add_mutually_exclusive_group()
    args.add_argument("--sk", default="AASKK", help="prefix SK expression (default SKK)")
    args.add_argument("--blc", help="closed binary lambda term to translate first")
    parser.add_argument("--output", type=Path, help="write the binary index n without a newline")
    opt = parser.parse_args()
    try:
        b = sk.from_blc(opt.blc) if opt.blc is not None else opt.sk
        digits = address(b)
    except ValueError as error:
        parser.error(str(error))
    print("Fixed SK nodes:", len(payload_code()))
    print("Address costs (constant and per target node):", sizes())
    print("Address digits:", len(digits))
    print("Address SHA-256 (ASCII, no newline):", hashlib.sha256(digits.encode()).hexdigest())
    if opt.output:
        opt.output.write_bytes(digits.encode("ascii"))


if __name__ == "__main__":
    main()
