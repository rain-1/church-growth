"""Report 583. Count the unused argument pairs, then run a program on n.

The compiler only emits binary strings, not the addressed Church numeral.
The address is valid on an entire progression from its first term.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from typing import NamedTuple

import blc
import fold552
import tree570 as tr

lc = tr.lc
app, lam, nf, c = lc.app, lc.lam, lc.nf, lc.church
K, S, D, I, Z = tr.K, tr.S, tr.D, tr.I, tr.Z
BASE = blc.parse(fold552.BITS)
SOURCE = lam(1, app(BASE[0], 0, 0))

# succ t, halving via pair rotation, bit length plus one via bounded recursion.
SUCC = lam(3, (1, app(2, 1, 0)))
ROTATE = lam(3, app(2, 0, (SUCC, 1)))
HALF = lam(1, app(0, ROTATE, K, Z, Z))
LOG_STEP = lam(2, app(0, (K, (SUCC, (1, (HALF, 0)))), c(1)))
DECODE = lam(1, app(0, LOG_STEP, (K, c(1)), 0))

# R r u t a b = b (K K) (lambda x.x x u (succ t)) (u I t) r
# Keep the dormant copy of R in beta-normal form.
AGAIN = lam(1, app(0, 0, 4, lam(2, (1, app(5, 1, 0)))))
R = lam(5, app(0, (K,), AGAIN, app(3, I, 2), 4))


def freeze(t, depth=0):
    """Guard each redex of the original closed t with a fresh variable i."""
    if type(t) is int or type(t) is str:
        return t
    if len(t) == 1:
        return (freeze(t[0], depth+1),)
    f, a = t
    g = freeze(f, depth)
    if (type(f) is tuple and len(f) == 1) or f in ("K", "S"):
        g = depth, g
    return g, freeze(a, depth)


# Drop d identity blocks, counting 5 bits on the first counter and 6 on
# the second. The second counter then holds m >> (6*d).
PAIR = lam(3, app(0, 2, 1))
FLIP = lam(3, app(2, 0, 1))
FIVE_ROT = lam(6, app(5, 3, 2, 1, 0, (SUCC, 4)))
FIFTH = lam(1, app(0, FIVE_ROT, lam(5, 4), Z, Z, Z, Z, Z))


def times(f, t, count):
    for _ in range(count):
        t = f, t
    return t


def test_suffix():
    """Church boolean for the five low digits 11100 (least significant last)."""
    yes = K
    for i, bit in reversed(list(enumerate(fold552.IDENTITY[::-1]))):
        even = app(times(HALF, 0, i), FLIP, K)
        yes = app(even, yes, Z) if bit == "0" else app(even, Z, yes)
    return (yes,)


MATCH = test_suffix()
STEP = lam(1, (0, lam(2, app((MATCH, 1),
                             app(PAIR, times(HALF, 1, 5), times(HALF, 0, 6)),
                             app(PAIR, 1, 0)))))
STRIP = lam(1, app(0, STEP, app(PAIR, 0, 0), Z))
INDEX = lam(1, (FIFTH, (STRIP, times(SUCC, 0, 2))))


def delayed(target, indexed=False):
    """Normal form u satisfying u I C_k = target (readout C_k)."""
    arg = DECODE, 0
    if indexed:
        arg = INDEX, arg
    return lam(1, freeze(lam(1, (target, arg))))


def as_sk(t, depth=0):
    """Allow literal closed S and K as well as de Bruijn syntax."""
    if type(t) is str:
        return t
    if type(t) is int:
        return str(depth-1-t)
    if len(t) == 1:
        return tr.sk.abstract(str(depth), as_sk(t[0], depth+1))
    return as_sk(t[0], depth), as_sk(t[1], depth)


def parse_sk(word):
    tr.sk.validate(word)
    stack = []
    for bit in reversed(word):
        stack.append((stack.pop(), stack.pop()) if bit == "A" else bit)
    return stack[0]


def code(target, mode):
    """A closed SK tree for the leaf at index n+2."""
    delta = tr.sk.lam("x", ("x", "x"))
    if mode == "constant":
        r = tr.sk.lam("rab", app("b", ("K", "K"), delta, target, "r"))
        state = delta, r
    elif mode in ("native", "indexed"):
        u = as_sk(delayed(target, mode == "indexed"))
        state = app(delta, as_sk(R), u, as_sk(Z))
    else:
        raise ValueError("unknown mode")
    return "K", ("K", state)


def suffix(word, mode):
    tree = code(parse_sk(word), mode)
    value = tr.HEADER + tr.digits(tr.sk.emit(tree))
    assert value.endswith("00") and not value.endswith(fold552.IDENTITY)
    return value + (fold552.IDENTITY * len(value) if mode == "indexed" else "")


class Progression(NamedTuple):
    first: int
    step: int

    def address(self, i):
        if i < 0:
            raise ValueError("index must be nonnegative")
        return self.first + i * self.step


def progression(word, mode="indexed"):
    path = suffix(word, mode)
    unit = 1 << len(path)
    low = int(path, 2)
    high = ((1-low) * pow(unit, -1, 5)) % 5
    return Progression(high * unit + low - 2, 5 * unit)


def strip(m):
    """Integer reference for STRIP. The Church source performs both shifts."""
    bits = bin(m)[2:]
    end = len(bits)
    while end >= 5 and bits[end-5:end] == fold552.IDENTITY:
        end -= 5
    return m >> (6*((len(bits)-end)//5))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--sk", default="AASKK")
    source.add_argument("--blc")
    parser.add_argument("--mode", choices=["constant", "native", "indexed"],
                        default="indexed")
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--output", type=Path, help="write binary n, no newline")
    opts = parser.parse_args()
    try:
        word = opts.sk if opts.blc is None else tr.sk.from_blc(opts.blc)
        prog = progression(word, opts.mode)
        n = prog.address(opts.index)
    except ValueError as e:
        parser.error(str(e))
    d = prog.step.bit_length()-3
    assert n % 10 == 4 and n >= 14 and prog.step == 5 << d
    if opts.mode == "indexed":
        assert strip(n+2)//5 == opts.index
    bits = bin(n)[2:]
    print("Source", len(lc.blc(SOURCE)), lc.blc(SOURCE))
    print("Mode", opts.mode, "step 5 * 2^", d, "address digits", len(bits))
    print("SHA-256", sha256(bits.encode("ascii")).hexdigest())
    if opts.output:
        opts.output.write_bytes(bits.encode("ascii"))


if __name__ == "__main__":
    main()
