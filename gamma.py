"""Strict Church programs from ordinal trees with a single node constructor.

Notes 220–222 prove the two templates on all inputs. Neither construction
needs an ordinal notation parser at runtime. The optional CSV search also
executes each program at the two boundary inputs.
"""

import argparse
import csv
from dataclasses import dataclass
import sys

import blc
from ait_replay import output
from diagonals import TreeClock
from epsilon import term
from symbolic import app, lam
from tromp_ladder import product_clock, tree
from veblen import clocks


# A tree takes a branch handler then a leaf value. The let in H is local
# to keep the de Bruijn indices of J short.
LEAF = term(r"\l\z.z")
UNIT = term(r"\l\z.l (\i.z)")
NODE = term(r"\g\l\z.l (\i.g i l z)")
H = term(r"\g\b.b ((\j\t.j (\i.i (g i) (j t))) (\g\l\z.l (\i.g i l z))) b")
W = term(r"\b\l.b (\g\z.l (\i.i (g i) z)) (\z.l (\i.z))")
READ = term(r"\g\x.x (g x) x")
DIAGONAL = ((((0, H), W), 0),)
# Inside λh n, h is variable 1 and n is variable 0.
LIFT = term(r"\h\n\p\g.h (\i\a.a p (g i) a)")[0][0]
FAMILIES = {
    "gamma": (DIAGONAL, UNIT),
    "arity": (LIFT, 1, (W,), UNIT),
}


def program(family="gamma", factors=(0,), seed=0):
    """Compile a product of nonempty trees around the indicated operator."""
    factors = tuple(factors)
    if not factors or any(tree(t) is None for t in (*factors, seed)):
        raise ValueError("expected nonempty trees on the input")
    body, *args = FAMILIES[family]
    for q in reversed(factors):
        body = q, body
    for arg in (*args, READ, seed, 0):
        body = body, arg
    return (((body,),), H) if family == "arity" else (body,)


@dataclass(frozen=True)
class Proof:
    family: str
    clock: TreeClock
    seed: TreeClock

    @property
    def bound(self):
        return "Gamma_0" if self.family == "gamma" else "small Veblen ordinal"


def recognize(t):
    """Match the entire program. Unknown shapes get no comparison."""
    for name, (step, *args) in FAMILIES.items():
        u = t
        if name == "arity":
            if not (app(u) and u[1] == H and lam(u[0])):
                continue
            u = u[0][0]
        if not (lam(u) and app(u[0]) and u[0][1] == 0 and app(u[0][0])):
            continue
        u, seed = u[0][0]
        s = tree(seed)
        if s is None:
            continue
        for arg in reversed((*args, READ)):
            if not app(u) or u[1] != arg:
                break
            u = u[0]
        else:
            q = product_clock(u, step)
            if q is not None:
                return Proof(name, q, s)


def search(leaves):
    """Vary the outer clock, keeping the terminal seed at one input leaf."""
    for name in FAMILIES:
        for size in range(1, leaves + 1):
            for factors in clocks(size):
                bits = blc.encode(program(name, factors))
                t = blc.parse(bits)
                proof = recognize(t)
                if proof is None or proof.family != name or proof.clock.leaves != size:
                    raise ValueError(f"template mismatch for {bits}")
                prefix = tuple(output(t, n, limit=5_000_000) for n in (0, 1))
                if prefix != (0, 1):
                    raise ValueError(f"unexpected boundary for {bits}")
                yield bits, proof, prefix


def write_csv(stream, leaves):
    w = csv.writer(stream, lineterminator="\n")
    w.writerow(("family", "leaves", "clock", "bits", "zero", "one", "above_row", "from_n", "blc"))
    for bits, p, prefix in search(leaves):
        w.writerow((p.family, p.clock.leaves, p.clock.index, len(bits), *prefix, p.bound, 2, bits))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=int, metavar="LEAVES", help="enumerate clocks up to LEAVES")
    parser.add_argument("terms", nargs="*", help="closed BLC programs")
    args = parser.parse_args()
    if args.csv is not None:
        if args.terms or args.csv < 1:
            parser.error("--csv expects a positive leaf limit and no terms")
        write_csv(sys.stdout, args.csv)
        return
    for bits in args.terms or [blc.encode(program(name)) for name in FAMILIES]:
        try:
            proof = recognize(blc.parse(bits))
        except ValueError as exc:
            parser.error(f"invalid BLC ({exc})")
        print(len(bits), bits)
        if proof is None:
            print("  unsupported")
        else:
            print(f"  {proof.family}, strict | index > F_{{{proof.bound}}}(n) for n >= 2")


if __name__ == "__main__":
    main()
