"""Numerical tail masks, with an explicit unknown class. See note 275."""
import csv
from collections import Counter

import blc
import dag38
import exchange29
import feedback_ladder
import partial_probe
import rank
import residue42
from partial29 import OUT, SPECIAL, display, records, simplify, symbolic_mask


ABSENT26 = {
    "(λm.m(λa.a(λbc.b))(λa.m))",
    "(λm.m(λab.a(λc.b))(λa.a))",
    "(λm.m(λab.a(ba))m)",
    "(λm.m(λab.aba)m)",
    "(λm.m(λa.a(λbcd.b))m)",
    "(λm.mm)(λma.m(am))",
    "(λm.mm)(λma.mam)",
}


def theorem(t):
    """Finite dispatch for the extra tail results of notes 275–281."""
    for k, bits in enumerate((exchange29.P, exchange29.Q)):
        if t == blc.parse(bits):
            s = "".join(str(int(exchange29.numerical(n)[k])) for n in range(24, 36))
            return 24, period(s), "exchange"
    if feedback_ladder.recognize(t, partial=True):
        return 1, "1", "feedback"
    if display(t) in ABSENT26:
        return 3, "0", "small"
    for i, body in enumerate(rank.PAIRS):
        if t == ((((0, ((body,),)), 0), 0),):
            return 2, "0" if i in (0, 3) else "1", "six"
        if t == (((0, ((0, (body,)),)), 0),):
            return 2, "10" if i == 0 else "0", "six"
    for g in dict.fromkeys((t, simplify(t))):
        if partial_probe.wrong_word(g):
            return 2, "0", "wrong-word"
        if partial_probe.superpower(g):
            return 2, "0", "superpower"
        tag = SPECIAL.get(display(g))
        if tag in ("nested-list", "probe", "head"):
            return 2, "0", tag


def period(s):
    """Shortest repeating word with position zero always residue zero."""
    return next(s[:d] for d in range(1, len(s)+1)
                if s[:d] * (len(s)//d) == s)


def dag_mask(t, cap, mod, mode):
    bits = ["?"] * mod
    for n in range(cap, cap + mod):
        v = dag38.classify(t, n, cap, mod, 1000, mode)
        if v == "?":
            return
        bits[n % mod] = "1" if v == "+" else "0"
    return period("".join(bits))


def mask(t):
    """Return a sufficient cutoff, numerical mask, method for a known total term."""
    for g in dict.fromkeys((t, simplify(t))):
        s = symbolic_mask(g)
        if "?" not in s:
            return 8, period(s), "symbolic"
        for cap, mod in ((6, 2), (8, 6), (12, 12), (24, 12)):
            for mode in range(7):
                s = dag_mask(g, cap, mod, mode)
                if s:
                    return cap, s, f"dag-{mod}-{mode}"
        bits = []
        for n in range(12, 24):
            answer = residue42.check(g, n)
            if answer is None:
                break
            bits.append("1" if answer == "numeral" else "0")
        else:
            return 12, period("".join(bits)), "residue"
    return theorem(t) or (None, "?", "unknown")


def census():
    counts = Counter()
    details = []
    for row in records():
        p = row["program"]
        if row["domain"] == "finite":
            key = "finite-normalization"
        elif row["eventually"] == "yes":
            key = "cofinite"
        else:
            t = blc.parse(p)
            cutoff, s, method = mask(t)
            key = {"?": "open", "0": "finite-numerical", "1": "cofinite"}.get(s, "mixed")
            if s == "1" and row["eventually"] == "no":
                raise ValueError(("conflicting results", p))
            if s != "0":
                details.append((p, cutoff, s, method, display(t)))
        counts[len(p), key] += 1
    OUT.mkdir(exist_ok=True)
    names = ("finite-normalization", "finite-numerical", "cofinite", "mixed", "open")
    with (OUT / "tails.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(("bits",) + names)
        for i in range(4, 30):
            w.writerow([i] + [counts[i,k] for k in names])
        totals = [sum(counts[i,k] for i in range(4, 30)) for k in names]
        w.writerow(["all"] + totals)
        print(dict(zip(names, totals)))
    with (OUT / "masks.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(("program", "from", "mask", "method", "term"))
        w.writerows(details)
    print(Counter(s for _, _, s, _, _ in details))


if __name__ == "__main__":
    census()
