"""Reproduce the two championship tables of report 677 from the archived queues."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path

import blc
from blocks_bound import named
import height675
from partial29 import display
import short672
import word_budget33
import words674

BASE = Path("results/size670/rivals.csv")
DIGEST = "3b0e8970c0f7b20e6e4987f701099d6dcfeaee4b2db8faecc14cc8d26d3fd219"
OUT = Path("results/size677")
P = named(r"(\x.x (x x)) (\t\a.t a t)")
Q = short672.Q
J = named(r"\m.m (\a.a (\b\c.c b) m) m")
S = named(r"\m.m (\a.a m (\b\c.c b)) m")
RESIDUAL = {
    short672.REV: "return-square",
    named(r"\m.m K m D m"): "peel",
    named(r"(\m.m m) (\m\a.a m a I)"): "fixed-I",
    S: "shifted-J",
}


def classify(t):
    """First sufficient comparison with P on evens and J on odds."""
    if (r := word_budget33.bounded_size(t)):
        return "bounded-" + r
    if (r := words674.rule(t)):
        return "orbit-" + str(r)
    return RESIDUAL.get(t)


def rivals(path=BASE):
    # The sharper judgments include handwritten improvements indexed by row.
    if sha256(path.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("the numbered claims require the original rivals table")
    counts = Counter()
    seen = set()
    with path.open() as f:
        for row in csv.DictReader(f):
            b = row["program"]
            t = blc.parse(b)
            n = len(b)
            if (n != int(row["bits"]) or blc.encode(t) != b or display(t) != row["source"]
                    or b in seen or n not in (31, 32)):
                raise ValueError(b)
            seen.add(b)
            counts[n] += 1
            i = counts[n]
            method = classify(t)
            if not method:
                raise ValueError(b)
            if n == 31:
                note = "672"
                if (i == 25) != (t == Q):
                    raise ValueError(b)
                bound = "quadratic-row" if t == Q else "primitive"
            elif i <= 25:
                note = "673+675"
                bound = "linear-row" if i in (13, 21) else "primitive"
            elif i <= 53:
                if words674.rule(t) != i:
                    raise ValueError(b)
                note, bound = "674", "primitive"
            else:
                if t != S:
                    raise ValueError(b)
                note, bound = "676", "shifted-J"
            yield n, i, b, display(t), method, note, bound, "below-P", "below-J"
    if counts != {31: 25, 32: 54}:
        raise ValueError(counts)


def write(name, fields, data):
    with (OUT / name).open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(fields.split(","))
        w.writerows(data)


def main():
    current = list(rivals())
    older = list(height675.capped(height675.scan()))
    if len(set(r[2] for r in current + older)) != 421:
        raise ValueError("incomplete or overlapping queues")
    OUT.mkdir(exist_ok=True, parents=True)
    write("rivals.csv", "bits,row,program,source,first_rule,notes,sharp_bound,even,odd", current)
    write("earlier.csv", "bits,row,program,old_method,representative,reduct,rule,bound", older)
    print("79 first rules", dict(Counter(r[4] for r in current)))
    print("79 sharper results", dict(Counter(r[6] for r in current)))
    print("342 earlier bounds", dict(Counter((r[0], r[6]) for r in older)))
    for t in (P, Q, J, S):
        print(len(blc.encode(t)), blc.encode(t), display(t))


if __name__ == "__main__":
    main()
