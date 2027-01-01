"""Source and forward reduct portfolio for report 678."""
import csv
from collections import Counter
from multiprocessing import Pool
import sys

import blc
import dag38
import early656
import first661
import second662
import seed663
import tail_flow
import word_budget33
import words674
import contracts667
from partial29 import display
from size678 import OUT, size652, simplify


def classify(t):
    variants = tuple(dict.fromkeys((simplify(t), t)))
    for u in variants:
        if v := word_budget33.bounded_size(u):
            return "below-two", "bounded-" + v, u
        if j := words674.rule(u):
            return "primitive", f"orbit-{j}", u
        for p in (early656, first661, second662, seed663):
            if k := p.classify(u):
                return ("primitive" if p is early656 and k == "passive" else k), p.__name__, u
        if v := contracts667.ranked(u):
            return "excluded" if v == "collision" else "primitive", v, u
        if contracts667.exposed(u):
            return "excluded", "collision", u
        if blc.encode(u) in ("000101100001100000010110110111010",):
            return "excluded", "moving-reset", u
    for u in variants:
        if p := tail_flow.find((u, tail_flow.tail_input(3)), 1, 1000):
            return "excluded", f"flow3-{p['k']}-{p['mode']}", u
        for i in (6, 7):
            if dag38.classify(u, i, 6, 2, 2000, 8) == "div":
                return "excluded", f"div-{i}", u
        if contracts667.reset_stack(u) or contracts667.prove(u):
            return "primitive", "contract", u
    for u in variants:
        if p := tail_flow.find((u, tail_flow.tail_input(5)), 3, 2500):
            return "excluded", f"flow5-{p['k']}-{p['mode']}", u
        if contracts667.prove(u, 4, 125000):
            return "primitive", "contract4", u
    return "open", "unknown", variants[0]


def decide(r):
    b = r["program"]
    t = blc.parse(b)
    if r["result"] == "omega-twice":
        return b, r["strict"], "below-two", r["method"], r["representative"]
    if r["result"] != "open":
        raise ValueError(r)
    result, rule, u = classify(t)
    if result == "excluded" and r["strict"] == "yes":
        raise ValueError((b,rule))
    return b, r["strict"], result, rule, blc.encode(u)


def main(workers):
    with (OUT/"frontier.csv").open() as f, Pool(workers, maxtasksperchild=100) as pool:
        rows = list(pool.imap(decide, csv.DictReader(f), 4))
    size652.write(OUT,"ledger","program,strict,result,method,representative",rows)
    pending = [(b,strict,display(blc.parse(b)),display(blc.parse(u)))
               for b,strict,k,_,u in rows if k=="open"]
    size652.write(OUT,"pending","program,strict,source,reduct",pending)
    print(Counter(r[2] for r in rows), Counter(r[3] for r in rows))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 4)
