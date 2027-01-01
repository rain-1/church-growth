"""What still might beat the 33-bit ladder? Reports 678–682."""
from collections import Counter
import csv
from multiprocessing import Pool
import sys

import blc
import demand517
import questions680
import quote679
import tail_flow
import word_budget33
from size678 import OUT, simplify, size652

H1 = "010001100110100000010101101101010"

# Row numbers index the frozen questions, never the subqueue after a pass.
# A transcription of the mathematical arguments, not a proof checker.
GROUPS = {
    "681-ladder": ("witness", [361]),
    "682-diagonal": ("below-two", [300,312,319,326,327,338,342,350,352,353,354,355]),
    "682-short": ("primitive", [280,284,348]),
    "682-copies": ("primitive", [11,12,13,14,25,29,30,45,46,47,83,85,90,93,286,297,
                                299,304,311,317,321,323,334]),
    "682-old": ("primitive", [51,52,53,61,72,75]),
    "682-trap": ("excluded", [6,49,54,55,56,57,59,60,62,63,64,66,69,70,76,95]),
    "682-erase": ("primitive", [108,109,170,172,173,175,176,177,184,186,207,215,217,303]),
    "682-odd": ("excluded", [279]),
    "682-earlier": ("primitive", [230,239]),
    "682-marked": ("below-two", [235]),
    "682-loop": ("excluded", [222,241]),
    "682-I": ("below-two", [10]),
    "682-more": ("primitive", [71,185,192,194,195,197,198,199,201,208,209,219,341,367]),
    "682-square": ("excluded", [193,196]),
    "682-return": ("primitive", [203,220,242,283,295,305,307,308]),
    "682-repeat": ("excluded", [191,218,224,236,255,270,272,278]),
    "682-last": ("primitive", [88,333,340,358]),
    "682-right": ("below-two", [231]),
    "682-force": ("excluded", [121,223,357]),
}


def classify(pair):
    i,r = pair
    b = r["program"]
    t = blc.parse(b)
    variants = tuple(dict.fromkeys((simplify(t), t)))

    def result(k, method, u):
        if k == "excluded" and r["strict"] == "yes":
            raise ValueError(r)
        return i,b,r["source"],k,method,blc.encode(u)

    partial = None
    for u in variants:
        for cap, mod in ((6,2), (8,6), (12,12)):
            flags = ""
            for n in range(cap,cap+mod):
                for fold in (True, False):
                    if quote679.prove(u,n,cap,mod,fold=fold,forget=True):
                        flags += "F" if fold else "P"
                        break
                else:
                    flags += "-"
            code = f"679-quote-{cap}-{flags}"
            if "-" not in flags:
                return result("primitive", code, u)
            if not partial and flags.strip("-"):
                partial = result("progression", code, u)
        if p := word_budget33.fixed_map_size(u):
            return result("below-two", "679-map-"+p, u)
        if v := questions680.prove(u):
            return result("primitive", f"680-{v[0]}-{v[1]}", u)
    for u in variants:
        for d in (0,1,2):
            for parity in (0,1):
                if demand517.search(u, parity, 3500, d, full=True):
                    return result("excluded", f"679-cycle-{d}-{parity}", u)
    return partial or result("open", "unknown", t)


def deep(t):
    for u in dict.fromkeys((simplify(t), t)):
        if tail_flow.analyze((u, tail_flow.tail_input(2)), 2, 10000, 1):
            return "flow2-2-1", blc.encode(u)


def finish(auto, previous):
    groups = {}
    for method, (k, ids) in GROUPS.items():
        for i in ids:
            if i in groups:
                raise ValueError(i)
            groups[i] = method, k
    for i,b,s,k,method,rep in auto:
        if i in groups:
            if k not in ("open","progression") or previous.get(i) != b:
                raise ValueError((i,s,k))
            method,k = groups.pop(i)
            rep = blc.encode(simplify(blc.parse(b)))
        if k == "open":
            extra = deep(blc.parse(b))
            if extra:
                method, rep = extra
                k = "excluded"
        if (k == "witness") != (b == H1):
            raise ValueError(i)
        yield i,b,s,k,method,rep
    if groups:
        raise ValueError(groups)


def main(workers):
    with (OUT/"pending.csv").open() as f, Pool(workers, maxtasksperchild=15) as pool:
        auto = list(pool.imap(classify, enumerate(csv.DictReader(f),1)))
    header = "row,program,source,result,method,representative"
    size652.write(OUT,"automatic",header,auto)
    print(Counter(r[3] for r in auto))
    with (OUT/"manual.csv").open() as f:
        previous = {int(r["row"]):r["program"] for r in csv.DictReader(f)}
    final = list(finish(auto,previous))
    size652.write(OUT,"comparison",header,final)
    rivals = [r for r in final if r[3] in ("open","progression")]
    size652.write(OUT,"rivals",header,rivals)
    print(Counter(r[3] for r in final))
    print("Rivals",*(r[0] for r in rivals))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 4)
