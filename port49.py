"""Report 419. Replay the 23 open probes and compare on the 45–50 panels."""
import csv
import json
from collections import Counter
from pathlib import Path
import sys

import cursor49
import delay49
import relay2_49
import roots49
import self49
import square49
from check_feedback49 import read
from eager49 import compile_table
from verify_61 import parse, require

TABLE = compile_table(self49.CODE)


def proofs(b):
    ans = {}
    if hit := cursor49.prove(b):
        ans["cursor"] = hit
    if hit := delay49.scan(b):
        ans["delay"] = list(hit)
    t = parse(b)
    if hit := relay2_49.prove(t):
        relay2_49.replay(t, hit)
        ans["relay"] = hit
    if hit := square49.prove(b):
        ans["word"] = hit
    if hit := self49.search(b):
        ans[hit[0]] = hit[1:]
    if hit := roots49.check(b, [TABLE]):
        ans["table"] = hit[0]
    return ans


def main(directory):
    probes = {r["blc"]: int(r["probe"]) for r in read("open49")
              if r["family"] == "feedback49"}
    old = {r["blc"] for name in ("transfer49", "roots49") for r in read(name)}
    require(len(probes) == 23 and len(old) == 121, "rosters")
    if directory:
        panels = {}
        for n in range(45, 51):
            with (directory / f"results/halting/remaining{n}.csv").open() as stream:
                panels[n] = [r["input"] for r in csv.DictReader(stream)
                             if r["full"] == "unknown"]
        require([len(v) for v in panels.values()] == [23, 101, 557, 1169, 2341, 5013],
                "panel counts")
        require(probes.keys() <= set(panels[49]) and old <= set(panels[49]), "coverage")
        panels["wrapper"] = [r["blc"] for r in read("open49") if r["family"] == "wrapper49"]
    else:
        panels = {49: sorted(probes)}
    print("sample", "blc", "probe", "full", "prior_transfer", "proofs", sep="\t")
    for n, panel in panels.items():
        stats, solved, new, matched = Counter(), set(), set(), set()
        for b in sorted(panel):
            hit = proofs(b)
            if hit:
                solved.add(b)
                stats.update(hit.keys())
                if b not in old:
                    new.add(b)
                if b in probes:
                    matched.add(probes[b])
            if hit or b in probes:
                print(n, b, probes.get(b, "-"), "diverges" if hit else "open",
                      int(b in old), json.dumps(hit, separators=(",", ":"), sort_keys=True),
                      sep="\t")
        print(n, len(panel), len(solved), len(new), stats, file=sys.stderr, flush=True)
        if n == 49:
            print("probes still open", sorted(set(probes.values())-matched), file=sys.stderr)
            require(matched == set(probes.values()), "probe answers")


if __name__ == "__main__":
    sys.setrecursionlimit(4000)
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
