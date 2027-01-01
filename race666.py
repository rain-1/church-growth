"""Replay the 30-bit championship and measure transfer to the next queues."""
import csv
import gzip
from collections import Counter
from pathlib import Path

import blc
import first661
import second662
import seed663
import knots664
import words665
import size652
import race657
from partial29 import display

OUT = Path("results/size666")


def read(name):
    with (size652.OUT / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


def replay():
    prior = read("race32")
    case = {r["program"]: (i, r) for i, r in enumerate(prior, 1)
            if len(r["program"]) == 30}
    assert len(case) == 62 and max(i for i, r in case.values()) == 62
    with (size652.DATA / "laws.csv").open() as f:
        laws = {r["law"] for r in csv.DictReader(f)}
    seen, groups, output = set(), Counter(), []
    with gzip.open(size652.DATA / "programs.csv.gz", "rt") as f:
        for r in csv.DictReader(f):
            b, dom = r["program"], r["domain"]
            if len(b) != 30:
                continue
            t = blc.parse(b)
            assert b not in seen and blc.encode(t) == b
            seen.add(b)
            if r["law"]:
                assert r["law"] in laws and dom in ("total", "cofinite")
                groups["law"] += 1
                continue
            if dom == "finite":
                groups["finite"] += 1
                continue
            assert dom in ("open", "cofinite", "total")
            k, method, u = size652.classify(b)
            groups[k] += 1
            if k == "primitive":
                continue
            if k == "omega-twice":
                assert t == u and method.startswith("words/")
                i = groups[k]
                status = k
                answer, report, rule = words665.classify(t), 665, words665.rule(t)
                queue = "words"
            else:
                assert k == "open"
                i, entry = case.pop(b)
                queue = "race"
                status, tag, v = race657.classify(t, set())
                assert (status, tag, blc.encode(v), dom, display(u)) == tuple(
                    entry[q] for q in ("status", "rule", "proof_term",
                                       "archived_domain", "simplified_display"))
                if status == "excluded":
                    answer, report, rule = "excluded", 657, tag
                elif first661.rule(t):
                    answer, report, rule = first661.classify(t), 661, first661.rule(t)
                elif second662.rule(t):
                    answer, report, rule = second662.classify(t), 662, second662.rule(t)
                elif seed663.classify(t):
                    answer, report, rule = seed663.classify(t), 663, "seeded"
                else:
                    answer, report, rule = knots664.classify(t), 664, "self-application"
            assert answer in ("excluded", "primitive", "below-I", "crossing"), b
            assert answer != "excluded" or dom == "open"
            assert status != "below-square" or answer != "excluded"
            output.append((queue, i, b, display(t), display(u), dom, status,
                           answer, report, rule))
    assert not case and len(seen) == blc.count("bits", 30)
    assert groups == dict(finite=1001, law=288089, primitive=4648,
                          open=62, **{"omega-twice": 40})
    print("Exact 30:", len(seen), dict(groups))
    for k in ("open", "below-square", "omega-twice", "excluded"):
        print(k, dict(Counter(r[7] for r in output if r[6] == k)))
    print("All 102:", dict(Counter(r[7] for r in output)))
    output.sort(key=lambda r: r[:2])
    return output


def transfer():
    """Earlier below-square judgments may still be rivals to J."""
    out = []
    for r in read("race32"):
        b, prior = r["program"], r["status"]
        if len(b) <= 30 or prior not in ("open", "below-square"):
            continue
        t = blc.parse(b)
        for report, prover in ((661, first661), (662, second662),
                               (663, seed663), (665, words665)):
            if (a := prover.classify(t)):
                assert a != "excluded" or (r["archived_domain"] == "open" and prior == "open")
                out.append((b, prior, a, report, display(t)))
                break
    for n in (31, 32):
        rows = [r for r in out if len(r[0]) == n]
        print(n, "transfer", len(rows), dict(Counter((s, a) for _, s, a, *_ in rows)))
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    knots664.check()
    ledger, hits = replay(), transfer()
    OUT.mkdir(exist_ok=True)
    size652.write(OUT, "ledger",
                  "queue,row,program,source,reduct,archived_domain,prior,result,report,rule", ledger)
    size652.write(OUT, "transfer", "program,prior,result,report,source", hits)
    resolved = {r[0] for r in hits}
    queue = [(r["program"], r["status"], r["archived_domain"], r["simplified_display"])
             for r in read("race32") if len(r["program"]) > 30
             and r["status"] in ("open", "below-square") and r["program"] not in resolved]
    print("Remaining", dict(Counter((len(b), s) for b, s, *_ in queue)))
    size652.write(OUT, "remaining", "program,status,archived_domain,reduct", queue)
