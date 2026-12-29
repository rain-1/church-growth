"""Audit the new head ledger and print the unresolved wrapper sources."""
import csv
from collections import Counter
from pathlib import Path
import sys

from check_feedback49 import read
from copies49 import prove as copies
from padding49 import prove as padding
from round49 import programs
from tick_census import contexts, normalize
from verify_61 import encode, parse, require, closed


def replay(b, name, witness):
    import optional_returns as opt
    import blc
    if name in ("padding", "copies"):
        method = padding if name == "padding" else copies
        return method(b) == witness
    d, tags, calls, empty = witness
    p = programs(blc.parse(b))[name]
    v = opt.analyze(p, d, True, 2600)
    return bool(v and (v["tags"], v["calls"], v["empty"]) == (tags, calls, empty))


def pretty(t, env="x", context=0):
    if type(t) == int:
        return env[-t]
    if len(t) == 1:
        names = ""
        while type(t) == tuple and len(t) == 1:
            names += "abcdefghijklmnopqrstuvw"[len(env)-1+len(names)]
            t = t[0]
        text = "λ"+names+"."+pretty(t, env+names)
        return "("+text+")" if context else text
    text = pretty(t[0], env, 1)+" "+pretty(t[1], env, 2)
    return "("+text+")" if context == 2 else text


def check(lamb):
    sys.path.insert(0, str(lamb))
    import blc
    import optional_returns as opt
    from heads49 import job
    panel = {}
    for n in range(45, 51):
        with (lamb/f"results/halting/remaining{n}.csv").open() as stream:
            for r in csv.DictReader(stream):
                panel[r["input"]] = r
    head = set()
    for r in read("heads49"):
        b = r["blc"]
        require(b not in head and panel[b]["head"] == "unknown"
                and panel[b]["full"] != "halt", "scope")
        require(replay(b, r["method"], tuple(map(int, r["witness"].split(",")))), "replay")
        head.add(b)
    require(len(head) == 259, "head proofs")
    probes = read("probe49")
    require(all(probes[j-1]["blc"] in head for j in (114, 177, 261, 290)), "four probes")
    print("supplementary head checks", file=sys.stderr)
    wrappers = read("round49")
    for j, c, d in [(94, "block", 3), (96, "lift", 6), (97, "block", 3), (114, "split", 4)]:
        b = wrappers[j-1]["blc"]
        require(opt.analyze(programs(blc.parse(b))[c], d, True, 15000), "head return")
    from tempfile import TemporaryDirectory
    import lazy_flow
    from round49 import build
    with TemporaryDirectory() as tmp:
        exe = build(lamb, Path(tmp))
        require(lazy_flow.batch((exe, "head", [26], 200000, [wrappers[87]["blc"]])),
                "head 88")
    old = set()
    normal = set()
    for stem in ("transfer49", "roots49", "port49"):
        for r in read(stem):
            if len(r["blc"]) == 49:
                old.add(r["blc"])
                if r.get("full") == "halt":
                    normal.add(r["blc"])
    archive = {b for b, r in panel.items() if len(b) == 49 and r["full"] == "unknown"}
    current = {r["blc"] for r in wrappers if r["full"] != "open"}
    normal.update(r["blc"] for r in wrappers if r["full"] == "below")
    require(not old & current and not normal & head, "overlap")
    require(len(archive) == 2341 and len(old) == 194 and len(current) == 80, "panels")
    require(len(current & archive) == 38 and len((head & archive)-old-current) == 38,
            "increment")
    require(len(normal & archive) == 5, "normalizers")
    require(len((old | current | head) & archive) == 270, "combined")
    require(Counter(r["full"] for r in wrappers) == {"below": 2, "diverges": 78, "open": 70},
            "totals")
    tested = 0
    for n in range(4, 18):
        for t in contexts(n, 0, 0):
            require(normalize(t) and not job((encode(t), str(lamb))), "head control")
            tested += 1
    print("verified", len(head), "head proofs and", tested, "controls", file=sys.stderr)
    print("row", "blc", "uses_x", "archived_head", "body", sep="\t")
    for r in wrappers:
        if r["full"] == "open":
            b = r["blc"]
            require(b in archive and b not in head, "open roster")
            body = parse(b)[1][0][1][1]
            print(r["row"], b, int(not closed(body)), panel[b]["head"], pretty(body), sep="\t")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
