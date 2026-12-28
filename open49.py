"""Join the recorded 49-bit passes. Emit the two open rosters. Report 414."""
from collections import Counter

from check_feedback49 import read
from eager49 import TABLES, compile_table, prefix
from roots49 import TABLES as ROOTS
from verify_61 import require, step


def finish():
    first = read("probe49")
    statuses = {"feedback49": {r["blc"]: {"open": "open", "shared": "below"}.get(
        r["method"], "diverges") for r in first},
        "wrapper49": {r["blc"]: r["full"] for r in read("wrapper49")}}
    probe = {r["blc"]: r["row"] for r in first}
    for r in read("feedback49"):
        b = r["blc"]
        require(statuses["feedback49"][b] == "open", "feedback overwrite")
        statuses["feedback49"][b] = r["full"]
    waiting = {(s, b) for s, d in statuses.items() for b, v in d.items() if v == "open"}
    for r in read("bridge49"):
        s, b = r["family"], r["blc"]
        waiting.remove((s, b))
        statuses[s][b] = r["score"]
    require(not waiting, "missing comparisons")
    tables = {"410": TABLES, "414": ROOTS}
    additions = {r["blc"]: r["full"] for r in read("transfer49")}
    require(len(additions) == 89, "initial transfer")
    for r in read("roots49"):
        b, path = r["blc"], r["prefix"].strip("-")
        t, start = prefix(b)
        start = start.strip("-")
        require(path.startswith(start) and len(path) <= len(start)+8, "prefix")
        for op in path[len(start):]:
            require(op == "h", "extra step")
            t = step(t)
        i = int(r["table"])
        require(i >= 1 and compile_table(tables[r["report"]][i-1])(t), "root table")
        require(b not in additions, "duplicate transfer")
        additions[b] = "diverge"
        for d in statuses.values():
            if b in d:
                require(d[b] == "open", "already answered")
                d[b] = "diverges"
    require(Counter(additions.values()) == {"diverge": 117, "halt": 4}, "transfer")
    require(Counter(statuses["feedback49"].values()) ==
            {"below": 33, "diverges": 270, "open": 23}, "feedback")
    # Only the 10,093 residuals after the two initial passes are stored.
    require(Counter(statuses["wrapper49"].values()) ==
            {"below": 230042-223281, "diverges": 224840-221659,
             "reference": 1, "open": 150}, "wrapper")
    seen = {}
    print("family", "blc", "probe", sep="\t")
    for s, d in statuses.items():
        for b, v in sorted(d.items()):
            require(seen.setdefault(b, v) == v, "overlap")
            if v == "open":
                require(b not in additions, "open but proved")
                print(s, b, probe.get(b, "-"), sep="\t")


if __name__ == "__main__":
    finish()
