"""Join the two symbolic screens on source keys. Keep the queue separate."""
import csv
import gzip
import io
from collections import Counter

import blc
import ranges
from partial29 import display
from scan683 import OUT, size678
from bands685 import PROGRAMS

# These labels name written arguments. They are not additional automated hits.
NOTES = {blc.encode(t): name for name,t in PROGRAMS.items()}
NOTES["0001011000011000000101100110110111010"] = "excluded-Cascade"


def load(name):
    with (OUT/(name+".csv")).open() as f:
        return list(csv.DictReader(f))


def write_gzip(name, header, rows):
    with gzip.GzipFile(filename=OUT/(name+".csv.gz"),mode="wb",compresslevel=6,mtime=0) as raw:
        with io.TextIOWrapper(raw,encoding="utf-8") as f:
            w = csv.writer(f,lineterminator="\n")
            w.writerow(header.split(","))
            w.writerows(rows)


def combine(n):
    counts = Counter()
    for r in load(f"methods{n}"):
        counts[r["result"]] += int(r["count"])
    ledger = load(f"ledger{n}")
    deep = load(f"deep{n}")
    expected = blc.count("bits",n-10,1)
    if sum(counts.values()) != expected or len(ledger) != counts.pop("open"):
        raise ValueError(n)
    if len({r["program"] for r in ledger}) != len(ledger):
        raise ValueError("duplicate program")
    lookup = {r["program"]:r for r in deep}
    if len(lookup) != len(deep):
        raise ValueError("duplicate refinement")
    compiled, queue, notes = [], [], []
    for r in ledger:
        b,rank = r["program"],int(r["rank"])
        if len(b)!=n or ranges.program(n,rank)!=b:
            raise ValueError((n,rank))
        k,method = r["result"],r["method"]
        if k == "open":
            d = lookup.pop(b)
            if int(d["rank"]) != rank:
                raise ValueError(rank)
            k,method = d["result"],d["method"]
        if k == "open":
            if b in NOTES:
                method = NOTES[b]
                k = "excluded" if method.startswith("excluded") else "higher"
                notes.append((n,rank,b,method))
            else:
                queue.append((rank,b,display(blc.parse(b))))
        counts[k] += 1
        compiled.append((rank,b,k,method,r["representative"]))
    if lookup or sum(counts.values()) != expected:
        raise ValueError(n)
    write_gzip(f"audit{n}","rank,program,result,method,representative",compiled)
    size678.size652.write(OUT,f"open{n}","rank,program,source",queue)
    return (n,expected,counts["primitive"],counts["omega-twice"]+counts["below-two"],
            counts["excluded"],counts["higher"],counts["open"]), notes


def main():
    summary, labels = [], []
    for n in range(35,41):
        s,notes = combine(n)
        summary.append(s)
        labels.extend(notes)
        print(*s)
    print("Total",*map(sum,zip(*(r[1:] for r in summary))))
    print("Written cases",*(r[-1] for r in labels))
    size678.size652.write(OUT,"summary","bits,sources,primitive,below_two,excluded,higher,open",summary)
    size678.size652.write(OUT,"written","bits,rank,program,note",labels)


if __name__ == "__main__":
    main()
