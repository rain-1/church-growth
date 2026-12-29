"""Report 435. Derive a quantitative bound from a single-branch join proof."""
import csv
import gzip
import json
from functools import cache
import sys

from check_feedback49 import read
from semantic_check import develop, replay
from verify_61 import parse, require


def bound(bits, w):
    stats = replay(bits, w)
    p = w["proof"]
    require(not stats["cycles"] and p["kind"] == "join", "need acyclic join")
    t = parse(bits)
    for _ in range(w["passes"]):
        t = develop(t)

    rows = p["rows"]
    edges = {}
    count = 0

    def walk(u, env, node):
        nonlocal count
        count += 1
        if type(u) is int:
            return env[u-1]
        z = node[0]
        if len(u) == 1:
            ((a, branch),) = node[1]
            b = walk(u[0], (a,)+env, branch)
            edges[z] = set(rows[a]) | set(rows[b])
        else:
            walk(u[0], env, node[1])
            walk(u[1], env, node[2])
        return z

    walk(t, (), p["tree"])

    @cache
    def height(z):
        return 1+max((height(x) for x in edges[z]), default=0)

    maximum = max(map(height, edges))
    require(count < 1000 and maximum < 1000, "tower bound")
    return count, len(edges), maximum


def frontier():
    sources = read("segments-open49")
    require(len(sources) == 69, "roster")
    done = set()
    with gzip.open("results/semantic-deep.jsonl.gz") as proofs, \
            open("results/semantic-deep.csv") as f:
        for record in csv.DictReader(f):
            proof = json.loads(next(proofs))
            if record["panel"] == "wrapper":
                bits = record["input"]
                require([r["row"] for r in sources if r["blc"] == bits]
                        == [record["reference"]], "row identity")
                print(record["reference"], bits, bound(bits, proof), file=sys.stderr)
                done.add(bits)
        require(not proofs.read(), "extra proof")
    return [r for r in sources if r["blc"] not in done]


if __name__ == "__main__":
    rows = frontier()
    writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), delimiter="\t",
                            lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
