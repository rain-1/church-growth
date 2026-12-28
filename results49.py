"""Report 419. Assemble one final decision per runtime feedback source."""
from collections import Counter
import json
from check_feedback49 import read
from verify_61 import require

REFERENCES = {"delay": 415, "relay": 416, "word": 417, "race": 418, "cycle": 418,
              "table": 418, "cursor": 421}


def main():
    first = read("probe49")
    status = {}
    indices = {r["blc"]: r["row"] for r in first}

    def assign(b, outcome, report, method):
        require(b in indices and b not in status and outcome in ("below", "diverges"), b)
        status[b] = outcome, report, method

    for r in first:
        m = r["method"]
        if m != "open":
            assign(r["blc"], "below" if m == "shared" else "diverges", 406, m)
    for r in read("feedback49"):
        if r["full"] != "open":
            assign(r["blc"], r["full"], 412, r["method"])
    for r in read("bridge49"):
        if r["family"] == "feedback49" and r["score"] != "open":
            assign(r["blc"], r["score"], 413, r["method"])
    for r in read("roots49"):
        if r["blc"] in indices:
            assign(r["blc"], "diverges", 414, "table-"+r["table"])
    require(set(indices)-set(status) ==
            {r["blc"] for r in read("open49") if r["family"] == "feedback49"}, "prior ledger")
    earlier = {r["blc"]: r["full"] for r in read("transfer49")}
    earlier.update({r["blc"]: "diverge" for r in read("roots49")})
    methods = Counter()
    seen = set()
    for r in read("port49"):
        b = r["blc"]
        require(b not in seen and len(b) == int(r["sample"]), "duplicate or wrong size")
        seen.add(b)
        proof = json.loads(r["proofs"])
        require(proof and r["full"] == "diverges", "unproved")
        methods.update(proof.keys())
        require(int(r["prior_transfer"]) == int(b in earlier), "transfer key")
        if len(b) == 49:
            require(earlier.setdefault(b, "diverge") == "diverge", "contradiction")
        if r["probe"] != "-":
            require(indices[b] == r["probe"] and len(proof) == 1, "probe IDs")
            m = next(iter(proof))
            assign(b, r["full"], REFERENCES[m], m)
    require(len(seen) == 325 and sum(methods.values()) == 325, "transfer count")
    require(Counter(earlier.values()) == {"diverge": 190, "halt": 4}, "combined")
    require(len(status) == len(first) == 326 and
            Counter(t[0] for t in status.values()) == {"below": 33, "diverges": 293}, "final")
    print("row", "blc", "full", "report", "method", "exact_bits_if_shared", sep="\t")
    for r in first:
        b = r["blc"]
        print(indices[b], b, *status[b], r["exact_bits_if_shared"], sep="\t")


if __name__ == "__main__":
    main()
