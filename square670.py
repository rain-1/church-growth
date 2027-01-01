"""Replay the remaining comparisons against F_(omega^2), reports 667–670.

The numbered lemmas are handwritten proofs for exact sources. No rule
infers an outcome from an unsuccessful search or from a sample evaluation.
"""
import csv
from collections import Counter
import hashlib
from pathlib import Path

import blc
import contracts667
from partial29 import display
from tier35 import simplify

BASE = Path("results/size666/remaining.csv")
DIGEST = "48c29bf877788db7ab656fbb0e6e716c80f97c663900156f67778f9b42e182cc"
OUT = Path("results/size670")

# 668 and 669. IDs count only the 'open' sources at this length.
NOTES = [
    (31, "primitive", "668", "1 2 3 4 6 8 9 10 11 21 56 60 76 86 87 89 92 93 94 95 96 100 101 102 104 108 109 110 112"),
    (31, "below-square", "668", "114"),
    (31, "excluded", "668", "75 79 80 81 82 83 84 85 103 106 113"),
    (32, "primitive", "669", "4 12 13 14 15 16 17 20 21 22 23 28 31 32 33 34 44 45 56 57 58 59 60 61 62 68 69 70 82 102 103 104 105 106 110 116 118 119 121 122 125 128 129 130 131 134 135 136 146 159 160 161 167 168 183 184 190"),
    (32, "excluded", "669", "30 111 113 143 145"),
    (32, "excluded", "669b", "218 219 224 228 229 230 231 232 233 234 235 236 237 238 239 240 241 242 243 244 246 255 258 259 261 262 267 271 272 278 279 289 290 292 293 295 296 301 302"),
    (32, "below-square", "669b", "226 253 260 297"),
    (32, "primitive", "669b", "220 221 222 247 249 250 251 252 254 256 257 263 264 265 266 268 269 270 274 275 276 277 280 281 286 287 288 291 294 298 299 305 306 307 308 310 311 312 313"),
]


def notes():
    out = {}
    for n, result, note, ids in NOTES:
        for i in map(int, ids.split()):
            if (n, i) in out:
                raise ValueError((n, i))
            out[n, i] = result, note
    return out


def rows(path=BASE):
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("the numbered arguments require the original 666 ledger")
    indices = Counter()
    seen = set()
    with path.open() as f:
        for r in csv.DictReader(f):
            b = r["program"]
            if b in seen or r["status"] not in ("open", "below-square"):
                raise ValueError(b)
            seen.add(b)
            if r["status"] == "open":
                t = blc.parse(b)
                g = simplify(t)
                n = len(b)
                indices[n] += 1
                if display(g) != r["reduct"] or blc.encode(t) != b:
                    raise ValueError(b)
                yield n, indices[n], b, t, g, r["archived_domain"]
    if indices != {31: 114, 32: 313} or len(seen) != 505:
        raise ValueError(indices)


def audit():
    claims = notes()
    out = []
    for n, i, b, t, g, domain in rows():
        key = n, i
        rule = contracts667.rule(g)
        if rule:
            result = "excluded" if rule == "collision" else "primitive"
            note = "669a" if rule == "stack-reset" else "667"
        else:
            result, note = claims.pop(key)
            rule = "handwritten"
        if result == "excluded" and domain != "open":
            raise ValueError((key, domain))
        out.append((n, i, b, display(t), display(g), domain, result, rule, note))
    if claims:
        raise ValueError(claims)
    return out


def rivals(data):
    """Sources still to compare with the larger of P and J, notes 655 and 666."""
    with BASE.open() as f:
        words = [r["program"] for r in csv.DictReader(f) if r["status"] == "below-square"]
    coarse = {(n, i): b for n, i, b, _, _, _, result, *_ in data if result == "below-square"}
    if set(coarse) != {(31, 114), (32, 226), (32, 253), (32, 260), (32, 297)}:
        raise ValueError(coarse)
    if Counter(map(len, words)) != {31: 25, 32: 53}:
        raise ValueError(words)
    for b in words + [coarse[32, 297]]:
        yield len(b), b, display(blc.parse(b)), "657" if b in words else "669b"


def main():
    data = audit()
    OUT.mkdir(exist_ok=True)
    with (OUT / "rivals.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["bits", "program", "source", "note"])
        w.writerows(rivals(data))
    with (OUT / "ledger.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow("bits,row,program,source,reduct,archived_domain,result,method,note".split(","))
        w.writerows(data)
    for n in (31, 32):
        rows_n = [r for r in data if r[0] == n]
        print(n, dict(Counter(r[6] for r in rows_n)), dict(Counter(r[7] for r in rows_n)))


if __name__ == "__main__":
    main()
