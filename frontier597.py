"""Reprice the note 488 growth queue without overwriting historical ledgers.

Every solver is evaluated independently. A computable ceiling alone does
not license a comparison against D. See reports/597-frontier.md.
"""
import argparse
from collections import Counter
import csv
import io
from pathlib import Path

import blc
from blocks_bound import named
import census37
import factory515
import fix594
import iterate595
import pair596
from partial29 import display
import polynomial_round
import raised490
import ranges
import records482
import residue509
import round507
import round514
import round521
import self593
import wheel598

BASE = Path(__file__).parent / "results"
DEST = BASE / "round597"
RULES = round507.RULES | round514.RULES | round521.RULES
SWAPPED = named(r"\x.x (\a\b.b x a)")
DIAGONAL = named("D")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def ledger(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def audit():
    # The first screens and the earlier semantic labels are archive inputs.
    old = BASE / "partial37"
    whole = ledger(old / "frontier.csv")
    for size in (35, 36, 37):
        raw = census37.verify(size)
        require([r["program"] for r in raw] ==
                [r["program"] for r in whole if int(r["bits"]) == size], size)
    require([r for r in whole if r["bound"] == "?"] == ledger(old / "open.csv"),
            "before 482")
    for stage, module in (("round482", records482), ("round488", polynomial_round)):
        tables = module.replay()
        for k in ("open", "summary", "total"):
            saved = ledger(BASE / stage / (k + ".csv"))
            require([{a: str(v) for a, v in r.items()} for r in tables[k]] == saved,
                    (stage, k))
    return tables["open"]


def grade(proofs):
    """Methods whose proofs give strictly more than a computable bound."""
    low = [k for k in ("phase", "demand", "flow", "lazy", "survive") if proofs[k]]
    if proofs["force"] and "bound" not in proofs["force"]:
        low.append("force")
    if proofs["alternate"] in ("cycle", "lift", "probe"):
        low.append("alternate")
    if proofs["capture"] and "A" not in proofs["capture"]:
        low.append("capture")
    return low


def coupled(t):
    # Report 305 gives failure from the third update at every n>=4.
    return t in (
        (((0, SWAPPED), (1,)),),              # one discarded update
        ((0, ((0, SWAPPED), 0)),),            # under a positive power
        (((0, (0, SWAPPED)), 0),),            # n squared updates
        ((((0, 0), SWAPPED), 0),),            # n to the n updates
    )


def profile35(t, r):
    # Every row is checked against its source. Empty string denotes no hits.
    if r in iterate595.BODIES and iterate595.source(r) == t:
        hits = [(n, iterate595.verdict(r, n)) for n in range(2)]
        return 595, " ".join(f"{n}={k}" for n, k in hits if type(k) == int)
    if r in fix594.BODIES and fix594.source(r) == t:
        return 594, "0=0" if r == 5467567 else ""
    if self593.decide(t) == "diverge" and self593.decide(t, False) in ("diverge", "I"):
        return 593, ""
    raise ValueError(r)


def solve(row):
    n, r, bits = int(row["bits"]), int(row["rank"]), row["program"]
    require(ranges.program(n, r) == bits, (n, r))
    t = blc.parse(bits)
    require(row["term"] == display(t), (n, r, "term"))
    proofs = {k: method(t) or "" for k, method in RULES.items()}
    if proofs["phase"]:
        require(residue509.check(t, proofs["phase"]), (n, r, "phase"))
    low = grade(proofs)
    raw = any(proofs.values())
    extra = {}
    if factory515.prove(t, data_only=True):
        extra["words"] = "data"
    if ans := self593.growth(t):
        extra["parities"] = "/".join(ans)
    if coupled(t):
        extra["coupled"] = "305"
    if ans := iterate595.prove(t):
        extra["diagonal"] = ans
    if t[0] == DIAGONAL:
        try:
            states = fix594.search(t[1], 3000)
        except ValueError:
            states = None  # outside the nonerasing grammar
        if states:
            extra["cycle594"] = states
    note, scores = "", ""
    if n == 35:
        note, scores = profile35(t, r)
    if low or extra or note:
        bound = "below-L"
    elif t in (wheel598.P, wheel598.Q):
        bound, note = "below-L", 598
    elif pair596.clock(t):
        require(t == pair596.SOURCE and not row["exclusion"], bits)
        bound, note = "between-B-and-D", 596
    elif raised490.recognize(t):
        require(t == named(r"\m.m (\x.x (x (\a\b.b a x))) m"), bits)
        bound, note = "between-D-and-Clock", 490
    else:
        bound = "computable" if raw else "?"
    result = {k: row[k] for k in ("bits", "rank", "program", "term")}
    return dict(result, bound=bound, note=note, scores35=scores,
                older16=int(raw), quantitative=" ".join(low),
                **{k: extra.get(k, "") for k in
                   ("words", "parities", "coupled", "diagonal", "cycle594")}, **proofs)


def publish(name, rows, write):
    path = DEST / (name + ".csv")
    data = io.StringIO()
    out = csv.DictWriter(data, fieldnames=list(rows[0]), lineterminator="\n")
    out.writeheader()
    out.writerows(rows)
    if write:
        DEST.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data.getvalue().encode())
    else:
        require(path.read_bytes() == data.getvalue().encode(), path)


def main(write=False):
    old = audit()
    require(len({r["program"] for r in old}) == len(old) == 699, "size or duplication")
    proofs = []
    summary = []
    for n in (35, 36, 37):
        rows = [solve(r) for r in old if int(r["bits"]) == n]
        proofs.extend(rows)
        counts = Counter(r["bound"] for r in rows)
        if n == 35:
            require(counts == {"below-L": 21}, counts)
        summary.append(dict(bits=n, entering=len(rows),
                            older16=sum(r["older16"] for r in rows),
                            upgraded=sum(bool(r["quantitative"]) for r in rows),
                            below_L=counts["below-L"],
                            above_B=counts["between-B-and-D"],
                            above_D=counts["between-D-and-Clock"],
                            computable_only=counts["computable"],
                            unknown=counts["?"],
                            open_comparisons=counts["computable"]+counts["?"]))
        print(summary[-1], flush=True)
    publish("summary", summary, write)
    publish("matrix", proofs, write)
    publish("open", [r for r in proofs if r["bound"] in ("computable", "?")], write)
    grades = {r["program"]: r["bound"] for r in proofs}
    total36 = []
    for r in ledger(BASE / "round488" / "total.csv"):
        if r["bits"] == "36":
            bound = "wide" if r["bound"] == "wide" else grades[r["program"]]
            if bound != "below-L":
                total36.append({**{k: r[k] for k in ("bits", "rank", "program", "term")},
                                "bound": bound})
    publish("total36", total36, write)
    publish("profiles35", [{k: r[k] for k in
            ("rank", "program", "term", "note", "scores35")} for r in proofs
            if r["bits"] == "35"], write)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("replay needs assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    main(parser.parse_args().write)
