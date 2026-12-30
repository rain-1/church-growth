"""Delete one feature at a time on the successful cells of report 521."""
import argparse
import csv
from collections import Counter

import blc
from round521 import ROOT, RULES, publish

CONTROLS = {
    "capture": {"old-parity": dict(baseline=True), "parity-only": dict(moduli=(2,)),
                "eager": dict(eager=False), "fallback": dict(fallback=False)},
    "force": {k: {k: False} for k in ("lift", "routes", "transfer")},
    "lazy": {k: {k: False} for k in ("lazy", "shared", "parity")},
    "survive": {"transfer": dict(transfer=False)},
    "square": {"clocks": dict(clocks=False)},
}


def run(write):
    rows = []
    for bits in range(38, 42):
        lost, only = Counter(), Counter()
        with (ROOT / "round521" / f"matrix{bits}.csv").open() as f:
            for row in csv.DictReader(f):
                b = blc.parse(row["program"])
                hits = [key for key in RULES if row[key]]
                for key in hits:
                    for feature, opts in CONTROLS.get(key, {}).items():
                        if not RULES[key](b, **opts):
                            lost[key, feature] += 1
                            only[key, feature] += len(hits) == 1
        for key in CONTROLS:
            for feature in CONTROLS[key]:
                rows.append([bits, key, feature, lost[key, feature], only[key, feature]])
        print(bits, "complete", flush=True)
    publish("controls", ("bits", "method", "control", "lost", "lost_from_union"),
            rows, write)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    run(parser.parse_args().write)
