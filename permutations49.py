"""Run the seven 49-bit composition candidates against three separate methods."""
from pathlib import Path
import sys

from composition_pilot import check, family
from segment49 import prove
from verify_61 import require
import wall49


def solve(k, word):
    import blc
    import call_table

    bits = check(k, word)
    proofs = []
    t = blc.parse(bits)
    p = call_table.search(t, False, 20000)
    if p:
        require(p["rule"] == "finite_calls" and call_table.validate(t, p), "call proof")
        proofs.append("finite_calls")
    if wall49.proof(bits):
        proofs.append("wall")
    if prove(k, word):
        proofs.append("segments")
    return bits, proofs


def main(folder):
    sys.path.insert(0, str(folder))
    from check_feedback49 import read
    from segment49 import replay
    from remaining49 import fourteen, reverse_check

    require(wall49.checks(), "wall controls")
    remaining = {row["blc"] for row in replay()}
    previous = {row["blc"]: row["row"] for row in read("round49")}
    count = 0
    print("k", "word", "row", "full", "methods", "blc", sep="\t")
    for k, w in family(49):
        if len(check(k, w)) != 49:
            continue
        bits, proofs = solve(k, w)
        require(bool(proofs) == (bits not in remaining), "ledger mismatch")
        count += 1
        print(k, w, previous.get(bits, "-"), "normalizes" if proofs else "open",
              ",".join(proofs) or "-", bits, sep="\t")
    require(count == 7, "family count")
    from contextlib import redirect_stdout
    with redirect_stdout(sys.stderr):
        fourteen()
        reverse_check()


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
