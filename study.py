"""Produce observed champions, exact small envelopes and symbolic examples."""
import csv
from pathlib import Path
import blc
from atlas import grow, numeral, except_at


def envelope12(n):
    if n < 0:
        raise ValueError("negative input")
    if n < 2:
        return 5*n + 12
    return 5*pow(n, pow(n, n)) + 6  # materialize only at small n


def examples():
    for i in range(4):
        yield f"G{i}", grow(i)
    yield "one-hole", except_at((grow(1), numeral(3)))


def summarize(folder):
    with (folder / "atlas.csv").open() as src:
        rows = list(csv.DictReader(src))
    totals = [r for r in rows if r["status"] == "total"]
    with (folder / "observed.csv").open("w") as out:
        write = csv.writer(out, lineterminator="\n").writerow
        write(["input", "scored_total_programs", "unscored_total_programs",
               "largest_measured_bits", "programs_tying"])
        for n in list(rows[0])[4:]:
            known = [r for r in totals if r[n].isdigit()]
            if not known:
                continue
            best = max(int(r[n]) for r in known)
            write([n, len(known), len(totals)-len(known), best,
                   " ".join(r["program"] for r in known if int(r[n]) == best)])
    with (folder / "examples.csv").open("w") as out:
        write = csv.writer(out, lineterminator="\n").writerow
        write(["name", "bits", "program"])
        for name, f in examples():
            bits = blc.encode(f)
            write([name, len(bits), bits])


if __name__ == "__main__":
    summarize(Path("results"))


def list_score(n):
    """Exact symbolic BLC score of diagonal(families.PUSH), see note 6."""
    if n < 0:
        raise ValueError("negative input")
    if n < 2:
        return str((6, 17)[n])
    m = f"tower({n}, {n*n+n-1})" if n < 4 else f"H^{n // 2}({n})"
    return f"4+{m}*(5*{m}+8)" if n % 2 else f"5*{m}+6"


def square_neutral_score(n):
    """Score of λn q.n (λx.x x q) n. See note 12."""
    if n < 0:
        raise ValueError("negative input")
    if n < 2:
        return (8, 11)[n]
    return (9 * n**n + 14) * 2**(n-2) - 4


def layer_score(rule, n):
    """Exact diagonal scores for the three layer rules in note 21."""
    if n < 0:
        raise ValueError("negative input")
    if rule == "constant-swap":
        return 6 if not n else 15 + 5*n + 2*((1-n) % 3)
    if rule == "constant-coat":
        return (6, 14)[n] if n < 2 else n**3 + 3*n*n + 7*n + 10
    if rule == "coat-square":
        return (8, 16, 24)[n] if n < 3 else n**3 + 2*n*n + 5*n + 12
    raise ValueError(rule)
