"""Two recursive obligations, padded doubles and swap powers, report 593."""
import csv
from pathlib import Path

import blc
import ranges

I = (0,)
D = ((0, 0),)
ZERO = ((0,),)
OBLIGATIONS = {"FF", "FG", "DD"}

# E = positive Church numeral, G = E F, H = E D. Different occurrences
# can have different positive indices. FF, FG, DD mark forced evaluations.
PRODUCT = {
    "EE": "E", "EI": "I", "ED": "H", "EF": "G", "EH": "H", "EG": "G",
    "DI": "I", "DO": "I", "DE": "E", "DF": "FF", "DG": "FG", "DD": "DD",
    "HI": "I", "HE": "E", "HF": "FF", "HG": "FG", "HD": "DD",
    "FF": "FF", "FG": "FG", "GG": "FG",
}


def app(t):
    return isinstance(t, tuple) and len(t) == 2


def table(body, positive):
    """Infer abstract outcomes after one unfolding of F at known arguments."""
    head = body
    while app(head):
        head = head[0]
    if head != 0:
        return {}  # Need F to demand its argument at weak head.
    m = "E" if positive else "O"
    out = {}

    def product(a, b):
        if a == "O":
            return "I"
        if a == "I" or b in OBLIGATIONS and a in {"F", "G", "H", "D"}:
            return b
        if a in OBLIGATIONS:
            return a
        if a is None or b is None:
            return None
        if a == "F" and b in out and b not in {"F", "G"}:
            return out[b]
        if a == "G" and b in out:
            c = out[b]
            if c in OBLIGATIONS or out.get(c) == c:
                return c
        return PRODUCT.get(a + b)

    def visit(t, env):
        if isinstance(t, int):
            return env[t]
        if t == I:
            return "I"
        if t == D:
            return "D"
        if t == ZERO:
            return "O"
        if app(t):
            return product(visit(t[0], env), visit(t[1], env))
        return None

    for a in ("I", m, "D", "H", "G", "F"):
        v = visit(body, (a, m))
        out[a] = v
    return out


def decide(term, positive=True):
    """Outcome on n >= 1 or n = 0 for a closed BLC source. None = unknown."""
    if not (isinstance(term, tuple) and len(term) == 1):
        return None
    t = term[0]
    partial = positive and app(t) and t[0] == 0
    if partial:
        t = t[1]
    suffix = False
    while app(t) and t[0] != D and t[0] != (0, D):
        t = t[0]
        suffix = True
    if not app(t):
        return None
    power = t[0] == (0, D)
    if power and not positive:
        return None
    if not isinstance(t[1], tuple) or len(t[1]) != 1:
        return None
    try:
        out = table(t[1][0], positive)
    except RecursionError:
        return None
    a = out.get("F")
    if a in {"FF", "DD"} or a == "FG" and out.get("G") in OBLIGATIONS:
        return "full" if partial else "diverge"
    if not (suffix or power or partial or a in OBLIGATIONS):
        return a


SWAP = (((((2, 0), 1),),),)


def padded(t):
    """Recognize the two separated live slots of a padded double."""
    s = 0
    while isinstance(t, tuple) and len(t) == 1:
        t = t[0]
        s += 1
    return (app(t) and isinstance(t[0], int) and 2 <= t[0] < s
            and t[1] == (t[0], 0))


def growth(term):
    """Exact (positive even, odd) scores. '-' is a normalizing miss."""
    if not (isinstance(term, tuple) and len(term) == 1):
        return None
    t = term[0]
    if app(t) and t[0] == (0, D) and padded(t[1]):
        return "-", "-"

    def read(b, odd):
        if b == 0:
            return "E", "n"
        if b == (1,):  # K M
            return "K", "n"
        if b == SWAP:
            return "S", True
        if not app(b):
            return "?", None
        a, x = read(b[0], odd)
        c, y = read(b[1], odd)
        if a == "E":
            if c == "E":
                return "E", f"({y}^{x})"
            if c == "S":
                return "S", y and odd
            if c == "R":
                return "R", None
        if a == "S" and c in ("E", "K"):
            if not x:
                return c, y
            return ("R" if c == "E" else "L"), None
        if a == "K" and c == "E":
            return "E", x
        if a in ("R", "L") and c == "E":
            return "-", None
        return "?", None

    answers = []
    for odd in (False, True):
        tag, expr = read(t, odd)
        if tag == "E":
            answers.append(expr)
        elif tag in ("R", "L", "-"):
            answers.append("-")
        else:
            return None
    return tuple(answers)


def replay():
    from atlas import numeral
    from capture522 import prove
    from shortlist35 import literal, nf

    path = Path(__file__).parent / "results/round488/open.csv"
    hits = []
    with path.open() as f:
        rows = list(csv.DictReader(f))
    for row in rows:
        bits, rank = int(row["bits"]), int(row["rank"])
        t = blc.parse(row["program"])
        if bits == 35 and decide(t) == "diverge":
            zero = decide(t, False)
            assert zero == ("I" if rank in {3873848, 3876465} else "diverge")
            print(rank, zero, "diverge", prove(t))
            if zero == "I":
                assert nf((t, ZERO)) == I
        elif bits > 35 and (g := growth(t)):
            scores = [literal(nf((t, numeral(n)))) for n in range(3)]
            assert scores[0] == (0 if rank in {9606351, 13069204, 17334519} else None)
            assert scores[1] is None
            expected = {"-": None, "n": 2, "(n^n)": 4, "((n^n)^n)": 16,
                        "(n^(n^n))": 16}
            assert scores[2] == expected[g[0]]
            print(rank, *g, scores, prove(t))
        else:
            continue
        assert ranges.program(bits, rank) == row["program"]
        hits.append((bits, rank))
    assert len(hits) == 15


if __name__ == "__main__":
    replay()
