"""Check the four BBλ sources independently of Lean elaboration.

Use the standalone finite parser and evaluator from the earlier audit.
No hydra implementation or enumeration code is imported. The bits come
from the actual comparison statements. Optional arguments name Markdown
files whose BLC and one-based literal lines should match the statements.
"""
from pathlib import Path
import re
import sys

from cg_independent87 import App, Lam, encode, evaluate, parse, require, wiki


ROOT = Path(__file__).resolve().parent
EXPECTED = {
    82: r"(\1(\1(\\\\14321)1111)1)(\\2(21))",
    83: r"(\11(\\\\144321)1111)(\\2(21))",
    87: r"(\111(\\\\144321)1111)(\\2(21))",
    90: r"(\11(\\\\1444321)1111)(\\2(21))",
}


def pair(filename, name, sizes):
    source = (ROOT / filename).read_text(encoding="utf-8")
    statement = source.split("theorem " + name + " :", 1)[1].split(":=", 1)[0]
    literals = re.findall(r'"([01]+)"', statement)
    require([len(b) for b in literals] == list(sizes), "unexpected budgets in " + name)
    return dict(zip(sizes, literals))


def numeral_two(seed):
    require(seed("f")("x") == App("f", App("f", "x")), "wrong residual seed")


def audit(size, bits):
    t = parse(bits)
    require(len(bits) == size and encode(t) == bits, "encoding")
    require(wiki(t) == EXPECTED[size], "wrong de Bruijn term")
    if size == 82:
        # Keep the inner lambda P opaque. It must be applied twice,
        # first to the seed and then to the result.
        p = t.op.body.op.arg
        require(isinstance(p, Lam) and len(encode(p)) == 54, "inner function")
        value = evaluate(t, opaque=p)
        for _ in range(2):
            require(value.op == "H", "feedback count")
            value = value.arg
        numeral_two(value)
        return "P (P C2)"
    h = t.op.body.op.op.op.op.arg
    value = evaluate(t, opaque=h)
    seed = value.arg
    for _ in range(3):
        require(value.arg is seed, "three copies of the original seed required")
        value = value.op
    height = 16 if size == 87 else 4
    for _ in range(height):
        require(value.op == "H", "height")
        value = value.arg
    require(value is seed, "wrong final operand")
    numeral_two(seed)
    copies = 3 if size == 90 else 2
    body = evaluate(h)("g")("a")("b")("y")
    for arg in reversed("g"*copies + "aby"):
        require(body.arg == arg, "wrong hydra argument")
        body = body.op
    require(body == "y", "wrong head variable")
    return f"height {height}, {copies} copies, three final C2 arguments"


def main(files):
    sources = pair("Church/Feedback.lean", "review83vs82", (83, 82))
    sources.update(pair("OrdinalBridge/Bridge/Ranking.lean", "review87vs90", (87, 90)))
    for size, bits in sorted(sources.items()):
        print(size, EXPECTED[size], audit(size, bits))
        for i, old in enumerate(bits):
            bad = bits[:i] + ("1" if old == "0" else "0") + bits[i+1:]
            try:
                audit(size, bad)
            except ValueError:
                continue
            raise ValueError(f"{size} accepted a mutation at bit {i}")
    print("Rejected all", sum(sources), "one-bit mutations as different from the proposed sources.")
    for name in files:
        text = Path(name).read_text(encoding="utf-8")
        binary = re.findall(r"^[01]{80,}$", text, re.MULTILINE)
        notation = re.findall(r"^\(\\[\\()1-9]+$", text, re.MULTILINE)
        require(sorted(binary) == sorted(sources.values()), "different BLC in " + name)
        require(sorted(notation) == sorted(EXPECTED.values()), "different notation in " + name)
        print("Matched all four source pairs in", name)
    print("Finite checks only. The full normalization and comparisons are proved in Lean.")


if __name__ == "__main__":
    main(sys.argv[1:])
