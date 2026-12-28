"""Stand-alone finite checks for the 87-bit BB-lambda submission.

Run 'python3 cg_independent87.py' anywhere, or pass the checkout directory
to compare the Lean source literals too. No project imports, no proof of
the astronomical tail. The full normalization and lower bound need Lean.
"""
import argparse
from pathlib import Path
import re
from typing import NamedTuple


BITS = "010001010101010101101010000000000101010101101111011110111011010101010100000011100111010"
WIKI = r"(\111(\\\\144321)1111)(\\2(21))"


class Lam(NamedTuple):
    body: object


class App(NamedTuple):
    op: object
    arg: object


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def parse(bits):
    """Parse one complete, closed term with positive indices."""
    require(not set(bits) - set("01"), "non-binary source")
    offset = 0

    def read(depth):
        nonlocal offset
        if bits.startswith("00", offset):
            offset += 2
            return Lam(read(depth + 1))
        if bits.startswith("01", offset):
            offset += 2
            return App(read(depth), read(depth))
        zero = bits.find("0", offset)
        i = zero - offset
        require(1 <= i <= depth, "open or truncated source")
        offset = zero + 1
        return i

    term = read(0)
    require(offset == len(bits), "trailing source bits")
    return term


def encode(term):
    if isinstance(term, Lam):
        return "00" + encode(term.body)
    if isinstance(term, App):
        return "01" + encode(term.op) + encode(term.arg)
    return "1" * term + "0"


def wiki(term, position="body"):
    """Wiki display conventions. The checked term has single-digit indices."""
    if isinstance(term, int):
        require(term < 10, "ambiguous index")
        return str(term)
    if isinstance(term, Lam):
        text = "\\" + wiki(term.body)
        parens = position != "body"
    else:
        text = wiki(term.op, "op") + wiki(term.arg, "arg")
        parens = position == "arg"
    return "(" + text + ")" if parens else text


def evaluate(term, env=(), opaque=None):
    """Lexical closures with residual applications on symbolic heads."""
    if term == opaque:
        return "H"
    if isinstance(term, int):
        return env[-term]
    if isinstance(term, Lam):
        return lambda arg: evaluate(term.body, env + (arg,), opaque)
    op = evaluate(term.op, env, opaque)
    arg = evaluate(term.arg, env, opaque)
    return op(arg) if callable(op) else App(op, arg)


def audit(bits):
    term = parse(bits)
    require(len(bits) == 87 and encode(term) == bits, "encoding or size")
    require(wiki(term) == WIKI, "different term or variable order")
    body = term.op.body
    for _ in range(4):
        require(body.arg == 1, "wrong final arguments")
        body = body.op
    clock, kernel = body
    require(clock == App(App(1, 1), 1), "clock association")
    require(len(encode(kernel)) == 39, "operator cost")
    require(len(encode(term.arg)) == 16, "seed cost")
    h = evaluate(kernel)
    image = h("g")("a")("b")("y")
    for arg in reversed("ggaby"):
        require(image.arg == arg, "wrong operator spine")
        image = image.op
    require(image == "y", "wrong operator head")
    two = evaluate(term.arg)
    require(two("f")("x") == App("f", App("f", "x")), "wrong seed")

    # Evaluate the entire source with H opaque. There is only one initial
    # seed, so every residual copy must refer to that one lexical closure.
    result = evaluate(term, opaque=kernel)
    seed = result.arg
    for _ in range(3):
        require(result.arg is seed, "wrong launch argument")
        result = result.op
    height = 0
    while isinstance(result, App):
        require(result.op == "H", "unexpected launch operator")
        height += 1
        result = result.arg
    require(result is seed and height == 16, "wrong launch seed or height")
    require(seed("f")("x") == two("f")("x"), "wrong residual numeral")
    return height


def check_sources(root):
    for filename, declaration in [("Beta.lean", "candidate_literal"),
                                  ("Records.lean", "literals"),
                                  ("Records.lean", "review87")]:
        code = (root / "Church" / filename).read_text(encoding="utf-8")
        proof = code.split("theorem " + declaration + " :", 1)[1].split(":= by", 1)[0]
        strings = re.findall(r'"([01]{87})"', proof)
        require(strings == [BITS], "literal mismatch in " + filename)


def check_90(root):
    """Check the separate 90-bit reference term and its height-four clock."""
    code = (root / "OrdinalBridge/Bridge/Review.lean").read_text(encoding="utf-8")
    bits, = re.findall(r'"([01]{90})"', code)
    joint = (root / "OrdinalBridge/Bridge/Ranking.lean").read_text(encoding="utf-8")
    statement = joint.split("theorem review87vs90 :", 1)[1].split(":=", 1)[0]
    require(re.findall(r'"([01]+)"', statement) == [BITS, bits],
            "joint comparison literals")
    p = parse(bits)
    require(encode(p) == bits and wiki(p) == r"(\11(\\\\1444321)1111)(\\2(21))",
            "90-bit reference term")
    kernel = p.op.body.op.op.op.op.arg
    result = evaluate(p, opaque=kernel)
    seed = result.arg
    for _ in range(3):
        require(result.arg is seed, "wrong final argument of 90-bit term")
        result = result.op
    for _ in range(4):
        require(result.op == "H", "wrong operator in 90-bit launch")
        result = result.arg
    require(result is seed and seed("f")("x") == App("f", App("f", "x")),
            "wrong seed or height in 90-bit launch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, nargs="?")
    root = parser.parse_args().checkout
    height = audit(BITS)
    if root is not None:
        check_sources(root)
        check_90(root)
        print("Matched both comparison literals and the 90-bit height-four launch.")
        print("Matched the 87-bit literals in Beta.lean and Records.lean.")
    for n in range(65):
        body = 1
        for _ in range(n):
            body = App(2, body)
        numeral = Lam(Lam(body))
        require(len(encode(numeral)) == 5*n+6, "Church numeral bit length")
        require(parse(encode(numeral)) == numeral, "numeral round trip")
    for i, old in enumerate(BITS):
        try:
            audit(BITS[:i] + ("0" if old == "1" else "1") + BITS[i+1:])
        except ValueError:
            continue
        raise ValueError("accepted bit mutation at " + str(i))
    print(WIKI)
    print(f"Closed 87-bit source. Height {height}, seed 2, three final twos.")
    print("Checked numeral sizes 0..64 and rejected all 87 one-bit changes.")
    print("The proof after this launch is in Church.Two.bound87.")


if __name__ == "__main__":
    main()
