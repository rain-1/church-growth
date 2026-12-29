"""Finite β checks for the four shorter launches and their wiki counterparts.

Run python3 -BO bb_leap.py. A match verifies only the closed source and its
launch. Termination and comparison of the full outputs need separate proofs.
"""
from verify_61 import app, closed, encode, parse, require, step


def repeat(f, n, z):
    for _ in range(n):
        z = f, z
    return z


def source(copies, base, leaves, feedback):
    m = ((repeat(2, base, 1),),)
    h = ((((app(1, *([4]*copies), 3, 2, 1),),),),)
    p = (app(1, h, 1, 1, 1, 1),)
    clock = app(1, *([1]*(leaves-1)))
    body = app(clock, p, 1) if feedback else app(clock, h, 1, 1, 1, 1)
    return ((body,), m), (p if feedback else h), m


ROWS = (
    (88, 2, 3, 2, False),
    (89, 2, 2, 1, True),
    (93, 2, 2, 2, True),
    (94, 3, 2, 3, False),
    (95, 3, 3, 2, False),
    (96, 3, 2, 1, True),
    (97, 2, 2, 3, True),
    (100, 3, 2, 2, True),
)


LITERAL = {
    88: "0100010101010101101000000000010101010110111101111011101101010101010000001110011100111010",
    89: "01000101100001010101011000000000010101010110111101111011101101010101010100000011100111010",
    93: "010001010110100001010101011000000000010101010110111101111011101101010101010100000011100111010",
    94: "0100010101010101011010100000000001010101010110111101111011110111011010101010100000011100111010",
    95: "01000101010101011010000000000101010101011011110111101111011101101010101010000001110011100111010",
    96: "010001011000010101010110000000000101010101011011110111101111011101101010101010100000011100111010",
    97: "0100010101011010100001010101011000000000010101010110111101111011101101010101010100000011100111010",
    100: "0100010101101000010101010110000000000101010101011011110111101111011101101010101010100000011100111010",
}

# One-based notation, as displayed in the Champions table, spaces removed.
# https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469
WIKI = {
    94: "(λ111(λλλλ1444321)1111)(λλ2(21))",
    95: "(λ11(λλλλ1444321)1111)(λλ2(2(21)))",
    96: "(λ1(λ1(λλλλ1444321)1111)1)(λλ2(21))",
    100: "(λ11(λ1(λλλλ1444321)1111)1)(λλ2(21))",
}


def notation(t):
    if type(t) is int:
        require(0 < t < 10, "single index")
        return str(t)
    if len(t) == 1:
        return "λ" + notation(t[0])
    f, a = t
    left = "(" + notation(f) + ")" if type(f) is tuple and len(f) == 1 else notation(f)
    right = "(" + notation(a) + ")" if type(a) is tuple else notation(a)
    return left + right


def launch(term, mark):
    """Contract the closed clock, stopping at H or P even when saturated."""
    calls = 0

    def go(t):
        nonlocal calls
        while True:
            f, args = t, []
            while len(f) == 2:
                f, a = f
                args.append(a)
            if not args:
                return t
            if f == mark:
                return app(f, *(go(a) for a in reversed(args)))
            require(calls < 256, "launch cutoff")
            t = step(t)
            calls += 1

    return go(term), calls


def check(size, copies, base, leaves, feedback):
    bits = LITERAL[size]
    term = parse(bits)
    expected, mark, m = source(copies, base, leaves, feedback)
    require(len(bits) == size and closed(term) and term == expected
            and encode(term) == bits, "source")
    if copies == 3:
        require(notation(term) == WIKI[size], "wiki mismatch")
    count = base
    for _ in range(leaves-1):
        count = base ** count
    target = repeat(mark, count, m)
    if not feedback:
        target = app(target, m, m, m)
    actual, calls = launch(term, mark)
    require(actual == target, "wrong β launch")
    return ("P" if feedback else "H"), count, calls


if __name__ == "__main__":
    for row in ROWS:
        op, count, calls = check(*row)
        print(row[0], LITERAL[row[0]], f"{op}{row[1]}^{count}", f"seed={row[2]}",
              f"β={calls}")
