"""Report 459. Check closed BLC sources and finite directed beta launches.
No project imports, external data, or expansion of the large output numerals.
"""

def app(f, *args):
    for x in args:
        f = f, x
    return f


def repeat(f, n, seed):
    for _ in range(n):
        seed = f, seed
    return seed


def encode(t):
    if type(t) is int:
        return "1" * t + "0"
    if len(t) == 1:
        return "00" + encode(t[0])
    return "01" + encode(t[0]) + encode(t[1])


def parse(code):
    pos = 0

    def go(depth):
        nonlocal pos
        if code.startswith("00", pos):
            pos += 2
            return go(depth + 1),
        if code.startswith("01", pos):
            pos += 2
            return go(depth), go(depth)
        i = code.find("0", pos) - pos
        if not 1 <= i <= depth:
            raise ValueError("unbound or truncated index")
        pos += i + 1
        return i

    out = go(0)
    if pos != len(code) or encode(out) != code:
        raise ValueError("bad encoding")
    return out


def subst(body, arg, index=1):
    # Every redex contracted below is closed. No lifting of arg is necessary.
    if type(body) is int:
        return arg if body == index else body - (body > index)
    return tuple(subst(x, arg, index + (len(body) == 1)) for x in body)


def launch(term, stop):
    """Stop at a designated closed operator, but keep reducing its operands."""
    steps = 0

    def go(t):
        nonlocal steps
        args = []
        while True:
            while len(t) == 2:
                t, x = t
                args.append(x)
            if not args or t == stop:
                return app(t, *(go(x) for x in reversed(args)))
            if steps >= 200:
                raise ValueError("prefix cutoff")
            steps += 1
            t = subst(t[0], args.pop())

    return go(term), steps


def numeral(n):
    return ((repeat(2, n, 1),),)


M = numeral(2)
K = ((((app(1, 4, 3, 2, 1),),),),)
T = (((app(1, 3, 2, M),),),)
S = (app(1, T, M),)


def feedback(j):
    # In the wiki source 5 refers to the outermost binder.
    tick = (((app(1, 3, 2, 5),),),)
    body = (app(1, tick, 2),)
    return (app(1, *([1] * (j-1)), body, 1),), M


def shared():
    f = (app(1, (1, 2)),)
    return (app(1, (1, f), K),), M


def target():
    t = K
    for _ in range(4):
        t = t, (t, M)
    return t


def direct(j, n):
    return (app(1, *([1] * (j-1)), K, 1, 1, 1, 1),), numeral(n)


ROWS = {
    70: (feedback(2), S, repeat(S, 4, M)),
    74: (feedback(3), S, repeat(S, 16, M)),
    75: (shared(), K, target()),
    76: (direct(2, 2), K, app(repeat(K, 4, M), M, M, M)),
    77: (direct(1, 3), K, app(repeat(K, 3, numeral(3)), *([numeral(3)] * 3))),
}


LITERAL = {
    70: "0100010101101000010110000000010101101110110111110110100000011100111010",
    74: "01000101010110101000010110000000010101101110110111110110100000011100111010",
    75: "010001011001100001100110110000000000101010110111101110110100000011100111010",
    76: "0100010101010101101000000000010101011011110111011010101010100000011100111010",
    77: "01000101010101100000000001010101101111011101101010101010000001110011100111010",
}


def check():
    for size, (source, stop, expected) in ROWS.items():
        code = LITERAL[size]
        term = parse(code)
        if len(code) != size or term != source:
            raise ValueError("source mismatch")
        out, steps = launch(term, stop)
        if out != expected:
            raise ValueError("incorrect launch")
        print(size, code, steps)


if __name__ == "__main__":
    check()
