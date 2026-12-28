"""Finite witnesses for report 391. No materialization of the final indices."""
from verify_61 import app, closed, encode, parse, require, step

FLIP = "0100011010000110011000000101100000011100111010110"


def it(f, k, x):
    for _ in range(k):
        x = f, x
    return x


def numeral(n):
    return ((it(2, n, 1),),)


def wrapper(b):
    return ((app(1, 1),), ((1, (1, b)),))


def advance(src, goal, limit=128):
    require(closed(src) and closed(goal), "open")
    for j in range(limit + 1):
        if src == goal:
            return j
        if j != limit:
            src = step(src)
    raise ValueError("missed prefix")


def opening(n):
    m = numeral(n)
    b = ((app(1, m, 2),),)
    t = wrapper(b)
    word = encode(t)
    require(parse(word) == t and len(word) == 39 + 5*n, "encoding")
    if n == 2:
        require(word == FLIP, "49-bit literal")
    h = b, b
    advance(t, app(h, m, m, m, h), 11)
    advance(app(h, m, m, m, h), app(m, m, b, m, m, h), 2)
    if n == 2:
        e = lambda i: it(b, i, m)
        # Partial applications of the flipped operator. The q=4 calls
        # under an argument are justified by numeral application in 391.
        advance(app(e(4), m, h), app(m, m, e(3), h), 2)
        advance(app(e(3), h), app(m, m, b, e(2)), 4)
        advance(app(e(3), e(6)), app(m, m, e(5), e(2)), 4)
        advance(app(e(5), e(2)), app(m, m, e(1), e(4)), 4)
        advance(app(e(1), e(4)), app(m, m, e(3), m), 4)
    return word


def parity(q):
    """Truncate the level calculus to 0..q-1 (both modes).

    Plain uses q, powered uses any even >=q. The second test checks
    that the suffix has period dividing two, by determinism.
    """
    def level(a, b):
        if b == 0:
            return a
        if a == 0:
            return 0
        if a == 1 or (a-b) % 2:
            return b-1
        return 0

    for a in range(q):
        for b in range(1, q):
            x = a
            for _ in range(q):
                x = level(b-1, x)
            require(x == level(a, b), ("plain", q, a, b))
            require(x == level(b-1, level(b-1, x)), ("power", q, a, b))
    a = q//2-1
    x = q-1
    trace = [x]
    for _ in range(q-1):
        x = level(a, x)
        trace.append(x)
    require(x == (a if q % 4 else 0), "unexpected final level")
    return trace


if __name__ == "__main__":
    for n in (2, 4, 6, 8):
        print(len(opening(n)), opening(n))
    for q in (4, 6, 8, 10, 12, 16, 32, 256):
        trace = parity(q)
        print(q, trace[:4], trace[-1])
