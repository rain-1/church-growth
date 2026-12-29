"""Report 457. Check the right-nested source and the cost of each output block."""
from feedback69 import A, M, R, T, U, Y, common
from relay49 import contract, lam, pair, power
from verify_61 import app, closed, encode, parse, require, step

BITS = (
    "0100011001101000010110000000010101101110110000001110011101010",
    "01000110011001101000010110000000010101101110110000001110011101010",
    "010001100110011001101000010110000000010101101110110000001110011101010",
)


def source(j):
    require(j >= 1, "positive nesting depth")
    return ((power(1, j, (1, 1)),), U)


def normal(t):
    if isinstance(t, int):
        return True
    if lam(t):
        return normal(t[0])
    return pair(t) and not lam(t[0]) and normal(t[0]) and normal(t[1])


def block(n):
    require(n >= 1, "positive count")
    r = (app(1, T, M, M),)
    a = ((app(1, r, 2, M),),)
    require(step(step(R)) == r and step(A) == ((app(1, R, 2, M),),), "closures")
    require(normal(a) and closed(a) and len(encode(a)) == 110, "payload")
    body = 1
    for _ in range(n):
        body = app(body, a, M, M)
    result = body,
    require(normal(result) and closed(result), "normal form")
    require(len(encode(result)) == 4 + 148*n, "unshared size")
    return result


def launch(bits=BITS[0]):
    term = parse(bits)
    require(term == source(1) and len(bits) == 61, "first literal")
    term = step(term)
    require(term == (U, Y), "initial substitution")
    for _ in range(91):
        term = step(term)
    require(term == app(M, *([M]*17), T, M, M, M, Y), "first prefix")
    return term


def check():
    launch()
    for j, bits in enumerate(BITS, 1):
        term = parse(bits)
        require(len(bits) == 57+4*j and encode(source(j)) == bits, "literal")
        require(closed(term) and step(term) == power(U, j, Y), "nesting")
        print(len(bits), bits)
    common((Y, T), (Y, M), "seed")
    common((Y, 1), app(1, A, M, M), "append")
    common((U, 1), app(1, T, 1), "step")
    # Replay the two redexes in the payload R under its two binders.
    a = contract(A, ())
    path = (0, 0, 0, 0, 1)
    a = contract(contract(a, path+(0,)), path)
    require(block(1) == (app(1, a, M, M),), "payload path")


if __name__ == "__main__":
    check()
