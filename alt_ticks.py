"""Finite checks for the parity effect of Melo's tick. No large numeral is expanded."""
from verify_61 import app, closed, encode, parse, require, step


LITERALS = {
    49: "0100011010000110011000000101101100000011100111010",
    53: "01000110011000000101101100000011100111010000110011010",
    54: "010001101000011001100000010110110000001110011100111010",
    57: "010001011000000101101100000011100111010100001100110011010",
    59: "01000110100001100110000001011011000000111001110011100111010",
}


def numeral(n):
    v = 1
    for _ in range(n):
        v = (2, v)
    return ((v,),)


def source(m):
    seed = numeral(m)
    tick = ((app(1, 2, seed),),)
    inner = (app(1, (1, tick)),)
    return ((app(1, 1),), inner), tick, seed


def iterate(f, count, initial):
    for _ in range(count):
        initial = f, initial
    return initial


def check_prefix(t, goal, k):
    for _ in range(k):
        t = step(t)
    require(t == goal, f"wrong prefix after {k} steps")


def check(m):
    src, tick, seed = source(m)
    bits = encode(src)
    require(closed(src) and len(bits) == 39 + 5*m and parse(bits) == src, "source")
    if m <= 4:
        require(LITERALS[len(bits)] == bits, "family literal")
    d = tick, tick
    check_prefix(src, app(seed, d, seed, d, seed), 11)
    check_prefix(src, app(iterate(d, m, seed), d, seed), 13)
    for t in range(2, 9):
        p = iterate(tick, t, seed)
        prev = iterate(tick, t-1, seed)
        # One application builds a level, a second reads the level as a number.
        check_prefix((d, numeral(t)), p, 4)
        check_prefix(app(p, tick, seed), app(seed, prev, seed, seed), 4)
        check_prefix(app(p, d, seed), app(prev, tick, seed, seed, seed), 4)
    return bits


def reverse_sources():
    _, tick, seed = source(2)
    d = tick, tick
    check_prefix(app(d, d, seed, seed), app(seed, *([seed] * 6)), 16)
    check_prefix(app(d, d, seed, seed), app(seed, tick, *([seed] * 4)), 6)
    check_prefix(app(seed, tick, seed, seed), app(seed, *([seed] * 4)), 10)
    for size, src, suffix, steps in [
        (53, ((app(1, (1, tick)),), ((1, (1, 1)),)), [d, seed], 27),
        (57, ((app(1, tick, 1),), ((1, (1, (1, 1))),)), [d, seed, d, seed, seed], 29),
    ]:
        bits = LITERALS[size]
        require(closed(src) and len(bits) == size and parse(bits) == src, "reversed source")
        require(encode(src) == bits, "reversed literal")
        check_prefix(src, app(seed, *([seed] * 6 + suffix)), steps)
        print("reversed", size, bits)


if __name__ == "__main__":
    for m in range(2, 33):
        bits = check(m)
        if m <= 4:
            print(m, len(bits), bits)
    reverse_sources()
