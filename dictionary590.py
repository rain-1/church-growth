"""Report 590. A dictionary read backwards from neighbouring leaves."""
import argparse
from hashlib import sha256
from pathlib import Path

from tree570 import I, Z, K, S, app, nf, lc, walk, sk

# One five-bit identity inserted at an internal boundary in each operation.
TAGS = dict(zip("HAKS", ("111001111001100", "111011111001000",
                        "111011110011000", "111011100111000")))
BLOCK = {
    "H": "11100111010100" + TAGS["H"],
    "A": "111001110111101100110111011000011101100" + TAGS["A"],
    "K": "110111101100110111011011100000" + TAGS["K"],
    "S": "110111100100" + TAGS["S"],
}
LABEL = dict(zip("HAKS", (I, Z, K, S)))


def select(t, h, a, k, s, i, z, k0, s0):
    return app(t, i, i, k0, i, s,
               app(t, z, i, s0, k0, k,
                   app(t, z, z, s0, k0, a, h)))


def numeral(n):
    return sk.append_bits(sk.ZERO, bin(n)[2:])


def controller():
    """Closed SK term expecting the target, then Z and the residual leaves."""
    lam = sk.lam
    succ = lam("tfx", ("f", app("t", "f", "x")))

    def advance(symbol):
        w = BLOCK[symbol]
        h, a = len(w), int(w, 2)
        ell = app(numeral(h), succ, "l")
        power = lam("f", app("u", (numeral(1 << h), "f")))
        value = app("u", (numeral(a), succ), "v")
        rec = app("r", "r", ell, power, value)
        delta = 9*((1 << h)-1) - a
        # delta*u erasers, one consumed here to leave exactly the gap.
        return app("u", (numeral(delta), "K"), rec, sk.I)

    a = int(BLOCK["H"], 2)
    m = app("u", (numeral(a), succ), "v")
    n = sk.PRED, (sk.PRED, m)
    total = app(n, sk.BIT["0"], sk.ONE)
    count = app("u", (numeral(a+9), sk.PRED), total)
    stop = app(count, "K", "p")
    choose = lam("t", select("t", stop, *(advance(d) for d in "AKS"),
                             sk.I, sk.ZERO, "K", "S"))
    probe = app("l", lam("f", ("f", sk.I)), "y")
    r = lam("rluvy", (choose, probe))
    delta = lam("x", ("x", "x"))
    start = app(delta, r, sk.ZERO, sk.ONE, sk.ZERO)
    # Discard Z and leaves m+1 through m+7.
    return lam("p", app(numeral(8), "K", start))


def spell(word):
    return BLOCK["H"] + "".join(BLOCK[d] for d in word)


def address(target):
    sk.validate(target)
    m = spell("A" + sk.emit(controller()) + target)
    return bin(int(m, 2)-2)[2:]


def read(m):
    """Integer reference. After the controller starts, only queries use m."""
    ell, u, v, last = 0, 1, 0, 0
    decoded = []
    tags = {int(w, 2)+8: a for a, w in TAGS.items()}
    while True:
        d = 9*u - v - 1
        assert last < d and d <= 9*m and u == 1 << ell
        probe = m+d
        assert probe & (u-1) == u-1
        # Dividing by u strips the D's. The remaining low 15 bits are a reset.
        symbol = tags[(probe >> ell) % (1 << 15)]
        word = BLOCK[symbol]
        h, a = len(word), int(word, 2)
        if symbol == "H":
            assert v+a*u == m and (a+9)*u == m+d+1
            return "".join(reversed(decoded))
        decoded.append(symbol)
        v += a*u
        ell += h
        u *= 1 << h
        last = d
        assert 9*u-v-1 == d + (9*((1 << h)-1)-a)*(u >> h)


def checks():
    goals = {"H": I, "A": lc.lam(2, ("x", (1, 0))),
             "K": ("x", K), "S": ("x", S)}
    for letter, w in BLOCK.items():
        t = TAGS[letter]
        plus = format(int(t, 2)+8, "015b")
        assert len(t) == len(plus) == 15
        assert nf(walk(t, "x")) == "x"
        assert nf(walk(plus, "x")) == LABEL[letter]
        assert nf(walk(w, "x")) == goals[letter]
        assert int(("" if letter == "H" else "1")+w, 2) % 5 == 1
        for ell in (0, 1, 15, 54):
            y = walk(plus+"1"*ell, "x")
            tag = app(lc.church(ell), ((0, I),), y)
            assert nf(select(tag, *"HAKS", I, Z, K, S)) == letter
    import itertools
    count = 0
    for length in range(7):
        for letters in itertools.product("AKS", repeat=length):
            word = "".join(letters)
            m = int(spell(word), 2)
            assert m % 5 == 1 and read(m) == word
            count += 1
    print("Open actions, tags, decoders and", count, "short words passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--sk", default="AASKK")
    source.add_argument("--blc")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--readback", action="store_true",
                        help="also check every arithmetic probe of this full address")
    args = parser.parse_args()
    if args.check:
        checks()
    try:
        target = sk.from_blc(args.blc) if args.blc is not None else args.sk
        bits = address(target)
    except ValueError as exc:
        parser.error(str(exc))
    code = sk.emit(controller())
    if args.readback:
        assert read(int(bits, 2)+2) == "A" + code + target
        print("Read back", 1+len(code)+len(target), "symbols and the header")
    print("Controller nodes", len(code))
    print("Address digits", len(bits))
    print("SHA-256", sha256(bits.encode()).hexdigest())
    if args.output:
        args.output.write_bytes(bits.encode())


if __name__ == "__main__":
    main()
