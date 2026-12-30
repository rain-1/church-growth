"""Report 554. Finite checks for the denser prefix channel.

This is the codec for the recurrence proof, not an SK implementation of
the corresponding receiver. For an end-to-end address use wire551.py.
"""
from itertools import product
from random import Random

from test_fold552 import check, walk, S, K, I, Z
from wire551 import WIRE

WIDTH = 958
BLOCK = 1131
TOKEN = ("0", "10") + tuple("110" + "10"*q + "0" for q in range(4))
STOP = "110" + "10"*4 + "0"


def counts(length):
    c = [1]
    for i in range(1, length+1):
        c.append(sum(c[i-len(t)] for t in TOKEN if i >= len(t)))
    return c


def unrank(n, c):
    size = len(c)-1
    if not 0 <= n < c[size]:
        raise ValueError("outside dictionary")
    out = []
    while size:
        for t in TOKEN:
            if len(t) <= size:
                part = c[size-len(t)]
                if n < part:
                    out.append(t)
                    size -= len(t)
                    break
                n -= part
    return "".join(out)


def rank(data, c):
    size = len(c)-1
    n = 0
    if len(data) != size:
        raise ValueError("bad block size")
    while size:
        for t in TOKEN:
            if data.startswith(t, len(data)-size):
                size -= len(t)
                break
            if len(t) <= size:
                n += c[size-len(t)]
        else:
            raise ValueError("incomplete code")
    return n


def group(j, q):
    """q = -1 for the 0 token, 0 to 3 for the longer tokens, 4 to stop."""
    if q < 0:
        return [S] + [(K, S)]*j + [K]
    if q == 0:
        return [K] + [(K, K)]*j + [S]
    return [(K, S)] + [(K, (K, S))]*j + [S] + [(K, S)]*(q-1) + [K]


def transmit(bits):
    args = []
    j = pos = 0
    while pos < len(bits):
        t = next(t for t in (*TOKEN, STOP) if bits.startswith(t, pos))
        pos += len(t)
        if t == "10":
            j += 1
        else:
            args.extend(group(j, (len(t)-4)//2 if t != "0" else -1))
            j = 0
    if j:
        raise ValueError("unfinished group")
    return args


def receive(args):
    a = iter(args)
    out = []
    while True:
        t = next(a)
        if t == S:
            while next(a) != K:
                out.append("10")
            out.append("0")
        else:
            while next(a) != S:
                out.append("10")
            q = 0
            if t != K:
                q = 1
                while next(a) != K:
                    q += 1
            if q == 4:
                assert next(a, None) is None
                return "".join(out)
            out.append("110" + "10"*q + "0")


def check_beta():
    nf, app, lam = check.nf, check.app, check.lam
    # Distinguish S, K, K S at group boundaries.
    for t in (S, K, (K, S)):
        choice = app(t, lam(2, (0, K)), lam(2, (K, K)), I, I, I, K, Z)
        assert nf(choice) == (K if t == (K, S) else Z)
    for t in (S, K):
        assert nf(app(t, K, K, Z, I, (K, K), Z)) == (K if t == S else Z)
    for t in ((K, S), K):
        assert nf(app(t, lam(2, Z), lam(2, K), I, I)) == (K if t == (K, S) else Z)
    for t in (S, (K, K), (K, (K, S))):
        assert nf(app(t, lam(5, K), (K, I), K, I, I, Z)) == (K if t == S else Z)
    for j, q in product(range(7), range(-1, 5)):
        bits = "10"*j + ("0" if q < 0 else "110"+"10"*q+"0")
        assert nf(walk(bits, "free")) == nf(app("free", *group(j, q)))


def check_padding():
    for q in range(1, 42, 2):
        if q % 5 == 0:
            continue
        modulus = 5*q
        h = 3
        while pow(2, h, modulus) != 1:
            h += 1
        one = WIRE["K"] + WIRE["A"]*(h-3)
        zero = WIRE["A"]*h
        seen = set()
        for i in range(modulus):
            value = int("1011" + one*i + zero*(modulus-1-i) + "110001", 2)
            seen.add(value % modulus)
        assert len(seen) == modulus


def main():
    check_beta()
    check_padding()
    for t in (*TOKEN, STOP):
        assert all(t == u or not t.startswith(u) for u in (*TOKEN, STOP))
    c = counts(BLOCK-1)
    assert c[-1] >> WIDTH == 1
    margin = 24*WIDTH - 11*(WIDTH+BLOCK)
    assert margin == 13 and margin*100000 > 35*24*WIDTH
    print("C(1130) // 2^958 =", c[-1] >> WIDTH)
    print("Remaining fraction before rounding and fixed costs:", margin, "/", 24*WIDTH)
    for i in range(13):
        for j in range(c[i]):
            word = unrank(j, c[:i+1])
            assert rank(word, c[:i+1]) == j
            assert receive(transmit(word+"0"+STOP)) == word+"0"
    rng = Random(554)
    values = [0, 1, (1 << WIDTH)-1] + [rng.getrandbits(WIDTH) for _ in range(100)]
    data = "".join(unrank(i, c)+"0" for i in values)
    back = receive(transmit(data+STOP))
    assert data == back
    assert [rank(back[i:i+BLOCK-1], c) for i in range(0, len(back), BLOCK)] == values
    print("Beta tests, padding, small dictionaries and", len(values), "full blocks passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
