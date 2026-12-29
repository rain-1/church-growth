"""Report 425. Recognize two stages of duplicated composition ending in a barrier."""
from check_feedback49 import read
from relay49 import power
from verify_61 import encode, parse, require

# B a b c = a(a(b c)). A nested tuple letter denotes D of that word.
B = ((((3, (3, (2, 1))),),),)
b = ("b",)
n = ("n",)
delta = ((1, 1),)


def box(w, k=1):
    for _ in range(k):
        w = (w,)
    return w


def apply(w, v):
    # The finite entrance has no internal neutral applications except
    # a trailing rigid on another rigid. Never silently discard a subgoal.
    for a in reversed(w):
        if a == "b":
            v = box(v)
        elif a == "n":
            require(v == n, "unexpected neutral operand")
            v = n
        else:
            v = a+a+v
        require(len(v) <= 500, "word limit")
    return v


def launch(m):
    # X x = x^m B. Delta X reduces to X^m B.
    w = b
    for _ in range(m):
        v = b
        for _ in range(m):
            v = apply(w, v)
        w = v
    return w


def match(w):
    # D^r (B^s d^t B^u d^v N), d = D(B).
    r = 0
    while len(w) == 1 and type(w[0]) == tuple:
        w = w[0]
        r += 1
    i, counts = 0, []
    for a in ("b", b, "b", b):
        j = i
        while i < len(w) and w[i] == a:
            i += 1
        counts.append(i-j)
    if r and min(counts) and w[i:] == n:
        return r, *counts


def proof(bits):
    t = parse(bits)
    if len(t) != 2 or t[0] != delta:
        return
    for m in range(1, 4):
        if t[1] == (power(1, m, B),):
            w = launch(m)
            for i in range(4):
                if indices := match(w):
                    return m, i, *indices
                if i < 3:
                    w = apply(w, n)


def checks():
    # Finite instances of the unboxing and right-to-left rules.
    d = box(b)
    for k in range(1, 9):
        w = box(b, k)
        for _ in range(k):
            w = apply(w, n)
        require(w == b*(2**k) + n, "unbox")
    for s, t, u, v in [(1, 2, 3, 4), (3, 1, 2, 1), (24, 26, 24, 26)]:
        w = b*s + d*t + b*u + d*v + n
        require(apply(w, n) == box(b*(2*t)+box(b*(2*v)+n, u), s), "first")
        x = b*(2*t)+box(b*(2*v)+n, u)
        y = n
        for _ in range(3):
            y = box(box(b*(2*v)+n, u-1)*2+y, 2*t)
        require(apply(x*3, n) == y, "second")
        require(not match(box(w[:-1])), "missing neutral")
    return True


if __name__ == "__main__":
    bits = [r["blc"] for r in read("open49") if r["family"] == "wrapper49"][139]
    require(proof(bits) == (3, 2, 24, 24, 26, 24, 26), "wrapper 140")
    require(encode(parse(bits)) == bits and checks(), "source")
    print(bits, proof(bits), 52*2**24)
