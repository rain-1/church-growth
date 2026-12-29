"""A stack budget for composition words. Report 423, feedback 114 and 261."""
from check_feedback49 import read
from square49 import clock
from verify_61 import app, encode, parse, require, step

# Words are tuples. U, K, T are single letters. Any other letter is
# a tuple denoting the payload of D. Store the two effects with each D.
U, K, T = ("u",), ("k",), ("t",)


class Cut(Exception):
    pass


class Proof(Exception):
    pass


def effect(w):
    need = gain = 0
    for a in w:
        if type(a) == str:
            i, j = 0, (2 if a == "t" else 1)
        else:
            i, j, _ = a
        need = max(need, i-gain)
        gain += j
    return need, gain


def box(w):
    need, gain = effect(w)
    return ((1+need, gain, w),)


def pattern(w):
    i = len(w)
    while i and type(w[i-1]) == tuple:
        if any(type(y) != tuple for y in w[i-1][2]):
            return
        i -= 1
    if not i or w[i-1] != "u":
        return
    i -= 1
    j = i
    while j and type(w[j-1]) == tuple:
        j -= 1
    if j and w[j-1] == "u":
        return j-1, i-j, len(w)-1-i


def clocks(m):
    u = clock(m)
    k = ((1, u),)
    t = (app(1, k, 1),)
    return {u: U, k: K, t: T}


def search(t, m, cap=1500):
    atoms = clocks(m)
    count = 0

    def apply(v, w, reserve):
        nonlocal count
        credit = []
        for a in v:
            credit.append(reserve)
            d, g = effect((a,))
            reserve = reserve+g if reserve >= d else -1
        for a, h in zip(reversed(v), reversed(credit)):
            count += 1
            if count > cap or len(w) > 4000:
                raise Cut
            if a == "u":
                if h >= 0 and (shape := pattern(w)):
                    need, gain = effect(w)
                    if need <= h:
                        raise Proof((m, count, h, need, gain, *shape))
                w = apply(w, box(w), h)
            elif a == "t":
                z = apply(w, K, h+1 if h >= 0 else -1)
                w = apply(z, w, h)
            elif a == "k":
                w = apply(w, U, h)
            else:
                w = a[2] + w*m
        return w

    def read_word(t, h):
        if t in atoms:
            return atoms[t]
        if type(t) != tuple or len(t) != 2:
            raise Cut
        # The operand can be reduced, but cannot provide a divergence
        # proof until we know the operator forces it.
        v = read_word(t[0], h+1 if h >= 0 else -1)
        w = read_word(t[1], -1)
        return apply(v, w, h)

    try:
        read_word(t, 0)
    except Proof as proof:
        return proof.args[0]
    except (Cut, RecursionError):
        return


def prove(bits):
    t = parse(bits)
    for i in range(10):
        if type(t) != tuple or len(t) != 2 or len(encode(t)) > 800:
            return
        for m in range(1, 5):
            if p := search(t, m):
                return i, *p
        t = step(t)


if __name__ == "__main__":
    data = read("probe49")
    for j, answer in [(114, (2, 23, 2230, 1, 199, 101, 0, 0)),
                      (261, (1, 53, 13, 2, 21, 4, 1, 1))]:
        b = data[j-1]["blc"]
        require(prove(b) == (1, *answer), "word proof")
        print(j, b, prove(b))
        # A proof entirely in an unused argument would be unsound.
        require(not prove(encode((((1,),), parse(b)))), "erased")
    for m in range(1, 5):
        d = box(U)
        require(effect(d+U) == (1, 2) and effect(U+d) == (0, 2), "order")
        require(pattern(U+d+U+box(d)) == (0, 1, 1), "tail")
        require(not pattern(U+d+U+d), "wrong last payload")
        require(not search((clock(m), clock(m)), m), "normalizing control")
    print("stack tests passed")
