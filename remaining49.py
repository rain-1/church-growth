"""Reports 430 and 431. Two exact reductions, neither a verdict on its source."""
from check_feedback49 import read
from composition_pilot import check
from segment49 import B, N, apply, box, entrance
from verify_61 import require

b, n = (B,), (N,)


def power_f(u, t, k):
    for _ in range(k):
        t = u + t*3
    return t


def chunks(patterns):
    """Descend one layer. -1 is the boxed suffix, then the final neutral."""
    out = set()
    for prefix in patterns:
        require(all(j >= 1 for j in prefix), "dormant prefix")
        # Only the first new chunk interacts with the preceding prefix.
        # The extra incoming copies start after a completed chunk.
        t = power_f((2,), (-1,), 3)
        for j in reversed(prefix):
            t = (j-1,) + t*3
        start = 0
        for i, x in enumerate(t):
            if x == -1:
                out.add(t[start:i])
                start = i+1
        require(start == len(t), "missing boundary")
    return out


def suffix_proof(p):
    """Apply the sufficient induction rules of 430 to a V,A,Z suffix."""
    if not p:
        return "empty"
    if all(i > 0 for i in p):
        # A D-only scan starting at N makes all suffixes of the payloads,
        # since every repeated accumulator ends in N.
        lower = tuple(i-1 for i in p)
        if all(suffix_proof(lower[i:]) for i in range(len(lower))):
            return "box scan"
    if p == (0,)*len(p) and len(p) <= 3:
        return "Q at height at most three"
    if p[0] == 0 and p[1:] == (1,)*(len(p)-1) and len(p) <= 4:
        return "one V before at most three A"
    return None


def fourteen():
    w = "abbb"
    u = n
    for _ in range(3):
        u = b + box(u, 3)*3
    d = box(b)
    launch = entrance(2, w)
    require(launch == d+(d+b*3)*3, "14 launch")
    require(apply(w, launch, n) == b+u*3, "14 initial word")
    patterns = {()}
    for _ in range(3):
        patterns = chunks(patterns)
    whole = (0,)*3+(1,)*3+(2,)*3
    require(patterns == {whole[i:] for i in range(10)}, "nine suffixes")
    nonempty = sorted(patterns-{()}, key=len)
    require(sum(bool(suffix_proof(p)) for p in nonempty) == 4, "suffix proof count")
    for p in nonempty:
        print("14", *(p.count(j) for j in range(3)), suffix_proof(p) or "open")
    # Independent finite tests of the two rules for R-only terminal blocks.
    h = box(n, 3)
    r = b+h*3
    for v in (n, b, box(b)):
        require(apply(w, r, v) == box(power_f(box(n, 2), v, 3)), "R")
        require(apply(w, box(r), v) == power_f(r, v, 1), "D(R)")


def comb(m, v):
    return box(box(v+b*m)+b*m, m+1)


def tail(m, v):
    return box(comb(m, v)+b*m)+b*m


def block(m):
    require(m > 0 and m%2 == 0, "positive even")
    u = box(b)*(m//2)
    return (b*(m+1)+u+b+u)*2


def reverse_check():
    w = "baa"
    m = 24
    u = box(b)*12
    w0 = box(box(box(b+u)+u)+u)
    w1 = (box(box(b+u)+u)+u)*2
    w2 = (b*m+(box(b+u)+u)*2)*2
    require(entrance(3, w) == w0, "136 launch")
    require(apply(w, w0, n) == n+w1, "136 first")
    require(apply(w, w1, n) == n+w2, "136 second")
    p = block(m)
    require(apply(w, w2, n) == box(box(n+p, m)+p, m), "136 third")
    for m in (2, 4, 6, 8, 24):
        p = block(m)
        for v in (n, box(n), n+box(b)):
            z = comb(m, comb(m, v))
            require(apply(w, p, v) == z == box(tail(m, v), m+1), "comb")
            if m == 24:
                continue
            t = z+box(n+p, m-1)*2
            for _ in range(m-1):
                # For each round before the last, ignore just the leading
                # rigid. The remaining segment is its mandatory operand.
                t = apply(w, t, n)
                require(t[:1] == n, "leading rigid")
                t = t[1:]
            k = 2**m
            require(t == (n+p)*k+box(tail(m, v), 2)*(k//2), "odd split")
    print("136 split checked, K =", 2**24)


if __name__ == "__main__":
    rows = {int(r["row"]): r["blc"] for r in read("wrapper-open49")}
    require(rows[14] == check(2, "abbb") and rows[136] == check(3, "baa"), "sources")
    fourteen()
    reverse_check()
