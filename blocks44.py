"""Independent finite calculation for the two 256-level towers in note 95."""

from functools import cache

from arithmetic import KM, M, P, R, diagonal, it

PAIR = diagonal(((0, (1, 1)), 1))
A = ((it(PAIR, M, P), M),)
B = (it(it(R, M, P), KM, P),)


def result(n, paired, cap=16):
    if n not in (2, 3, 4) or cap < 4:
        raise ValueError

    def pack(k):
        return k if k < cap else cap + (k - cap) % 12

    def tower(level):
        return (level, 1) if level else (0, n)

    @cache
    def apply(a, b):
        i, k = a
        j, r = b
        if not i:
            return j, pack(r * k if j else r**k)
        if k == 1:
            child = tower(i - 1)
            if paired:
                b = apply(b, apply(child, child))
            return apply(b, child)
        seen = {}
        for pos in range(cap + 13):
            if k < cap and pos == k:
                return b
            if b in seen:
                start = seen[b]
                period = pos - start
                if k >= cap and (start > cap or 12 % period):
                    raise ValueError("unverified exponent")
                return list(seen)[start + (k - start) % period]
            seen[b] = pos
            b = apply(tower(i), b)
        raise ValueError("no cycle")

    try:
        h = n**n
        x = tower(h) if paired else (h, pack(h - 1))
        return apply(x, tower(0))
    finally:
        apply.cache_clear()
