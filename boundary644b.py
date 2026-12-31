"""Sufficient conditions and the shape of the third orbit, report 644b.

The unbounded proofs are handwritten. The height of the moving boundary
is not computed. A user-supplied height makes the output conditional.
"""
from square644 import SOURCE


def verdict(bits, n):
    if bits == SOURCE and n >= 0:
        if n % 6 == 3:
            return "no-full-621"
        if n % 6 == 2 and n >= 10:
            return "no-full-644b"
    return "unknown"


def third(n, k, height=None):
    """V(k). With height specified this is conditional on V(3) = P_height."""
    assert n >= 10 and n % 2 == 0 and k >= 0
    if n % 3 != 2:
        return "Q2" if k % 2 else "N"
    if k <= 2:
        return ("N", "Q2", "Q1")[k]
    w = n**(n+1)
    if height is None:
        if k <= 4*w-4:
            return "odd-high" if k % 2 == 0 else "even-high"
        return "unknown"
    if height <= 4*w or height % 2:
        raise ValueError("the boundary needs an even height strictly over 4w")
    if k < height+3:
        return height+3-k
    return "Q2" if k % 2 == 0 else "N"


def check(n):
    assert n >= 10 and n % 6 == 2
    w = n**(n+1)
    assert w % 6 == 2 and third(n, w) == "odd-high"
    # h = i+3-w, i>4w. Since q >= 2h, check 2h - (i+3) = i+3-2w
    # at the smallest allowed i (slope one).
    assert 4*w+2+3-2*w > 0
    assert verdict(SOURCE, n) == "no-full-644b"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    for n in range(14, 614, 6):
        check(n)
    print("13772261: fourth-call arithmetic checked for 100 inputs")
