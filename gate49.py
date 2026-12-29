"""Report 445. Search for short changes to the padding codomains.

This is a sufficient syntactic subtyping search. Its two local hypotheses
are proved in the underGate and seated lemmas respectively.
"""
from itertools import combinations, product

from verify_61 import require

CHAIN = "RLOAH"


def arrows(base, results):
    for result in results:
        base = base, result
    return base


def below(left, right, assumption):
    """Use one hypothesis and structural arrow comparison."""
    if left == right or left == "R" or right == "H" or (left, right) == assumption:
        return True
    if isinstance(left, str) or isinstance(right, str):
        return (isinstance(left, str) and isinstance(right, str) and
                left in CHAIN and right in CHAIN and
                CHAIN.index(left) <= CHAIN.index(right))
    return (below(right[0], left[0], assumption) and
            below(left[1], right[1], assumption))


def check(word):
    require(len(word) >= 6 and len(word) % 2 == 0 and
            set(word) <= set(CHAIN) and word.startswith("HR") and
            word.endswith("HR"), "fixed end pairs")
    p = len(word) // 2
    stack = arrows("M", word)
    # S = U -> L. For the ceiling calculation M is any tail -> result
    # with tail below the ceiling, so U <= G(M).
    small = arrows((("U", "L"), "O"), "HR" * (p-2))
    cap = below(small, stack, ("U", arrows("M", "HR")))
    # For the return calculation M is one phase operator and J <= M -> H.
    fold = below(arrows("J", "HR"*p), (stack, "L"), ("J", ("M", "H")))
    return cap, fold


def candidates(p, changes):
    require(type(p) is int and 3 <= p <= 24 and changes in (0, 1, 2), "search size")
    base = "HR"*p
    for where in combinations(range(2, 2*p-2), changes):
        for values in product(*(CHAIN.replace(base[i], "") for i in where)):
            word = list(base)
            for i, x in zip(where, values):
                word[i] = x
            yield "".join(word)


def distance(word):
    """Tie-break by the total motion along R <= L <= O <= A <= H."""
    return sum(abs(CHAIN.index(x) - CHAIN.index(y))
               for x, y in zip(word, "HR" * (len(word)//2)))


def search(p):
    for changes in range(3):
        tried = 0
        hits = []
        for word in candidates(p, changes):
            tried += 1
            if all(check(word)):
                hits.append(word)
        yield changes, tried, sorted(hits, key=lambda w: (distance(w), w))


if __name__ == "__main__":
    for p in (3, 4, 11):
        for changed, count, hits in search(p):
            print("height", 2*p+2, "changes", changed, "tried", count,
                  "accepted", len(hits), "best", hits[:1])
