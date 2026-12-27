"""An all-height local comparison theorem. No global termination claim. Note 337."""
from collections import Counter

import hydra_reserve as hr


# In quarters of a label. Priority among equal scores is parent,
# grandparent, third ancestor, then self.
BIAS = (6, 3, 0, 0, 3)
TIE = (1, 2, 3, 0)


def score(p, a):
    return 4*a+BIAS[p]


def priority(height, p, word):
    """Integer encoding of (largest score, its position, head label)."""
    if not word[-1]:
        return 0
    major = max(4*score((p+i-3) % 5, a)+TIE[i] for i, a in enumerate(word) if a)
    return major*(height+1)+word[-1]


def verify_offsets():
    """Finite, height-independent inequalities in the algebraic proof."""
    for p in range(5):
        if not (score(p, 1) > max(score(p, 0), score((p+1) % 5, 0))):
            raise ValueError("decrement")
        # Translate h to zero. At phase four no label exceeds h-4.
        if p != 4 and score(p, -3) <= score((p+2) % 5, -1-((p+1) % 5)):
            raise ValueError("exemption")
    if not TIE[2] > TIE[1] > TIE[0] > TIE[3]:
        raise ValueError("tie order")
    return True


def check(height):
    """Independent finite regression using the original expanded obligations."""
    verify_offsets()
    ranks = {k: priority(height, *k) for k in hr.windows(height)}
    rises = Counter()
    for v, old, upper in hr.constraints(ranks, lambda *_: True):
        if old is not None and ranks[v] <= ranks[old]:
            continue
        if ranks[v] >= ranks[upper]:
            raise ArithmeticError(("strict", v, old, upper))
        if (v[0]-upper[0]) % 5 == 4:
            if v[1][-1] > height-4:
                raise ArithmeticError(("large label", v, old, upper))
            rises[v[1][-1]] += 1
    return rises


if __name__ == "__main__":
    for n in range(4, 9):
        counts = check(n)
        print(n, "labels with rises", sorted(counts), "grandchild increases", sum(counts.values()))
    print("Local obligations only. See note 336 for termination through seven.")
