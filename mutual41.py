"""Height calculation for swapped applications T a b = a b (b a), note 209."""
from functools import cache
from blocks_bound import named
from ait_replay import output

SOURCE = named(r"\m.D (\a.a m (\b.a b (b a)))")


def height(i, j):
    """E(i,j), acting with an even power at height i on height j."""
    if i == 0:
        return j
    if i == 1 or j == 0:
        return 0
    if i in (2, 4):
        return (i-1)*(j%2)
    if i == 3:
        return 0 if j >= 6 and j%2 == 0 else 2
    if i == 5:
        return 4 if j in (1, 2, 4) or (j >= 7 and j%2) else 0
    if j >= i:
        return (i-1)*(j%2)
    if i%2 or j == 1 or j == i-1:
        return i-1
    return i-3 if j%2 else 2


def step(i, j):
    """One copy at positive height i."""
    if i == 1:
        return 0
    return height(height(i-1, j), height(j, i-1))


@cache
def check():
    # Test all cells up to the two-gap cutoff in note 209.
    for i in range(1, 97):
        for j in range(97):
            if j and not height(i,j) < max(i,j):
                return False
            if height(i,0) != 0:
                return False
            x = step(i,j)
            if not x < max(i,j):
                return False
            if i == 2:
                if x != (j-1 if j else 1):
                    return False
            else:
                x = step(i,x)
                if x != height(i,j) or step(i,step(i,x)) != x:
                    return False
    return True


def prove(t):
    if t == SOURCE and [output(t,n,limit=50000) for n in (0,1)] == [0,1] and check():
        return "yes", "swapped-application"
