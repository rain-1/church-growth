"""Report 405. A finite weak-head lower bound for runtime row 14.

H, K(a), R(a), G(a,b) implement literal subterms and spines without any
additional beta step for unfolding an abbreviation. The stack top is last.
"""
from functools import lru_cache

from hits49 import A, TRIPLE
from verify_61 import app, parse, require, step

H = ((app(2, 1, app(2, ((3, (2,)),), 1)),),)
# The entries are tag, demand, net stack change, payload(s).
BASE = ("H", 2, 0)


def constant(t):
    return "K", t[1]+1, t[2]-1, t


def relay(t):
    return "R", max(1, t[1]), t[2], t


def generated(t, u):
    return "G", max(0, t[1]-2), t[2]+2, t, u


@lru_cache(None)
def expand(t):
    if t[0] == "H":
        return H
    a = expand(t[3])
    if t[0] == "K":
        return (a,)
    if t[0] == "R":
        return ((a, (2,)),)
    return app(a, expand(relay(t[3])), expand(t[4]))


def replay(rounds, check=16):
    raw = parse(A)
    require(raw == (TRIPLE, H), "case A")
    raw = step(raw)
    stack = [BASE, BASE]
    steps = 1
    low = high = 2
    drop = demand = 0
    returned = 0
    for i in range(1, rounds+1):
        m = len(stack)
        a, b = stack[-1], stack[-2]
        require(m >= a[1], ("stops before next H", i))
        predicted = m + a[2]
        if i == 9146:
            t, path = a, ""
            while t[0] != "H":
                path += t[0]
                t = t[3]
            require((path, a[1], a[2], m) == ("KKKKRGGK", 5, -1, 274), "demand example")
        demand = max(demand, a[1])
        stack[-2:] = [generated(a, b), b]
        head = a
        start = steps
        steps += 2
        while head[0] != "H":
            if head[0] == "G":
                stack.extend((head[4], relay(head[3])))
            elif head[0] == "K":
                stack.pop()
                steps += 1
            else:
                require(head[0] == "R", "head")
                stack[-1] = constant(stack[-1])
                steps += 1
            head = head[3]
        require(len(stack) == predicted and predicted >= 2, "stack prediction")
        if i <= check:
            for _ in range(steps-start):
                raw = step(raw)
            require(raw == app(H, *map(expand, reversed(stack))), ("beta", i))
        if predicted == 2:
            returned = i
        low = min(low, predicted)
        high = max(high, predicted)
        drop = max(drop, m-predicted)
        if i in (10, 100, 1000, 10000, 100000, 200000, 1000000, 2000000, 5000000, 10000000, rounds):
            print(i, steps, predicted, high, drop, demand, returned, sep="\t")
    return steps, len(stack), low, high, drop, demand, returned


if __name__ == "__main__":
    print("round", "beta", "height", "peak", "largest_drop", "max_demand", "last_two", sep="\t")
    require(replay(12000000) == (52790772, 264218, 2, 264220, 2, 6, 10), "prefix")
