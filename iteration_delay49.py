"""Report 453. Delayed first failure. Only certify cycles at forced positions."""
from collections import Counter

from focus49 import redex
from polar49 import discover, normal, reader, verify
from relay49 import contract, lam, pair, power, spine
from verify_61 import closed, encode, parse, require

WITNESSES = ("0000010101101011001110001110", "0000010101100011101001110110")


def delay(d):
    require(closed(d), "open")
    # lambda a b. b (a d)
    return (((1, (2, d)),),)


def prior(d, i, fuel=100):
    """Normalize each previous iterate, starting on a free variable."""
    t = 1
    counts = []
    for _ in range(i):
        t = d, t
        for j in range(fuel+1):
            if len(encode(t)) > 3000:
                return None
            p = redex(t)
            if p is None:
                counts.append(j)
                break
            if j == fuel:
                return None
            t = contract(t, p)
    return t, counts


def head_step(t):
    f, *args = spine(t)
    require(lam(f) and args, "no head redex")
    return contract(t, (0,)*(len(args)-1))


def confirm(t, steps):
    """Discard all pending arguments. The bare redex must regrow itself."""
    require(pair(t) and lam(t[0]) and type(steps) is int and steps > 0, "redex")
    u = t
    for _ in range(steps):
        u = head_step(u)
    f, *args = spine(u)
    require(args and (f, args[0]) == t, "head prefix")
    return len(args)-1


def forced(t, fuel=150):
    """Find a looping redex demanded by full normalization, if possible."""
    left = fuel

    def visit(t):
        nonlocal left
        seen = {}
        while left > 0:
            left -= 1
            if len(encode(t)) > 1500:
                return None
            f, *args = spine(t)
            if not lam(f):
                # Variable head. Each operand has its own normalization demand.
                for a in args:
                    answer = visit(a)
                    if answer:
                        return answer
                return None
            if not args:
                return visit(f[0])
            # Drop a candidate when it consumed an argument from its context.
            seen = {s: old for s, old in seen.items() if old[0] <= len(args)}
            s = f, args[0]
            if s in seen:
                steps = seen[s][1]-left
                return steps, confirm(s, steps)
            seen[s] = len(args), left
            t = head_step(t)
        return None

    return visit(t)


def third(d):
    require(closed(d), "scope")
    result = prior(d, 2)
    if result:
        t, counts = result
        cycle = forced((d, t))
        if cycle:
            return counts, cycle
    return None


def sweep(out=None):
    if out is not None:
        print('bits', 'blc', sep='\t', file=out)
    for n in range(24, 29):
        counts = Counter()
        for d in normal(n):
            bits = encode(reader(d))
            witness = discover(bits, 1)
            if witness is not None:
                verify(bits, witness)
                counts["total"] += 1
            elif prior(d, 3):
                counts["through3"] += 1
            elif forced((d, contract((d, 1), ()))):
                counts["second"] += 1
            else:
                hit = third(d)
                if hit:
                    print("third", encode(d), hit)
                    counts["third"] += 1
                else:
                    counts["unclassified"] += 1
                    if out is not None:
                        print(n, encode(d), sep="\t", file=out)
        print(n, counts)


def shift_check(d, j):
    """Replay the open identity on r = index 1 without normalizing d."""
    require(closed(d) and type(j) is int and j >= 0, "parameters")
    f = delay(d)
    require(len(encode(f)) == len(encode(d))+13, "cost")
    t = power(f, j+1, 1)
    t = contract(t, ())
    for k in range(j):
        # The remaining nested use of f is in the single operand of b
        # under a lambda, then under k copies of d.
        p = (0, 1) + (1,)*k
        t = contract(t, p+(0,))
        t = contract(t, p)
    require(t == ((1, power(d, j, (2, d))),), "shift equation")


if __name__ == "__main__":
    for bits in WITNESSES:
        d = parse(bits)
        require(third(d), "third failure")
        for j in range(9):
            shift_check(d, j)
    sweep()
