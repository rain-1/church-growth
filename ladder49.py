"""Report 436. A finite search for type-changing iteration certificates.

An index is a tuple. Empty is the largest index. Adding a first entry
reverses inclusion in that entry and preserves it in the remaining list.
All decisions concern the specific proof rules of the report.
"""
from collections import defaultdict, deque
from functools import cache
from itertools import product

from check_feedback49 import read
from composition_pilot import check
from remaining49 import b, comb, n, tail
from segment49 import box
from semantic_blocks import identities
from verify_61 import require

O = ()


def push(a, t):
    return (a,)+t


def le(s, t):
    # Shared prefixes can represent exponentially large trees. A global
    # tuple-key cache would compare entire copies across separate grids.
    if s is t:
        return True
    return len(s) >= len(t) and all(le(b, a) for a, b in zip(s, t))


def pretty(t):
    return "O" if not t else "["+",".join(map(pretty, t))+"]"


def replay(m, states, cap=4):
    """Check x_i : E(S_ti) -> E(S_ti), 2 <= i <= len(states).

    Each step uses the full interval proved at the preceding step, even
    though only its intermediate applications need to preserve the carrier.
    """
    require(type(m) is int and m >= 4 and m % 2 == 0, "height")
    require(type(cap) is int and 0 <= cap <= 2*(2**m), "padding")
    require(len(states) >= 2, "short proof")
    # x1^K maps E(S_t1) into S_O -> S_(O^cap).
    domain, result = O, (O,)*cap
    trace = []
    for p, t in zip(states, states[1:]):
        require(p and p[1:] == t, "not a single pop")
        # x_i y z takes a variable of U_(p::p) into U_(result::domain)
        # before applying z. Hence the reversal.
        domain, result = push(result, domain), push(p, p)
        require(le(result, t) and le(t, domain), "missing inclusion")
        trace.append((domain, result))
    return trace


def candidates(max_nodes):
    """Enumerate finite ordered forests, size = number of push operations."""
    lists = [[O]]
    yield O
    for size in range(1, max_nodes+1):
        layer = [push(a, t) for i in range(size)
                 for a in lists[i] for t in lists[size-1-i]]
        lists.append(layer)
        yield from layer


def synthesize(m, depth, bound, cap=4):
    tested = 0
    for first in candidates(bound):
        tested += 1
        if len(first) < depth-1:
            continue
        states = [first[j:] for j in range(depth)]
        try:
            replay(m, states, cap)
        except ValueError:
            continue
        return tested, states
    return tested, None


def infer(m, depth, cap=4, limit=500):
    """Expand variables on demand, then try the largest unforced leaves."""
    require(depth >= 2, "depth")
    shape = {}
    waiting = defaultdict(list)
    work = deque()
    zero = 0

    def new(pair=None):
        k = len(shape)+1
        shape[k] = pair
        return k

    root = new()
    states = [root]
    domain = result = zero
    for _ in range(cap):
        result = new((zero, result))
    for _ in range(1, depth):
        p = states[-1]
        t = new()
        states.append(t)
        shape[p] = (new(), t)
        domain, result = new((result, domain)), new((p, p))
        work.extend(((result, t), (t, domain)))
    seen = set()
    while work:
        a, b = work.popleft()
        if a == b or b == zero or (a, b) in seen:
            continue
        if shape[b] is None:
            waiting[b].append(a)
            continue
        if a == zero or len(shape) > limit:
            return None
        seen.add((a, b))
        if shape[a] is None:
            shape[a] = (new(), new())
            work.extend((x, a) for x in waiting.pop(a, ()))
        h, t = shape[a]
        k, u = shape[b]
        work.extend(((k, h), (t, u)))

    @cache
    def expand(i):
        if i == zero or shape[i] is None:
            return O
        h, t = shape[i]
        return push(expand(h), expand(t))

    output = list(map(expand, states))
    replay(m, output, cap)
    return output


def canonical():
    a = (O,)*4
    b = (a, O, a)
    return [(O, a, b, a), (a, b, a), (b, a)]


def source():
    roster = {r["row"]: r["blc"] for r in read("semantic-open49")}
    require(roster["136"] == check(3, "baa"), "wrapper identity")
    require(box(comb(24, n)+b*24)+b*24 == tail(24, n), "Y")
    for m in (4, 6, 8, 24):
        identities(m, m, 2)


if __name__ == "__main__":
    source()
    for m, cap in product((4, 6, 24), (4, 5, 6)):
        replay(m, canonical(), cap)
    for depth in (2, 3, 4):
        answer = infer(24, depth)
        print("inference", depth, pretty(answer[0]) if answer else "unknown")
        count, answer = synthesize(24, depth, 10)
        print("depth", depth, "candidates", count, "witness",
              pretty(answer[0]) if answer else "unknown")
        if answer:
            replay(24, answer)
    print("explicit depth three", pretty(canonical()[0]))
