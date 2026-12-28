"""Report 359. Finite tests of spacer simulation and ordinal descent.

All nodes use (label, tuple_of_children). A compressed spine frame instead
uses (chain_of_labels, tuple_of_waiting_physical_children). The test walks
only small trees. No numerical evaluation of a fast-growing row is involved.
"""
from functools import lru_cache

from buchholz import diagonal, ot

H = 4  # fresh above physical labels 0,1,2,3
cache = lru_cache(maxsize=16384)
ZERO = (0, ())


@cache
def rank(t):
    i, children = t
    if not 0 <= i <= H:  # report 362 allows an occupied auxiliary index
        raise ValueError("paint out of range")
    R = tuple(sorted((rank(u) for u in children), reverse=True))
    M = max((visible(u, i) for u in children), default=())
    high = H, R
    return i, tuple(p for p in M if p >= high) + (high,)


@cache
def visible(t, threshold):
    i, children = t
    if i < threshold:
        return ()
    return max(rank(t)[1], max((visible(u, threshold) for u in children), default=()))


@cache
def mass(t):
    return 1 + sum(map(mass, t[1]))


def unpack(t):
    """The rightmost leaf and the ancestors, root first."""
    frames = []
    i, children = t
    while children:
        frames.append((i, children[:-1]))
        i, children = children[-1]
    return frames, i


def plug(frames, t):
    for i, waiting in reversed(frames):
        t = i, waiting + (t,)
    return t


def repeat(frames, k):
    i, waiting = frames[-2]
    return plug(frames[:-2], (i, waiting + (frames[-1],) * k))


def copy(frames, j, k):
    anchor = max(r for r, (i, _) in enumerate(frames) if i <= j)
    t = ZERO
    for _ in range(k):
        t = j, plug(frames[anchor:], t)[1]
    return plug(frames, t)


def flatten(frames):
    return [(v, waiting if r + 1 == len(chain) else ())
            for chain, waiting in frames for r, v in enumerate(chain)]


def require(test, *args):
    if not test:
        raise AssertionError(args)


def descend(t, u):
    old, new = (rank(t),), (rank(u),)
    require(ot(old) and ot(new) and new < old, t, u, old, new)
    for r in range(H+1):
        require(visible(u, r) <= visible(t, r), t, u, r)


def validate(labels, frames, leaf, k, counts):
    require(len(labels) == len(frames) and frames[0][0][0] == 0)
    require(all(min(chain) >= m for m, (chain, _) in zip(labels, frames)))
    flat = flatten(frames)
    initial = plug(flat, (leaf, ()))
    if leaf == 0:
        parent, wait = frames[-1]
        physical = initial
        for _ in parent[1:]:
            side = repeat(flat, 2)
            descend(physical, side)
            # Replace precisely the last duplicate by zero.
            shortened = flat[:-2] + [(flat[-2][0], flat[-2][1] + (flat[-1],))]
            physical = plug(shortened, ZERO)
            descend(side, physical)
            flat = shortened
        output = repeat(flat, k)
        descend(physical, output)
        block = plug([(i, ()) for i in parent[:-1]], (parent[-1], wait))
        expected = repeat(flatten(frames[:-1]) + [block], k)
        require(output == expected, initial, output, expected)
    else:
        j = leaf - 1
        output = copy(flat, j, k)
        descend(initial, output)
        a = max(r for r, m in enumerate(labels) if m <= j)
        anchor = max(r for r, (m, _) in enumerate(flat) if m <= j)
        # Last physical position in the logical anchor's chain.
        end = sum(len(chain) for chain, _ in frames[:a+1]) - 1
        require(anchor <= end)
        keep = tuple(m for m, _ in flat[anchor+1:end+1])
        require(all(v > j for v in keep))
        # Inspect the actual physical path, retaining the original context.
        path, bottom = unpack(output)
        require(bottom == 0 and path[:len(flat)] == flat)
        require(len(path) == len(flat) + k * (len(flat) - anchor))
        if k and anchor < end + 1 - len(frames[a][0]):
            counts["overreach"] += 1
        # The waiting children on the excess path were copied too.
        # Delete them only in new blocks, never in the original context.
        cuts = 0
        for r in range(k):
            start = len(flat) + r * (len(flat) - anchor)
            for u in range(start, start + end - anchor):
                m, waiting = path[u]
                cuts += len(waiting)
                path[u] = (m, ())
        pruned = plug(path, ZERO)
        if cuts:
            descend(output, pruned)
            counts["withPruning"] += 1
        else:
            require(output == pruned)
        # Build the desired logical operation, directly encoded with spacers.
        code = ZERO
        for _ in range(k):
            code = plug(flatten([((j,) + keep, frames[a][1])] + frames[a+1:]), code)
        require(plug(flat, code) == pruned, initial, pruned, code)
    require(mass(output) <= (k+1) * mass(initial))
    require(diagonal(1) <= (rank(initial),) < diagonal(H+1))


@cache
def forests(n):
    if n == 0:
        return ((),)
    return tuple(((i, children),) + tail
                 for head in range(1, n+1)
                 for children in forests(head-1)
                 for tail in forests(n-head)
                 for i in range(3))


def run():
    counts = dict(trees=0, repetitions=0, copies=0, trims=0, contractions=0,
                  overreach=0, withPruning=0)
    for n in range(1, 6):
        for children in forests(n-1):
            t = (0, children)
            counts["trees"] += 1
            require(ot((rank(t),)))
            spine, i = unpack(t)
            for pos, (m, w) in enumerate(spine):
                suffix = plug(spine[pos:], (i, ()))
                descend(t, plug(spine[:pos], (m, w)))
                counts["trims"] += 1
                if len(suffix[1]) == 1 and suffix[1][0][0] >= m:
                    child = suffix[1][0]
                    chain = (m, child[0])
                    decoded = plug(flatten([(chain, child[1])])[:-1], child)
                    require(suffix == decoded)
                    counts["contractions"] += 1
            if len(spine) < (2 if i == 0 else 1):
                continue
            labels = [m for m, _ in spine]
            for frames in ([((m,), w) for m, w in spine],
                           [((m, 3, m, 3), w) for m, w in spine],
                           [((3,) if r else (0,), w) for r, (_, w) in enumerate(spine)],
                           [((3, 3) if r % 2 else (m, 3), w)
                            for r, (m, w) in enumerate(spine)]):
                for k in (0, 1, 2, 6):
                    validate(labels, frames, i, k, counts)
                    counts["repetitions" if i == 0 else "copies"] += 1
    print(counts)


if __name__ == "__main__":
    run()
