"""Non-erasing search and bounds for self-applications. Note 296."""
from collections import deque
import blc
from symbolic import lam, app

T, N, U = 2, 3, 4


def atoms(t):
    return [t] if type(t) == int else sum((atoms(a) for a in t), [])


def subst(t, x, y):
    if type(t) == int:
        return x if t == 1 else y
    return tuple(subst(z, x, y) for z in t)


def subterms(t):
    yield t
    if type(t) != int:
        for a in t:
            yield from subterms(a)


def decode(f):
    if not (app(f) and lam(f[0]) and lam(f[1]) and lam(f[1][0])):
        return
    a = f[0][0]
    b = f[1][0][0]
    if set(atoms(a)) != {0} or set(atoms(b)) != {0, 1}:
        return
    if any(type(t) != int and len(t) != 2 for u in (a, b) for t in subterms(u)):
        return
    return b, (subst(a, T, T), N)


def grammar(f):
    """Return the initial symbolic term and all local successors."""
    init = decode(f)
    if not init:
        return
    body, start = init
    left = (1, 0) in subterms(body)
    thread = ((0, 1), 0) in subterms(body)

    def beta(t):
        # Context-compatible consequences only. Each N in function
        # position can represent a nonempty stack of literal numerals.
        if type(t) == int:
            return
        a, b = t
        if a == N and type(b) != int and b[0] == N:
            yield b
        if a == b == N:
            yield N
        if type(a) != int:
            h, g = a
            if h == T:
                yield subst(body, g, b)
            if h == N and g == (T, N) and b == N:
                yield N
            if h == N:
                yield g, (g, (g, U))
        for x in beta(a):
            yield x, b
        for y in beta(b):
            yield a, y

    def steps(t):
        # Subterm selection is allowed at the root ONLY.
        if type(t) == int:
            return
        for a in t:
            if type(a) != int:
                yield a
        a, b = t
        if type(a) != int:
            h, g = a
            if h == N:
                yield g, b
                yield g, (g, b)
            if thread and h == (N, T) and b == N:
                yield (T, (T, (T, g))), b
            if left and h == (N, T):
                yield (T, g), b
        yield from beta(t)

    return start, steps


def certificate(f, limit=30000, size=18):
    """Return a path and loop target, if found, or None on exhaustion."""
    init = grammar(f)
    if not init:
        return
    start, steps = init
    pred = {start: None}
    todo = deque([start])
    graph = {}
    while todo and len(graph) < limit:
        x = todo.popleft()
        graph[x] = []
        for y in steps(x):
            if type(y) == int or len(atoms(y)) > size:
                continue
            graph[x].append(y)
            if y not in pred:
                pred[y] = x
                todo.append(y)
            else:
                path = [x]
                while pred[path[-1]] is not None:
                    path.append(pred[path[-1]])
                if y in path:
                    path.reverse()
                    return path, path.index(y)

    # A vertex survives precisely when it has an infinite walk in this
    # finite subgraph. No completeness of search is needed for a proof.
    ok = set(graph)
    while True:
        keep = {x for x in ok if any(y in ok for y in graph[x])}
        if keep == ok:
            break
        ok = keep
    if start in ok:
        path = []
        x = start
        while x not in path:
            path.append(x)
            x = next(y for y in graph[x] if y in ok)
        return path, path.index(x)


def check(f, proof):
    init = grammar(f)
    if not init or not proof:
        return False
    start, steps = init
    path, entry = proof
    if not 0 <= entry < len(path) or path[0] != start:
        return False
    return all(y in steps(x) for x, y in zip(path, path[1:] + [path[entry]]))


SPECIAL = {
    '0100011010000001011100011100110110': 'constant-loop',
    '0100011010000001010111010110001110': 'stabilize',
    '0100011001100110100000010111010110': 'suspension',
}


def bound(f):
    """On success every late numerical record loses to the 33-bit reset."""
    if reason := SPECIAL.get(blc.encode(f)):
        return reason
    p = certificate(f)
    if p:
        if not check(f, p):
            raise ValueError('invalid subterm certificate')
        path, entry = p
        return f'subterm-{entry}-{len(path)-entry}'


if __name__ == '__main__':
    import sys

    for bits in sys.argv[1:]:
        print(bits, bound(blc.parse(bits)))
