"""Report 575. Divergence by a four-letter stack abstraction and root checks."""
from collections import defaultdict
from itertools import product

import observe565
import vertex573
from tree570 import D, I, K, M, S, Z, app, flow, lam, lc, nf, walk


def saturate(with_m=False):
    """Return a recognizer over ranks, accepting an overestimate of halting.

    In addition to S, allow every unary operator x -> x a_1 ... a_k.
    Require k >= 1 without M, k >= 2 with M. The a_i are closed terms
    over the same signature. See report 575 for ranks, rules and proof.
    """
    ranks = range(4)
    partial = [
        [('S',), ('S', 0), ('S', 0, 0)],
        [('S', 0), ('S', 0, 0)],
        [('S', 0, 0)],
        [('S', 2), ('S', 0, 0)],
    ]
    if with_m:
        partial[0] += [('M',), ('M', 0)]
        partial[1] += [('M', 0)]
        partial[3] += [('M', 2)]

    def apply(i, j):
        if i:
            return 2
        return 3 if j == 2 else 1

    edges, rules = defaultdict(set), []
    for i, possibilities in enumerate(partial):
        for op, *prefix in possibilities:
            arity = 3 if op == 'S' else 2
            for tail in product(ranks, repeat=arity-len(prefix)):
                left = (i,) + tail
                # Every proper prefix may stop while awaiting arguments.
                for k, letter in enumerate(left[:-1]):
                    edges[left[:k], letter].add(left[:k+1])
                args = prefix + list(tail)
                if op == 'S':
                    x, y, z = args
                    right = (x, z, apply(y, z))
                else:
                    x, y = args
                    right = (x, y, x)
                rules.append(((left[:-1], left[-1]), right))

    def advance(states, i):
        return {q for p in states for q in edges[p, i]}

    def run(word):
        states = {()}
        for i in word:
            states = advance(states, i)
        return states

    while True:
        before = sum(map(len, edges.values()))
        for key, right in rules:
            edges[key].update(run(right))
        for x in ranks:
            # 0 x -> x 0^k. Take the union for every permitted k.
            reachable = run((x, 0, 0) if with_m else (x, 0))
            while more := advance(reachable, 0) - reachable:
                reachable.update(more)
            edges[(0,), x].update(reachable)
        if before == sum(map(len, edges.values())):
            return run


def small(n):
    num = lc.church(n)

    def visit(h, x):
        if not h:
            return num, x
        return visit(h-1, nf(walk('0', x))), visit(h-1, nf((D, x)))

    return visit(n, num)


def leaves():
    cycle = (I, Z, K, S, M)
    A = lam(1, app(0, (1,), 0))
    B = lam(3, (2, (1, 0)))
    P = lam(1, (0, (1,)))
    T = lam(1, app(0, I, (1,)))
    F = lam(1, app(0, (1,), 0, (1,)))
    rows = {
        0: [S, (D, K), K, (D, (D, Z)), B, (D, P), T, (D, (D, (D, I))),
            Z, None, F, (D, (D, A))],
        1: [M, (D, S), I, (D, (D, K))],
        2: [I, (D, M), M, (D, (D, S))],
        3: [Z, None, A, (D, (D, M))],
        4: [K, (D, Z)],
    }
    for residue, row in rows.items():
        for i, expected in enumerate(row):
            word = format(i, 'b')
            seed = cycle[(residue-2-len(word)) % 5]
            if expected is not None:
                assert nf(walk(word, seed)) == nf(expected)
    # D Z and D S reach K on the relevant remote left spines.
    for seed, steps in [(Z, 1), (S, 4)]:
        assert nf(walk('0'*steps, (D, seed))) == K
        assert nf(walk('0'*(steps+4), (D, seed))) == Z
    assert nf(walk('00', (D, I))) == B == nf(walk('0', B))

    # Check the two parity identities used to collapse the T iteration.
    H, J = (D, (D, I)), (D, Z)
    assert nf((H, J)) == I == nf((H, H)) == nf((J, J))
    assert nf((P, P)) == P and nf((P, J)) == nf(J) and nf((J, P)) == I
    for n in (10, 15):
        W = (lc.church(n), (D, H))
        assert nf((T, W)) == nf(W if n % 2 else (K, W))
        if not n % 2:
            assert nf((T, (K, W))) == I

    # Collapse the T iteration, then check the demanded sibling and
    # stack length on representatives with different p and T phases.
    for n in range(10, 131, 5):
        N, p = lc.church(n), n//2
        t = [(N, x) for x in rows[0][:8]]
        t[6] = (N, rows[0][7]) if n % 2 else (I, (K, I), (K, (K, I)))[(n-2) % 3]
        u = app((t[0], t[1]), (t[2], t[3]), ((t[4], t[5]), t[6]),
                *(f'g{i}' for i in range(3, n)))
        expected = {0: ('g3', n-5), 5: ('g3', n-5),
                    10: (f'g{p+4}', p-4), 15: (f'g{p+4}', n+p-4)}
        assert observe565.head(u, limit=200000) == expected[n % 20]


def checks():
    for m in (False, True):
        run = saturate(m)
        assert not run((2, 2, 2))
        assert run((2, 2)) and run((0, 0, 0))
        print('Stack test passed, M =', m)
    leaves()
    for n in (0, 1):
        assert nf((vertex573.SOURCE, lc.church(n))) == I
    N = lc.church(2)
    T2 = lam(1, (0, (0, (1,))))
    assert nf(walk('00', N)) == Z
    assert nf(walk('10', N)) == T2
    assert nf(walk('11', N)) == nf((D, (D, N)))
    assert observe565.head(small(3), 'x') == ('x', 5)
    assert observe565.head(small(4), 'x') == ('lambda', 0)
    for n, depth in [(5, 3), (6, 5)]:
        assert flow(small(n), depth, limit=25000)
    # n=10. Q is A_6, and the last recursive assignment gives A_11.
    q = lam(2, app(S, (S, 0), (1, 0)))
    a, b = K, S
    for _ in range(6):
        a, b = b, (a, b)
    assert nf(a) == nf(q) and nf(b) == nf((S, (S, q)))
    a, b = q, (S, (S, q))
    for _ in range(4):
        a, b = b, (a, b)
    assert flow((b, S), 1) == 1799
    print('Leaf, stack, exceptional-input and n=10 flow checks passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    checks()
