"""Report 571. Demand-driven stack simulation of the two descending counters."""
import csv
from pathlib import Path
import blc
from sieve561 import lc

DUP = ((0, 0),)
X = lc.lam(2, lc.app(1, (lc.app(1, 2, (1,)),), 0))
R = 'R'
RANK = 221828044


def classify(t):
    if t in ((DUP, X), (X, X)):
        return 'counter-pair'


def e(t):
    return 'E', t


def b(t, u):
    return ('D', t[1]) if t[0] == 'E' else ('B', t, u)


def power(i, t):
    for _ in range(i):
        t = t[1] if t[0] == 'E' else ('T', t)
    return t


def step(t, s, n):
    """The next demanded operation. Top of stack on the right."""
    v = s.pop()
    if t == R:
        return power(n*(n-1)-1, v)
    if t == 'N':
        seed = s.pop()
        for _ in range(n):
            seed = '@', v, seed
        return seed
    op, x, *y = t
    if op == '@':
        s.extend((v, y[0]))
    elif op == 'D':
        s.append(e(v))
    elif op == 'E':
        pass
    elif op == 'T':
        s.extend((v, b(v, x)))
    elif op == 'B':
        s.extend((e(v), y[0]))
    else:
        raise ValueError(op)
    return x


def prefixes(n):
    """Successive full prefixes head, first argument, second argument if used."""
    assert n >= 3
    d = n*(n-1)-2
    H = 'D', R
    A = power(d-1, H)
    J = 'D', A
    K = 'D', J
    yield (power(n-1, R), 'N')
    yield (power(1, R), e(R))
    yield (R, H, e(R))

    def pairs(i, p, j, q):
        while i >= 2 and j >= 2:
            yield power(i, p), e(power(j, q))
            i, j = i-2, j-2
        yield power(i, p), e(power(j, q))

    for i, j in [(2*d-1, d-2), (2*d-2, d-2), (2*d-3, d-3)]:
        yield from pairs(i, H, j, H)
    yield power(1, H), e(A)
    yield from pairs(d, J, d-1, H)
    yield power(1, H), e(J)
    yield power(d, K), e(J)
    for jump in (2, 4):
        if d > jump:
            yield from pairs(d-jump, K, d-jump-2, H)
        yield H, e(K), e(e(power(d-4, H)))
        yield power(d-1, K), e(e(power(d-4, H)))


def check_run(n):
    """Stop only on literal prefix matches. No success on exhaustion."""
    it = iter(prefixes(n))
    t, arg = next(it)
    s = [arg]
    count = 0
    for goal in it:
        for _ in range(1000*n*n):
            t = step(t, s, n)
            count += 1
            if (t == goal[0] and len(s) >= len(goal)-1
                    and all(s[-i] == v for i, v in enumerate(goal[1:], 1))):
                break
        else:
            raise AssertionError((n, goal))
    return count, len(s)


def checks():
    rows = Path(__file__).parent / "results/choice565/remaining.csv"
    with rows.open() as f:
        bits = next(r['program'] for r in csv.DictReader(f) if int(r['rank']) == RANK)
    source = blc.parse(bits)
    assert source == (DUP, X) and classify(source) and not classify(DUP)
    assert [len(lc.blc(lc.nf((source, lc.church(i))))) for i in [0, 1]] == [7, 13]
    assert lc.nf(lc.app(X, 'm', 'a')) == lc.app('m', (lc.app('a', 'm', (1,)),), 'a')
    # Check the two forwarding schemes on a free operand.
    assert lc.nf(lc.app(X, ('u',), 'a')) == ('u', 'a')
    assert lc.nf((lc.app(('u',), 'm', (1,)),)) == (('u', (1,)),)
    for n in range(3, 13):
        calls, pending = check_run(n)
        print(f'n={n}  d={n*(n-1)-2}  {calls} steps, {pending} pending')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    checks()
