"""An initial stack, a long countdown and a finite boundary. See note 102."""

from arithmetic import I, K, M, P
from induct41 import towers
from proof37 import homogeneous
from symbolic import app, lam
from tier35 import reduce_pass


def boundary(step, r):
    # Evaluate the finite part exactly. Once the state is S_1, two steps
    # must return it. For r >= 2 there are at least two spare moves.
    states = [I]
    for _ in range(r):
        states.append((states[-1],))
    table = []
    for state in states:
        t = (step, state)
        for _ in range(24):
            if t in states:
                break
            t = reduce_pass(t)
        if t not in states:
            return
        table.append(states.index(t))
    if table[table[1]] == 1:
        return table


def proves(step, seed, factors):
    # Grades 1,2,3 stand for n,n^2,n^n, a nondecreasing list on n>=2.
    if seed not in (M, P):
        return False
    height = 3 if any(t != M for t in factors) else min(2, len(factors))
    # A non-leaf homogeneous factor is at least n^n.
    if factors == [M]:
        return False
    x = 0
    b = step[0]
    if b in [(((x, x), K), tail) for tail in (I, (x, I))] and seed == M:
        depth = 3
    elif (
        b in [((x, (x, K)), tail) for tail in (I, (x, I))]
        and seed == M
        or b == (x, ((x, (x, K)), I))
        and seed == M
    ):
        depth = 2
    elif b in [(x, ((x, K), tail)) for tail in (I, (x, I))]:
        depth = 1 if seed == M else 3
    else:
        return False
    if height < depth:
        return False
    r = 0
    while app(b):
        r += 1
        b = b[0]
    if b != x:
        return False
    table = boundary(step, r)
    if not table:
        return False
    # Leave between 1 and r binders and play the remaining steps.
    # H and depth have n's parity. A square is 0 or 1 modulo 4.
    for d in range(1, 2 * r + 1):
        if r == 2 and depth == 2 and d % 4 not in (0, 1):
            continue
        jumps, s = divmod(d - 1, r)
        state = s + 1
        spare = (d - 1 - jumps) % 2 + (2 if r >= 2 else 0)
        for _ in range(spare):
            state = table[state]
        if state != 1:
            return False
    return True


def decide(f):
    if not lam(f):
        return False
    for target, d, step, seed in towers(f[0]):
        if target != f[0] or d:
            continue
        op = target[0]
        factors = []
        while app(op) and homogeneous(op[0]):
            factors.append(op[0])
            op = op[1]
        if proves(step, seed, factors):
            return True
    return False
