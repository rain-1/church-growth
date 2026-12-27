"""Follow the witness exclusions into the unrestricted race. Report 292."""
import csv
from collections import Counter

import blc
import reject33
from partial29 import display
from partial_masks import dag_mask
from screen33 import OUT
from symbolic import app, lam, free
from tier35 import reduce_pass, simplify

ZERO_TRAPS = {
    '000100011010000101110001110011010',
    '000100010111000111001101000011010',
    '010000010110001100111011000011010',
}


def uniform(f):
    """Note 106 with a symbolic input, omitting all concrete unfolding of C_2."""
    import demand_table as dt

    number = "literal"

    def tag(v):
        if v == number:
            return dt.N
        return v if type(v) == int else dt.U

    def run(t, env):
        if type(t) == int:
            return env[t]
        if lam(t):
            if t in dt.NUMS:
                return number
            if dt.fits(t, tuple(map(tag, env)), table):
                return dt.A
            return t, env
        return apply(run(t[0], env), run(t[1], env))

    def apply(g, x):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise dt.Limit
        if g == number:
            if x == number:
                return number
            if type(x) != int:
                return 'repeat', x
            return table[dt.N][x]
        if type(g) == int:
            return table[g][tag(x)]
        if g[0] == 'repeat':
            # Keep only a proven stable tag after the first two laps.
            op = g[1]
            y = apply(op, apply(op, x))
            if type(y) == int and apply(op, y) == y:
                return y
            return dt.U
        t, env = g
        return run(t[0], (x,) + env)

    try:
        for table in dt.tables(False):
            fuel = 220
            try:
                v = apply(run(f, ()), number)
                for probes in range(3):
                    if v == dt.B:
                        row = ''.join(map(str, table[dt.A][:5]))
                        return f'table-{probes}-{row}'
                    v = apply(v, dt.U)
            except (dt.Limit, RecursionError):
                continue
    finally:
        dt.fits.cache_clear()


def power_trap(f):
    """Report 292. Recognize three independent powers and prove a forced ascent."""
    N, L, U = 'N', 'L', '?'
    fuel = 1200

    class Limit(Exception):
        pass

    def clock(t, e):
        return e[t] == N if type(t) == int else app(t) and all(clock(a, e) for a in t)

    def strip(t, e):
        many = False
        while app(t) and clock(t[0], e):
            t = t[1]
            many = True
        return t, many

    def constructor(t, env):
        e = ('x',) + env
        body, c = strip(t, e)
        if app(body) and lam(body[1]):
            op, d = strip(body[0], e)
            payload, j = strip(body[1][0], (U,) + e)
            if op == 0 and payload == 1:
                return ('S', c or j, d)

    def apply(a, b):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Limit
        if a == L:
            return L
        if a == N:
            if b in (N, L):
                return b
            if b[0] in ('S', 'P'):
                return ('P', *b[1:])
        if a[0] in ('S', 'P'):
            if b == L:
                return L
            if b[0] in ('S', 'P') and a[1:] == b[1:]:
                # All constructors in a comparison must be the same. See below.
                jump, d, _ = a[1:]
                if d or b[0] == 'P':
                    return L
                if not jump:
                    return b
                return L if a[0] == 'P' else ('P', *a[1:])
        if a[0] == 'abs':
            return run(a[1], (b,) + a[2])
        return U

    def run(t, e):
        if type(t) == int:
            return e[t]
        if app(t):
            return apply(run(t[0], e), run(t[1], e))
        if s := constructor(t[0], e):
            # One frozen occurrence, never re-use a judgment at a different
            # instantiation of its captured numeral(s).
            return s + (object(),)
        return 'abs', t[0], e

    try:
        if not lam(f):
            return apply(run(f, ()), N) == L
        # Either one iteration or a counted repetition of a stable L rule.
        t = f[0]
        if app(t) and app(t[0]) and clock(t[0][0], (N,)):
            op = run(t[0][1], (N,))
            x = run(t[1], (N,))
            for _ in range(3):
                x = apply(op, x)
            if x == L and apply(op, L) == L:
                return True
            # Supplying one frozen constructor repeatedly to an evolving state.
            if lam(t[0][1]) and app(t[0][1][0]):
                body = t[0][1][0]
                if body[0] == 0 and not free(body[1]):
                    arg = run(body[1], (U, N))
                    y = run(t[1], (N,))
                    for _ in range(3):
                        y = apply(y, arg)
                    if y == L:
                        return True
        return run(t, (N,)) == L
    except (Limit, RecursionError):
        return False


# Exact residual applications in note 292, independent of the witness column.
EXTRA = {
    '010001101000000101100111011000110': 'reset-loop',
    '010001101000000101011011011000110': 'diagonal',
    '010001101000011000011100111000110': 'under-binder',
    '000100011010000110011000011110110': 'nested',
    '000100011010011000010110001000110': 'unit',
    '000100011000011101100001011011010': 'middle',
    '000101100000011001011101101000110': 'inside',
    '000101100000010101110110101000110': 'outside',
    '000101100000010111011000011011010': 'append',
    '000101100000010111000111001101010': 'double',
    '000101100000010101110110100011010': 'prefix',
    '000101100001100001100001111011010': 'thread',
    '000101100001011101000000111011010': 'padding',
}


def bound(f):
    b = blc.encode(f)
    if b in ZERO_TRAPS:
        return 'identity-tail'
    if b == '000101100001100000010111101011010':
        return 'swap'
    for i, t in enumerate(dict.fromkeys((f, simplify(f)))):
        if lam(t) and lam(t[0]) and not free(t[0][0]):
            return 'unused'
        if rule := uniform(t):
            return f'{rule}-{i}'
        if power_trap(t):
            return f'power-{i}'
        for c, m in ((6, 2), (12, 12)):
            for mode in range(7):
                if dag_mask(t, c, m, mode) == '0':
                    return f'dag-{i}-{c}-{mode}'
        for k, m, mode in ((1, 5, 1), (2, 5, 0), (3, 5, 1), (4, 4, 1), (4, 4, 0)):
            if why := reject33.flow(t, k, m, 20000, mode):
                return f'flow-{i}-{k}-{m}-{mode}-{why}'
    if power_trap(reduce_pass(f)):
        return 'power-step'
    if b in EXTRA:
        return 'lemma-' + EXTRA[b]
    return '?'


def run():
    with (OUT / 'proofs33.csv').open() as src:
        excluded = [r for r in csv.DictReader(src) if r['verdict'] == 'nontotal']
    if len(excluded) != 83:
        raise ValueError('replay the main comparison first')
    counts = Counter()
    with (OUT / 'rivals.csv').open('w', newline='') as dst:
        w = csv.writer(dst, lineterminator='\n')
        w.writerow(['program', 'divergence', 'bound', 'term'])
        for row in excluded:
            b = row['program']
            f = blc.parse(b)
            why = bound(f)
            w.writerow([b, row['rule'], why, display(f)])
            counts[why.split('-')[0]] += 1
    print(counts)


if __name__ == '__main__':
    run()
