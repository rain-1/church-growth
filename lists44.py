"""Numeral closure for repeated lists with matched parity. Note 91."""

from arithmetic import KM, D, K, M, it
from families40 import ONE, factors
from higher import LEFT, TRAIL
from proof37 import homogeneous
from symbolic import app, lam

REPEAT = ((1, ((0, 1),)),)


def tower(t):
    """Recognize X_h, carrying the seed and height factors."""
    if not app(t):
        return
    ns, step = factors(t[0])
    seed = t[1]
    if not ns:
        return
    if step == LEFT and (homogeneous(seed) or seed == ONE):
        return "left", ns, seed
    if step == TRAIL and homogeneous(seed):
        return "trail", ns, seed
    if seed != KM and not homogeneous(seed):
        return
    if lam(step) and app(step[0]):
        op = step[0]
        power = False
        while app(op) and homogeneous(op[0], 1):
            power = True
            op = op[1]
        if power and op == ((0, 1),):
            return "list", ns, seed
    if not (lam(step) and lam(step[0])):
        return
    b = step[0][0]
    length = 0
    while app(b) and b[1] == 1:
        length += 1
        b = b[0]
    if b == 0 and length >= 2 and length % 2 == 0:
        return "list", ns, seed


def decide(f):
    if not (lam(f) and app(f[0])):
        return
    t = f[0]
    outer, arg = t
    ns, op = factors(outer)
    if ns and op == D and (s := tower(arg)) and s[0] in ("left", "list"):
        return "tower-self"
    if ns and op == ((it(REPEAT, M), M),) and homogeneous(arg):
        return "tower-restart"
    if outer == arg and (s := tower(arg)) and s[0] in ("left", "list"):
        return "tower-self"
    if not homogeneous(arg):
        return
    if (s := tower(outer)) and s[0] == "left":
        return "left-positive"
    if not app(outer):
        return
    h, probe = outer
    s = tower(h)
    if not s:
        return
    kind, ns, seed = s
    if kind == "trail":
        if probe == K and ns == [seed]:
            return "trail-K"
        return
    if probe == h:
        return "tower-self"
    if kind == "list" and probe in (K, D):
        return "list-probe"
    if kind == "left" and probe == K:
        return "left-K"


def certify(bits):
    import blc
    import tier35
    from resolve40 import probe

    g = tier35.simplify(blc.parse(bits))
    if (rule := decide(g)) and all(probe(g, i) == "+" for i in (0, 1)):
        return "yes", rule, "2"


if __name__ == "__main__":
    import continue40

    for size in (39, 40):
        continue40.update(size, certify, "round3.csv")
