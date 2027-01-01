"""Bounds on every numerical answer by F_(omega*k) for some fixed finite k.

The original prove() is conditional (note 285). full_size() instead
requires the entire result to be a word (note 657).
"""
from functools import cache

from symbolic import I, K, app, free, lam


class Limit(Exception):
    pass


N, W, AN, AW, U = "number", "word", "number-map", "word-map", "unknown"


def _feed(term):
    """Two applications separated by a fixed operand. See note 285."""
    def clock(t):
        return t == 0 or app(t) and clock(t[0]) and clock(t[1])

    def iterate(t, step):
        return app(t) and clock(t[0]) and t[1] == step

    if not lam(term) or not app(term[0]):
        return
    head, seed = term[0]
    direct = (((0, K), 0),)
    if (head == ((0, 0),) or iterate(head, direct)) and iterate(seed, direct):
        return "feed-loop"
    via = (((0, ((0, K),)), 0),)
    if iterate(head, via) and clock(seed):
        return "feed-orbit"


def prove(term, budget=1800, *, maps=True, pack=False):
    """Set maps=False to forbid all iteration with a map as the invariant."""
    if rule := _feed(term):
        return rule
    for family in ("marked", "right", "shell"):
        if _attempt(term, family, budget, maps, pack):
            return family


def full_size(term, budget=1800):
    """Direct word readout. Full normalization on n >= 2, below F_(omega^2)
    eventually. Requires a closed source, with no external eta contraction.
    """
    from positive import free as indices
    if indices(term):
        return None
    for family in ("marked", "right", "shell"):
        if _attempt(term, family, budget, direct=True):
            return family


def bounded_size(term, budget=1800):
    """Polynomial height, hence full size below A(poly(n)). See note 673.

    In this mode N always denotes the external input. Every loop over
    words uses a fixed power of n as count. No word becomes a clock.
    Shell certificates additionally give a primitive recursive bound.
    """
    from positive import free as indices
    if indices(term):
        return None
    for family in ("marked", "right", "shell"):
        if _attempt(term, family, budget, False, direct=True, bounded=True):
            return family


def _attempt(term, family, budget, allow_maps=True, pack=False, *, direct=False,
             bounded=False, fixed_maps=False):
    def tick():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Limit

    @cache
    def run(t, env, maps):
        tick()
        if type(t) == int:
            return env[t]
        if app(t):
            return act(run(t[0], env, maps), run(t[1], env, maps), maps)
        if t == I:
            return "id"
        body = t[0]
        if not free(body):
            return "const", run(body, (None,) + env, maps)
        if app(body) and body[1] == 0 and not free(body[0]):
            return run(body[0], (None,) + env, maps)
        return "abs", body, tuple(x if free(t, j) else None for j, x in enumerate(env))

    def mark(t, env, maps):
        """0 = static payload, 2 = operand mark, 1 = lowered, -1 = no proof."""
        if t == 0:
            return 2
        if not free(t):
            return 0 if fits(run(t, (None,) + env, maps), W, maps) else -1
        if not app(t):
            return -1
        a, b = (mark(u, env, maps) for u in t)
        if min(a, b) < 0:
            return -1
        if family == "right":
            return -1 if a == b == 2 else b
        if b == 2:
            return -1 if a else 2
        return 1

    def composition(t, env, maps):
        # t is a body under a. Check lambda b . u1 (u2 (... b)).
        if not lam(t):
            return False
        body = t[0]
        while app(body):
            op, body = body
            if op != 1 and (free(op) or free(op, 1) or
                            not fits(run(op, (None, None) + env, maps), W, maps)):
                return False
        return body == 0

    def shell(t, env, maps):
        # A composition of static maps and unused binders on the argument.
        index = 0
        env = (None,) + env
        while t != index:
            if lam(t) and not free(t[0]):
                t = t[0]
                index += 1
                env = (None,) + env
            elif app(t) and not free(t[0], index) and fits(run(t[0], env, maps), W, maps):
                t = t[1]
            else:
                return False
        return True

    @cache
    def fits(v, target, maps):
        tick()
        if v == target:
            return True
        if v == U:
            return False
        if target == W:
            if v in (N, "id"):
                return True
            if v[0] == "power" or (family != "right" and v[0] == "const"):
                return fits(v[1], W, maps)
            if v[0] == "abs":
                _, t, env = v
                if family == "shell":
                    return shell(t, env, maps)
                if family == "marked" and composition(t, env, maps):
                    return True
                kind = mark(t, env, maps)
                return kind in (1, 2) if family == "marked" else kind == 2
        if target in (AN, AW):
            base = N if target == AN else W
            return fits(act(v, base, maps), base, maps)
        return False

    @cache
    def act(a, b, maps):
        tick()
        if a == "id":
            return b
        if a[0] == "const":
            return a[1]
        if a[0] == "abs":
            return run(a[1], (b,) + a[2], maps)
        if a == N:
            if bounded and b == N:
                return W  # n^n is data, never an iteration count
            if b in ("id", N, AN, AW) or b[0] in ("const", "power"):
                return b
            return "power", b
        if a == AN and b == N:
            return N
        if a in (W, AW):
            if not bounded and a == W and family == "right" and b in (N, "id"):
                return b
            if fits(b, W, maps):
                return W
            if not bounded and a == W and family == "marked" and fits(b, AW, maps):
                return AW
        if a[0] == "power":
            op = a[1]
            # Note 488b. Pack all copies into one data word before acting
            # on a map. The map is a fixed operand, never a loop state.
            if (pack and family == "marked" and fits(a, W, maps)
                    and fits(b, AW, maps) and not fits(b, W, maps)):
                return AW
            for i in range(3):
                tags = (N, W, AN, AW) if maps and allow_maps else (N, W)
                if bounded:
                    tags = (W, AW) if fixed_maps and maps and allow_maps else (W,)
                for tag in tags:
                    # A map may be an input or a temporary in the step for a
                    # map loop. No further iteration updating a map is allowed.
                    inner = maps and tag not in (AN, AW)
                    if fits(b, tag, maps) and fits(act(op, tag, inner), tag, inner):
                        return tag
                if i < 2:
                    b = act(op, b, maps)
            # At least two iterations. The prefix may be arbitrary.
            return act(op, act(op, U, maps), maps)
        return U

    try:
        v = act(run(term, (), True), N, True)
        if direct:
            return fits(v, W, True)
        for probes in range(4):
            if fits(v, W, True):
                return True
            if probes < 3:
                v = act(v, N, True)
    except (Limit, RecursionError):
        return False
    finally:
        run.cache_clear()
        act.cache_clear()
        fits.cache_clear()
    return False


def fixed_map_size(term, budget=2400):
    """Report 679. Keep all clocks independent of word operations."""
    from positive import free as indices
    if indices(term):
        return None
    for family in ("marked", "right", "shell"):
        if _attempt(term, family, budget, direct=True, bounded=True, fixed_maps=True):
            return family
