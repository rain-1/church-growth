"""Unseeded positive Church iterations. Proofs in reports/662-second.md."""


def _app(t):
    return isinstance(t, tuple) and len(t) == 2


def _lam(t):
    return isinstance(t, tuple) and len(t) == 1


def _word(t, var):
    """Any nonempty application tree with the indicated variable at each leaf."""
    return t == var or (_app(t) and _word(t[0], var) and _word(t[1], var))


def _clocks(t, var):
    """Peel nested iteration counts. Their product gives the total clock."""
    while _app(t) and _word(t[0], var):
        t = t[1]
    return t


def _neutral_contract(step, nested):
    """Infer which of the d argument positions of x must remain neutral.

    The other arguments need only have full normal forms. Extra binders
    inside an argument supply fresh variables when normalizing it.
    """
    d = 0
    while _lam(step):
        d += 1
        step = step[0]
    if not d:
        return False

    def safe(t, depth=0, need_neutral=False):
        if _lam(t):
            return not need_neutral and safe(t[0], depth + 1)
        args = []
        while _app(t):
            args.append(t[1])
            t = t[0]
        if not isinstance(t, int):      # a redex at the head
            return False
        j = t - depth
        if j == d:                      # call to the older level
            if len(args) > d and not returns_neutral:
                return False
            if need_neutral and (not returns_neutral or len(args) < d):
                return False
            return all(safe(a, depth, mask & (1 << k))
                       for k, a in enumerate(reversed(args)))
        rigid = j < 0 or (j < d and mask & (1 << (d - 1 - j)))
        if not rigid:
            return not args and not need_neutral
        return all(safe(a, depth) for a in args)

    # Bounded search affects completeness only.
    for mask in range(1 << min(d, 6)):
        for returns_neutral in (True, False):
            if nested and mask & 1 and (d > 1 or not returns_neutral):
                continue  # after one inner iteration b could be a lambda
            if safe(step, need_neutral=returns_neutral):
                return True
    return False


def rule(t):
    if not _lam(t):
        return
    step = _clocks(t[0], 0)
    if step == t[0] or not _lam(step):
        return
    # S x = F_x, or S x = C_m F_x.
    f = _clocks(step[0], 1)
    if f != step[0] and _lam(f) and _lam(f[0]):
        body = f[0][0]
        if body == (0, (1, 2)):
            return "reversal-stack"
        if body == (1, (2, 0)):
            return "postcomposition"
        if body == ((1, 2), 0):
            return "append"
    if _neutral_contract(f, f != step[0]):
        return "neutral-contract"
    if not _lam(step[0]):
        return
    body = step[0][0]  # y = 0, x = 1, input clock = 2
    if not _app(body):
        return
    inner = body[1] if body[0] == 0 else body
    if (_app(inner) and inner[0] == (1, 1)
            and _app(inner[1]) and _word(inner[1], 0)):
        return "self-copy"
    K = ((1,),)
    if body in ((0, (0, (1, K))), (0, ((1, K), 0)), ((0, 0), (1, K))):
        return "K-probe"
    if _word(body[0], 2) and body[1] == ((2, (0, 0)),):
        return "constant-tail"
    # Two laws from note 09 with a product of outer clocks.
    v = body[1]
    if (body[0] == 0 and _app(v) and v[0] == 1
            and _lam(v[1]) and _word(v[1][0], 3)):
        return "reset"
    if _word(body[0], 2) and v == (1, (1,)):
        return "neutral-power"


def classify(t):
    proof = rule(t)
    if proof:
        return "excluded" if proof == "self-copy" else "primitive"
