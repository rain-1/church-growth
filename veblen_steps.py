"""Small ordinal witnesses for notes 217–219. No fast-growing values.

A notation is a tuple of atoms (j, argument), representing their sum in
descending order. Only use + for already aligned sums. phi() absorbs
fixed points. certify() is a sufficient test for the specific descent
lemmas, not an ordinal comparison algorithm or a formal proof checker.
"""

ZERO = ()
ONE = ((0, ZERO),)


def rank(a):
    return a[0][0] if len(a) == 1 else 0


def phi(j, a):
    return a if rank(a) > j else ((j, a),)


def iterate(f, t, a):
    for _ in range(t):
        a = f(a)
    return a


def step(a, x):
    """One exact predecessor or fundamental-sequence step, x >= 2."""
    if not a or x < 2:
        raise ValueError("need a positive ordinal and x >= 2")
    j, b = a[-1]
    prefix = a[:-1]
    if b and b[-1:] != ONE:
        return prefix + phi(j, step(b, x))
    if not j:
        return prefix + (phi(0, b[:-1]) * x if b else ZERO)
    seed = phi(j, b[:-1]) + ONE if b else ONE
    return prefix + iterate(lambda c: phi(j - 1, c), x, seed)


def advance(j, b):
    """The lower action of g_j on a code with label b."""
    if not j:
        return phi(0, b)
    return phi(j, phi(0, phi(0, b)) if b else ZERO) + ONE


def peel(j, a):
    """phi_j(a) descends safely to a for these tower arguments (note 217)."""
    if rank(a) > j:
        return True
    b = a
    while len(b) == 1 and b[0][0] == j and b != ONE:
        b = b[0][1]
    # The last step to a successor is safe only at row zero.
    return (a != b or j == 0) and b[-1:] == ONE and (
        b == ONE or rank(b[:-1]) > j
    )


def certify(a, b, x):
    """Try to witness a safe x-descent a ->* b. Inputs must be normal."""
    if x < 2:
        raise ValueError("need x >= 2")
    if a == b or (b and a[:len(b)] == b):
        return True
    if not a:
        return False
    if len(a) > 1:
        if b and a[0] == b[0]:
            return certify(a[1:], b[1:], x)
        # Discard the whole nonempty tail while retaining the first summand.
        return certify(a[:1], b, x)
    if a == ONE:
        return not b
    j, arg = a[0]
    if rank(b) >= j and len(b) == 1:
        end = b if rank(b) > j else b[0][1]
        if certify(arg, end, x):
            return True
        # The descent to 1 stays below the next common fixed point.
        if end == ONE and certify(arg, phi(j, ZERO) + ONE, x):
            return True
    if peel(j, arg) and certify(arg, b, x):
        return True
    # Use one actual step at a limit argument. Avoid expanding enormous
    # successor runs that cannot be handled by the shortcuts above.
    if arg and arg[-1:] != ONE and step(a, x) == b:
        return True
    return False
