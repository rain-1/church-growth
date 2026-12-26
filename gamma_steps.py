"""Finite Veblen notations for notes 220–222. No giant numerals.

An ordinal below the small Veblen ordinal is a tuple of atoms in descending
order. Each atom is its tuple of arguments, highest slot first. Concatenate
only aligned sums. phi() removes leading zeros and absorbs fixed points.
"""

from functools import cache


ZERO = ()
ONE = ((ZERO,),)


def pad(atom, n):
    return (ZERO,) * (n - len(atom)) + atom


@cache
def compare(a, b):
    """Compare two normal forms by the first different summand."""
    for u, v in zip(a, b):
        if u == v:
            continue
        n = max(len(u), len(v))
        left, right = pad(u, n), pad(v, n)
        k = next(i for i in range(n) if left[i] != right[i])
        if compare(left[k], right[k]) < 0:
            return -1 if all(compare(t, (v,)) < 0 for t in left[k+1:]) else 1
        return 1 if all(compare(t, (u,)) < 0 for t in right[k+1:]) else -1
    return (len(a) > len(b)) - (len(a) < len(b))


def phi(*args):
    """Apply a finitary Veblen function to normal arguments."""
    if not args:
        raise ValueError("need at least one argument")
    while len(args) > 1 and not args[0]:
        args = args[1:]
    # Only the last nonzero argument can equal the whole value. Compare
    # its own spelling with the strict prefix preceding that argument.
    k = next((i for i in reversed(range(len(args))) if args[i]), None)
    if (k is not None and len(args[k]) == 1
            and all(compare(a, args[k]) < 0 for a in args[:k])):
        atom = args[k][0]
        n = max(len(args), len(atom))
        for a, b in zip(pad(args, n)[:n - len(args) + k], pad(atom, n)):
            if a != b:
                if compare(a, b) < 0:
                    return args[k]
                break
    return (args,)


def theta(m):
    """theta(1) = epsilon_0, theta(2) = Gamma_0."""
    if m < 1:
        raise ValueError("need a positive slot")
    return phi(ONE, *((ZERO,) * m))


def step(a, x):
    """One exact predecessor or fundamental-sequence step at x >= 2."""
    if not a or x < 2:
        raise ValueError("need a positive notation and x >= 2")
    prefix, atom = a[:-1], a[-1]
    b = atom[-1]
    if b and b[-1:] != ONE:
        return prefix + phi(*atom[:-1], step(b, x))
    if len(atom) == 1:
        return prefix + (phi(b[:-1]) * x if b else ZERO)
    k = max(i for i, t in enumerate(atom[:-1]) if t)
    row = atom[k]
    m = len(atom) - k - 1
    successor = row[-1:] == ONE
    lower = row[:-1] if successor else step(row, x)
    if b:
        seed = phi(*atom[:-1], b[:-1]) + ONE
    else:
        seed = ONE if successor and m == 1 else ZERO
    for _ in range(x if successor else 1):
        seed = phi(*atom[:k], lower, seed, *((ZERO,) * (m - 1)))
    return prefix + seed


def labels(n):
    """Gamma approximant, simultaneous feedback label, arity approximant."""
    if n < 0:
        raise ValueError("negative input")
    small = feedback = ZERO
    for _ in range(n):
        small = phi(small, ZERO)
        feedback = phi(feedback, feedback)
    return small, feedback, theta(n + 1)


def show(a):
    if not a:
        return "0"
    if all((t,) == ONE for t in a):
        return str(len(a))
    return " + ".join("phi(" + ",".join(map(show, args)) + ")" for args in a)


if __name__ == "__main__":
    print("n | Gamma_0[n] | feedback | small Veblen[n]")
    for n in range(5):
        print(n, *map(show, labels(n)), sep=" | ")
