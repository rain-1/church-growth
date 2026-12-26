"""Small, exact hereditary Goodstein and Hardy checks for note 184.

An ordinal below epsilon_0 is a tuple of exponents in nonincreasing order
with multiplicities, recursively represented the same way. Zero is ().
"""
import argparse


def hereditary(m, base):
    if base < 2 or m < 0:
        raise ValueError("expected base >= 2 and a nonnegative integer")
    digits = []
    i = 0
    while m:
        m, d = divmod(m, base)
        if d:
            digits.extend([hereditary(i, base)] * d)
        i += 1
    return tuple(reversed(digits))


def read(t, base, *, bits=4096):
    """Substitute a finite base. Decline a giant expansion without building it."""
    if base < 2:
        raise ValueError("expected base >= 2")
    value = 0
    for power in t:
        e = read(power, base, bits=bits)
        if e * (base.bit_length() - 1) >= bits:
            raise OverflowError("number exceeds bit budget")
        value += base ** e
        if value.bit_length() > bits:
            raise OverflowError("number exceeds bit budget")
    return value


def branch(t, x):
    """The x-th fundamental sequence entry at a limit in Cantor normal form."""
    if not t or not t[-1] or x < 0:
        raise ValueError("expected a limit ordinal and nonnegative index")
    e = t[-1]
    if not e[-1]:
        return t[:-1] + (e[:-1],) * x
    return t[:-1] + (branch(e, x),)


def pred(t, x):
    """One Hardy successor step with all preceding limit steps at x."""
    if not t or x < 1:
        raise ValueError("expected a positive ordinal and positive index")
    while t[-1]:
        t = branch(t, x)
    return t[:-1]


def tower(height):
    """Return τ_height in a space linear in the height."""
    if height < 0:
        raise ValueError("negative tower height")
    t = ((),)
    for _ in range(height):
        t = (t,)
    return t


def length(m, base=2, *, limit=100):
    """Bounded comparison of ordinary rebasing against the ordinal algorithm."""
    if limit < 0:
        raise ValueError("negative step budget")
    t = hereditary(m, base)
    for steps in range(limit):
        if not t:
            return steps
        base += 1
        m = read(t, base) - 1
        t = pred(t, base)
        if hereditary(m, base) != t:
            raise ArithmeticError("differing Goodstein and Hardy states")
    if t:
        raise TimeoutError("no verdict")
    return limit


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("--base", type=int, default=2)
    parser.add_argument("--limit", type=int, default=100)
    args = parser.parse_args()
    try:
        print(length(args.m, args.base, limit=args.limit))
    except (ValueError, OverflowError, TimeoutError, RecursionError) as err:
        parser.exit(1, str(err) + "\n")
