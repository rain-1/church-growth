"""First descent of the 41-bit R and a compiler for exact F rows. Notes 483–488, 597 and 606.

Coefficients are constant first, as in landmarks.py. Steps start at zero.
Neither counting nor seeking a row requires evaluating the growth function.
"""

import argparse

import blc
from omega_ladder import operator

S = ((((1, ((2, 1), 0)),),),)  # λm f x. f (m f x)
V = operator(1)                  # λg x. x g x
H = operator(2)                  # λh f y. y h f y


def coefficients(row):
    a = tuple(row)
    if not a or any(type(c) is not int or c < 0 for c in a):
        raise ValueError("expected nonnegative integer coefficients")
    end = len(a)
    while end > 1 and not a[end - 1]:
        end -= 1
    return a[:end]


def budgets(row):
    """Bounds on minimum source lengths beating F_row eventually. Notes 488, 597 and 606.

    Assumes the published census. Each column asks for a single program.
    """
    a = coefficients(row)
    if len(a) < 2:
        raise ValueError("the threshold table starts at omega")
    # Cantor comparison by length, then descending coefficients.
    key = len(a), a[::-1]
    if a == (0, 1):
        return dict(unrestricted=(29, 29), total=(29, 29), strict=(33, 33))
    if a == (1, 1):
        return dict(unrestricted=(33, 33), total=(33, 33), strict=(37, 37))
    if key <= (2, (2, 0)):
        total = (34, 34) if a == (0, 2) else (33, 34)
    elif key <= (2, (4, 0)):
        total = (37, 39)
    else:
        total = (37, 41)
    if key <= (3, (1, 1, 0)):
        unrestricted = (33, 33)
    elif a == (1, 1, 1):
        unrestricted = (37, 37)
    else:
        unrestricted = (37, 41)
    strict = 39 if len(a) == 2 and a[1] == 1 else 41
    return dict(unrestricted=unrestricted, total=total, strict=(strict, strict))


def first_input(row):
    """First n >= 2 visiting row *strictly below* the start of R's descent."""
    a = coefficients(row)
    n = max(2, len(a) + 1)
    lower = False
    for c in a:
        n = max(n, c + int(lower))
        lower |= c > 0
    return n


def count(n):
    """Proper descendants on R's initial branch, including zero."""
    if type(n) is not int or n < 2:
        raise ValueError("the descent requires an integer n >= 2")
    return (n**n - 1) // (n - 1)


def position(n, row):
    """Zero-based step on the initial branch or None if absent."""
    top = count(n)
    a = coefficients(row)
    if len(a) == n and a[-1] == 1 and not any(a[:-1]):
        return 0
    if n < first_input(a):
        return None
    rank, weight = 0, 1
    for c in a:
        rank += c * weight
        weight = n * weight + 1
    return top - rank


def at_step(n, step):
    """Inverse of position. Greedy division works even for digit n."""
    weight = count(n)
    if type(step) is not int or not 0 <= step <= weight:
        raise ValueError("step outside the descent")
    remaining = weight - step
    high = []
    while weight:
        digit, remaining = divmod(remaining, weight)
        high.append(digit)
        weight //= n
    return coefficients(reversed(high))


def program(row):
    """Compile the exact reference F_row as closed BLC syntax, *not* R's E_row."""
    result = S
    rule = V
    for copies in coefficients(row):
        for _ in range(copies):
            result = rule, result
        rule = H, rule
    return result


def diagonal():
    """λm. m H V S m computes the reference F[omega^omega]."""
    return (((((0, H), V), S), 0),)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=6)
    parser.add_argument("--row", help="constant first, e.g. 5,3,2")
    parser.add_argument("--blc", action="store_true", help="print the inlined reference program for a small --row")
    parser.add_argument("--step", type=int, help="0 for the starting row")
    args = parser.parse_args()
    if args.blc and args.row is None:
        parser.error("--blc needs --row")
    n = args.n
    try:
        below = count(n)
        print(f"R({n}) starts at omega^{n-1}")
        print(f"{below:,} rows below the start, {below-n-1:,} nonconstant")
        print(f"{n**(n-1)+1:,} distinct values along the branch")
        if args.step is not None:
            print(f"step {args.step} coefficients = {at_step(n, args.step)}")
        if args.row is not None:
            row = coefficients(map(int, args.row.split(",")))
            print(f"first input strictly below the start = {first_input(row)}")
            print(f"step on this branch = {position(n, row)}")
            if len(row) >= 2:
                for rule, (lo, hi) in budgets(row).items():
                    bound = str(lo) if lo == hi else f"{lo}..{hi}"
                    print(f"bits to beat F row ({rule}) = {bound}")
            size = 24 + sum((17 + 25*j)*c for j, c in enumerate(row))
            print(f"inlined F row length = {size} bits")
            if args.blc:
                print(blc.encode(program(row)))
    except RecursionError:
        parser.error("row too deep to encode recursively, retry without --blc")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
