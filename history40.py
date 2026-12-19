"""Count list-machine transitions after the numeral has exposed F_i. Note 89."""


def direct(i):
    """Literal left-to-right execution. The stack holds the subscripts of S."""
    if i < 1:
        raise ValueError("expected a positive subscript")
    stack = list(range(i - 1))
    steps = 0
    j, constant = i, False
    while stack:
        arg = stack.pop()
        steps += 1
        if constant:  # S_j S_arg -> X_j
            constant = False
        elif j == 0:  # I S_arg -> S_arg
            j, constant = arg, True
        else:  # X_j S_arg -> X_arg W_(j-2)
            stack.extend(range(j - 1))
            j = arg
    return steps, ("S" if constant else "X", j)


def count(i):
    """Exact cost of F_i, without constructing its argument lists."""
    if i < 1:
        raise ValueError("expected a positive subscript")
    if i == 1:
        return 0
    k = i // 2
    if i % 2 == 0:
        return 3 * 2**k - 4
    return (25 * 2 ** (k - 1) - (-1) ** (k - 1)) // 3 - 4
