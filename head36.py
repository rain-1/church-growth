"""Certify a repeating fragment of weak head reduction. See note 50."""
from symbolic import app, replace, small
from tier35 import reduce_pass


def tidy(t, fuel=32):
    original = t
    for _ in range(fuel):
        if not small(t, 300):
            break
        u = reduce_pass(t)
        if u == t:
            return t
        t = u
    return original


def pump(term, limit=60):
    """Return (entry, exit, number of old operands read, net gain), or None.

    On closed pure terms only. Every rewrite of a pending operand is forward
    beta. The part below the low-water mark can be replaced by any stack.
    """
    stack = []
    history = []
    for end in range(limit):
        while app(term):
            stack.append(term[1])
            term = term[0]
        if not stack or not small(term, 500):
            return
        stack = [tidy(x) for x in stack]
        for start, (old, args, floor) in enumerate(history):
            read = len(args) - floor
            if old == term and len(stack) >= len(args) and stack[-read:] == args[floor:]:
                return start, end, read, len(stack) - len(args)
        history.append([term, stack[:], len(stack)-1])
        operand = stack.pop()
        for state in history:
            state[2] = min(state[2], len(stack))
        term = replace(term[0], operand)
