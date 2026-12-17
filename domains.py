"""Sound partial-domain proofs. See reports/05-first-failure.md."""
import blc
from positive import free


def pump(f, budget=80):
    """Prove no full normal form on ANY closed operand by head reduction."""
    if free(f):
        raise ValueError("closed input required")
    stack = [-1]  # arbitrary operand, never inspected
    seen = {}
    opened = 0
    t = f
    for step in range(budget):
        todo = [t, *stack]
        for _ in range(4000):
            if not todo:
                break
            u = todo.pop()
            if type(u) == tuple:
                todo.extend(u)
        if todo:
            return None
        while type(t) == tuple and len(t) == 2:
            stack.append(t[1])
            t = t[0]
        if type(t) == int:
            return None
        args = tuple(reversed(stack))
        for old, depth, start in seen.get(t, ()):
            if args == old or (depth == opened and args[:len(old)] == old):
                return start, step, opened-depth, len(args)-len(old)
        seen.setdefault(t, []).append((args, opened, step))
        if not stack:
            opened += 1
            stack.append(-2)  # rigid binder, distinct from the input
        t = blc.subst(t[0], stack.pop())


def simplify(t):
    """One bottom-up pass of identity contractions in any context."""
    if type(t) == int:
        return t
    if len(t) == 1:
        return (simplify(t[0]),)
    f, x = map(simplify, t)
    return x if f == (0,) else (f, x)


def nowhere(f):
    for term in (f, simplify(f)):
        head = blc.run(term, limit=80, nodes=4000)
        if head.status in ("loop", "pump"):
            return head.start, head.steps, 0, head.growth
        try:
            p = pump(term)
        except RecursionError:
            continue
        if p:
            return p


def iterated_bottom(f):
    # lambda n. n U, where U has no weak head on its own.
    if type(f) != tuple or len(f) != 1:
        return False
    body = f[0]
    if type(body) != tuple or len(body) != 2 or body[0] != 0 or free(body[1]):
        return False
    return blc.run(body[1]).status in ("pump", "loop")


def copies(t):
    """Recognize lambda x. x x ... x with at least two occurrences."""
    if type(t) != tuple or len(t) != 1:
        return False
    body = t[0]
    n = 1
    while type(body) == tuple and len(body) == 2 and body[1] == 0:
        body = body[0]
        n += 1
    return body == 0 and n >= 2


def powered(t):
    return type(t) == tuple and len(t) == 2 and t[0] == 0 and copies(t[1])


def cutoff(f):
    """Return (first failure, rule) when the domain is exactly [0,k)."""
    if nowhere(f):
        return 0, "head"
    if iterated_bottom(f):
        return 1, "bottom"
    if len(f) == 1 and type(f[0]) == tuple and len(f[0]) == 2:
        it, seed = f[0]
        if (copies(it) and powered(seed)) or (powered(it) and copies(seed)):
            return 1, "self"
        if (type(it) == tuple and len(it) == 2 and it[0] == 0
                and type(it[1]) == tuple and len(it[1]) == 1 and powered(it[1][0])):
            if seed == 0:
                return 2, "numeral-seed"
            k = 0
            while type(seed) == tuple and len(seed) == 1:
                k += 1
                seed = seed[0]
            if k and seed == k-1:
                return k+1, "projection"
    # Independent proofs for the 25-bit frontier.
    import families
    special = families.endless(f)
    if special:
        return 0, special
    reduced = families.erase(f)
    if reduced != f and nowhere(reduced):
        return 0, "erase-head"
    if families.positive_diverges(f):
        import normal_size
        try:
            normal_size.stack((f, ((0,),)), 3000)
        except (normal_size.Limit, RecursionError):
            pass
        else:
            return 1, "collision"
    import orbits
    proof = orbits.cutoff(f)
    if proof:
        return proof
    u = orbits.reduct(f)
    if u is not None:
        # Only recurse on a lambda, which cannot itself be a root redex.
        p = cutoff(u) if len(u) == 1 else orbits.cutoff(u)
        if p:
            return p[0], "root-" + p[1]
    import closure
    import traps
    import frontier29
    return closure.cutoff(f) or traps.cutoff(f) or frontier29.cutoff(f)
