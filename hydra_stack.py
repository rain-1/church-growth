"""Finite hydra certificates for Church programs. See notes 315 and 316.

A tree (label, children) denotes an application expression. Append the
operator to the operand's children, visiting the rightmost child first.
"""
from collections import Counter
import random


def leaf(i):
    return i, ()


def apply(op, arg):
    return arg[0], arg[1] + (op,)


def initial(height, depth):
    t = leaf(height)
    for _ in range(depth):
        t = apply(t, leaf(0))
    return t


def at(t, path):
    for i in path:
        if not 0 <= i < len(t[1]):
            raise ValueError("invalid path")
        t = t[1][i]
    return t


def splice(t, path, replacements):
    """Replace one node with a list of siblings, keeping a single root."""
    if not path:
        if len(replacements) != 1:
            raise ValueError("the simulation keeps a single root")
        return replacements[0]
    a, forest = t
    i, *tail = path
    if not 0 <= i < len(forest):
        raise ValueError("invalid path")
    if tail:
        replacements = (splice(forest[i], tail, replacements),)
    return a, forest[:i] + replacements + forest[i+1:]


def head(t):
    path = ()
    while t[1]:
        path += (len(t[1])-1,)
        t = t[1][-1]
    return path


def raw_step(t, depth, copies, n):
    """One exact combinator move, returning tree and outer-numeral increment."""
    path = head(t)
    if not path or min(depth, copies, n) < 1:
        raise ValueError("expected a nontrivial tree and positive parameters")
    b = at(t, path)[0]
    if not b:
        if len(path) == 1:
            return splice(t, path, ()), 1
        a, forest = at(t, path[:-1])
        return splice(t, path[:-1], ((a, forest[:-1]),)*n), 0
    if len(path) < depth:
        raise ValueError("missing arguments to a positive head")
    a, forest = at(t, path[:-depth])
    branch = a, forest[:-1]
    for _ in range(copies):
        branch = apply(branch, leaf(b-1))
    return splice(t, path, (branch,)), 0


def paint(t, depth):
    """Replace every label by the maximum over depth layers starting there."""
    def maximum(s, d):
        if d == 1 or not s[1]:
            return s[0]
        return max(s[0], max(maximum(v, d-1) for v in s[1]))

    if depth < 1:
        raise ValueError("positive depth required")
    return maximum(t, depth), tuple(paint(c, depth) for c in t[1])


def base(t, path):
    """Closest strictly lower ancestor of a positive head."""
    b, children = at(t, path)
    if children or not b:
        raise ValueError("expected a positive leaf")
    for k in reversed(range(len(path))):
        if at(t, path[:k])[0] < b:
            return path[:k]
    raise ValueError("no lower ancestor")


def move(t, action):
    """Check one legal hydra move independently of the unpainted algorithm."""
    op, p, k = action
    a, children = at(t, p)
    if op == "prune" and p:
        return splice(t, p, ())
    if op == "lower" and 0 <= k < a:
        return splice(t, p, ((k, children),))
    if op == "contract" and len(children) == 1 and children[0][0] >= a:
        return splice(t, p, ((a, children[0][1]),))
    if op == "zero" and (a, children) == leaf(0) and len(p) > 1 and k >= 1:
        parent = at(t, p[:-1])
        updated = splice(parent, p[-1:], ())
        return splice(t, p[:-1], (updated,)*k)
    if op == "raise_nest":
        # Note 320. In the copy only, raise roots of earlier siblings
        # of the active path. All changes must stay below the leaf.
        count, changes = k
        if p != head(t) or type(count) is not int or count < 1:
            raise ValueError("nest at the rightmost leaf with positive count")
        v = base(t, p)
        context = a-1, at(t, v)[1]
        path = p[len(v):]
        for q, value in changes:
            if not (0 < len(q) <= len(path) and q[:-1] == path[:len(q)-1]
                    and 0 <= q[-1] < path[len(q)-1]):
                raise ValueError("expected an earlier sibling in the copy")
            prev, forest = at(context, q)
            if type(value) is not int or not prev < value < a:
                raise ValueError("raise strictly below the head")
            context = splice(context, q, ((value, forest),))
        branch = leaf(0)
        for _ in range(count):
            branch = splice(context, path, (branch,))
        return splice(t, p, (branch,))
    if op == "nest" and k >= 1:
        v = base(t, p)
        context = a-1, at(t, v)[1]
        branch = leaf(0)
        for _ in range(k):
            branch = splice(context, p[len(v):], (branch,))
        return splice(t, p, (branch,))
    raise ValueError(("illegal hydra move", action))


def replay(t, actions):
    for action in actions:
        t = move(t, action)
    return t


def certificate(t, depth, copies, n):
    """Compile one raw step into a nonempty legal descent on the painted tree."""
    if copies < depth or depth < 1:
        raise ValueError("each rule must insert at least depth copies")
    old = paint(t, depth)
    if old[0] != 0:
        raise ValueError("unsaturated input tree")
    target = paint(raw_step(t, depth, copies, n)[0], depth)
    return descent(old, target, depth, copies, n)


def descent(old, target, depth, copies, n, *, promote=False):
    """Construct moves between supplied paintings, including note 319 priorities."""
    p = head(old)
    if not at(old, p)[0]:
        return [("prune", p, 0) if len(p) == 1 else ("zero", p, n)]

    r = len(p) - len(base(old, p))
    gap = r - depth
    if gap < 0:
        raise ArithmeticError("paint failed to protect the last arguments")
    surplus = max(0, copies-gap)
    history = []
    current = old

    def emit(op, path, count=0):
        nonlocal current
        action = op, path, count
        current = move(current, action)
        history.append(action)

    def keep_last(path):
        while len(at(current, path)[1]) > 1:
            emit("prune", path+(0,))

    changes = []
    if promote:
        w = p[:-depth]
        residual = at(old, w)[1][:-1]
        new_w = at(target, p+(0,)*copies)
        for j, (src, dst) in enumerate(zip(residual, new_w[1], strict=True)):
            if src[0] < dst[0]:
                changes.append((w[len(base(old, p)):] + (j,), dst[0]))
    if changes:
        emit("raise_nest", p, (surplus+1, tuple(changes)))
    else:
        emit("nest", p, surplus+1)
    here = p
    for _ in range(surplus):
        for _ in range(r-1):
            keep_last(here)
            emit("contract", here)
        keep_last(here)
        here += (0,)
    for _ in range(max(0, gap-copies)):
        keep_last(here)
        emit("contract", here)
    for _ in range(min(copies, gap)):
        keep_last(here)
        here += (0,)
    emit("prune", here+(len(at(current, here)[1])-1,))

    def lower_to(src, dst, path):
        if len(src[1]) != len(dst[1]):
            raise ArithmeticError("wrong shape")
        if src[0] != dst[0]:
            emit("lower", path, dst[0])
        for i, (x, y) in enumerate(zip(src[1], dst[1])):
            lower_to(x, y, path+(i,))

    lower_to(current, target, ())
    if current != target:
        raise ArithmeticError("certificate mismatch")
    return history

def audit(trials=2000, seed=315):
    """Adversarial side branches at every distance from the lower ancestor."""
    rng = random.Random(seed)
    tally = Counter()
    for i in range(trials):
        depth = i % 5 + 1
        copies = depth + i//5 % 4
        gap = (i//20) % (copies+4)
        b = rng.randrange(1, 6)
        # Keep the first depth layers clear. Mark the node immediately
        # below them high to set the exact desired distance to the base.
        t = leaf(b if i % 13 else 0)
        for level in reversed(range(depth + gap)):
            label = 0 if level < depth else rng.randrange(b, b+5)
            branches = []
            for _ in range(rng.randrange(3)):
                def side(h, fuel):
                    return (0 if h < depth else rng.randrange(11),
                            tuple(side(h+1, fuel-1) for _ in range(rng.randrange(3)))
                            if fuel else ())
                branches.append(side(level+1, 2))
            t = label, tuple(branches) + (t,)
        n = rng.randrange(1, 6)
        actions = certificate(t, depth, copies, n)
        if not actions or replay(paint(t, depth), actions) != paint(
                raw_step(t, depth, copies, n)[0], depth):
            raise ArithmeticError(("mismatch at trial", i))
        if actions[0][0] == "nest":
            tally["base" if gap == 0 else "near" if gap < copies else
                  "equal" if gap == copies else "far"] += 1
        tally.update(op for op, _, _ in actions)
    return tally


if __name__ == "__main__":
    print(audit())
