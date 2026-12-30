"""Exclude numerical scores on a whole tail by finite head reduction. Note 487."""
from collections import defaultdict
from functools import cache

from negative42 import free


class Unknown(Exception):
    """A possible hit, a lost operand, or resource exhaustion."""


# Configurations are (closure depth, stack block size, prefix, suffix, budget).
# A negative block size means discard overflow, declining if it is needed.
POLICIES = (
    (2, 2, 0, 3, 2500), (3, 2, 0, 3, 2500), (3, 2, 3, 2, 2500),
    (4, 2, 0, 4, 2500), (5, 2, 1, 4, 2500), (6, 3, 0, 5, 2500),
    (7, 3, 1, 4, 2500), (8, 2, 0, 5, 2500), (2, -5, 0, 4, 2500),
    (3, -6, 0, 4, 2500), (3, -6, 2, 3, 2500), (5, -8, 1, 4, 2500),
    (2, 1, 0, 2, 15000), (2, 1, 1, 0, 15000),
    (3, 2, 2, 4, 15000), (4, 2, 2, 3, 15000),
)


def trace(term, depth, width, prefix, suffix, budget):
    """Return a checked state count if no C_n with n >= prefix+suffix scores.

    The input term must be closed. An inconclusive run raises Unknown.
    """
    if free(term) or width == 0 or min(depth, budget) < 1 or min(prefix, suffix) < 0:
        raise ValueError("expected closed program and valid graph parameters")
    sealed = False

    def require(test):
        if not test:
            raise ValueError("incomplete closure of head graph")

    ids, nodes = {}, [(None, ())]
    vals, uses = defaultdict(set), defaultdict(set)
    tails, need = defaultdict(set), defaultdict(set)
    todo = []

    def node(t, env):
        key = (t, env)
        if key not in ids:
            require(not sealed)
            ids[key] = len(nodes)
            nodes.append(key)
        return ids[key]

    @cache
    def trim(i, d):
        if not i or not d:
            return 0
        t, env = nodes[i]
        return node(t, tuple(trim(j, d-1) for j in env))

    def close(t, env):
        if type(t) is int:
            require(env[t] != 0)
            return env[t]
        live = free(t) if type(t) is tuple else ()
        env = tuple(a if j in live else 0 for j, a in enumerate(env))
        k = node(t, tuple(trim(a, depth-1) for a in env))
        if env not in vals[k]:
            require(not sealed)
            vals[k].add(env)
            for pair in uses[k]:
                todo.append((k, *pair, env))
        return k

    def visit(i, stack, tail):
        if not stack and tail:
            if tail is True:
                raise Unknown
            if i not in need[tail]:
                require(not sealed)
                need[tail].add(i)
                for before in tails[tail]:
                    visit(i, tail[0], before)
            return
        if width < 0 and len(stack) > -width:
            stack, tail = stack[:-width], True
        if width > 0 and len(stack) > width:
            block = (stack[1:], bool(tail))
            if tail not in tails[block]:
                require(not sealed)
                tails[block].add(tail)
                for h in need[block]:
                    visit(h, block[0], tail)
            stack, tail = stack[:1], block
        if (stack, tail) not in uses[i]:
            require(not sealed)
            uses[i].add((stack, tail))
            todo.extend((i, stack, tail, v) for v in vals[i])

    def repeat(k, x):
        for _ in range(k):
            x = 1, x
        return x

    # Free-variable analysis sees both f and x in this reserved marker.
    loop = (-1, (1, 0))
    num = ((repeat(prefix, loop),),)
    stop, more = repeat(suffix, 0), (1, loop)

    def start():
        visit(close(term, ()), (close(num, ()), close("f", ()), close("x", ())), False)

    def transfer(head, stack, tail, env):
        a = nodes[head][0]
        if a == "x":
            if not stack and not tail:
                raise Unknown
        elif a == "f":
            if len(stack) == 1 and not tail:
                visit(stack[0], (), False)
        elif a == loop:
            visit(close(stop, env), stack, tail)
            visit(close(more, env), stack, tail)
        elif len(a) == 2:
            args = (close(a[1], env),) + stack
            visit(close(a[0], env), args, tail)
        elif stack:
            visit(close(a[0], (stack[0],) + env), stack[1:], tail)

    try:
        start()
        steps = 0
        while todo:
            steps += 1
            if steps > budget:
                raise Unknown
            transfer(*todo.pop())

        # Recheck the initial configuration and all implications against
        # the frozen sets. No new nodes, addresses, uses or tails may appear.
        sealed = True
        start()
        for block, heads in need.items():
            require(tails[block])
            for i in heads:
                for before in tails[block]:
                    visit(i, block[0], before)
        for i, pairs in uses.items():
            require(vals[i])
            for stack, tail in pairs:
                for env in vals[i]:
                    transfer(i, stack, tail, env)
        return steps
    finally:
        trim.cache_clear()


def search(term):
    """First sufficient parameters and checked state count. None means open."""
    for settings in POLICIES:
        try:
            return settings, trace(term, *settings)
        except (Unknown, RecursionError):
            continue
