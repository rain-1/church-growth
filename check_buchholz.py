"""Replay hydra projections using applications only, independently of the compiler.

Input and edit targets are raw trees. Intern applications as negative
integers so that shared subexpressions remain shared. No project imports.
"""


def verify(before, after, moves, n, copies):
    if n < 2 or type(copies) is not int or copies < 2:
        raise ValueError("unsupported machine")
    pairs, lookup, seen = [None], {}, {}

    def app(f, a):
        key = f, a
        if key not in lookup:
            lookup[key] = -len(pairs)
            pairs.append(key)
        return lookup[key]

    def apply(t, *args):
        for a in args:
            t = app(t, a)
        return t

    def read(tree):
        k = id(tree)
        if k not in seen:
            t, children = tree
            if type(t) is not int or t < 0:
                raise ValueError("expected a natural atom")
            for child in children:
                t = app(read(child), t)
            seen[k] = tree, t
        return seen[k][1]

    def prune(a, b):
        if a == b:
            return True
        while a < 0:
            op, a = pairs[-a]
            if b < 0 and prune(op, pairs[-b][0]):
                b = pairs[-b][1]
        return 0 <= b <= a

    t = read(before)
    for move in moves:
        tag, d, *xs = move
        head, args = t, []
        while head < 0:
            head, operand = pairs[-head]
            args.append(operand)
        args.reverse()
        if type(d) is not int or not 0 <= d <= len(args):
            raise ValueError("depth outside spine")
        if tag == "trim":
            target, = xs
            cut = len(args)-d
            part = read(target)
            if not prune(apply(head, *args[:cut]), part):
                raise ValueError("invalid projection")
            t = apply(part, *args[cut:])
            continue
        if d != len(args) or d < 3:
            raise ValueError("unsaturated or inactive")
        a, b, y, *rest = args
        if tag == "raw" and not xs and head:
            t = apply(y, *((head-1,)*copies), *args)
            continue
        if tag == "raw" and not xs:
            count = n
        elif tag == "fan" and head:
            count, = xs
            if type(count) is not int or count < 1:
                raise ValueError("nonpositive fan")
            width, v = 0, y
            while v < 0:
                width += 1
                v = pairs[-v][1]
            need, power = 0, 1
            while power < count:
                power *= n
                need += 1
            if need > max(width, n**n):
                raise ValueError("third argument cannot pay for fan")
        else:
            raise ValueError("unknown move or missing positive head")
        for _ in range(count):
            b = app(a, b)
        t = apply(b, y, *rest)
    if t != read(after):
        raise ValueError("wrong conclusion")
    return True
