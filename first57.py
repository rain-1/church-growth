"""Report 471. Quotient evaluator for closed application trees with a ternary kernel."""
import csv
from functools import lru_cache
from pathlib import Path
from verify_61 import M, app, closed, encode, parse, require, step

HERE = Path(__file__).resolve().parent


class Limit(Exception):
    pass


def quotient(t, kernel, bound=6000):
    # Descriptions in this proof only. Each is a tuple of an opcode and
    # zero or more handles to other descriptions.
    vals = []
    used = 0

    @lru_cache(None)
    def value(*data):
        if len(vals) >= bound:
            raise Limit
        vals.append(data)
        return len(vals)-1

    def pay():
        nonlocal used
        used += 1
        if used > bound:
            raise Limit

    def walk(v, args):
        if v == M:
            return value("M")
        if v == kernel:
            return value("T")
        if isinstance(v, int) and 1 <= v <= len(args):
            return args[-v]
        if isinstance(v, tuple) and len(v) == 2:
            return apply(walk(v[0], args), walk(v[1], args))
        raise Limit

    @lru_cache(None)
    def apply(u, x):
        pay()
        op, *args = vals[u]
        if op == "R":
            read(x)
            return u
        args.append(x)
        if op == "M" and len(args) == 2:
            return apply(args[0], apply(args[0], x))
        if op == "T" and len(args) == 3:
            return walk(kernel[0][0][0], args)
        return value(op, *args)

    @lru_cache(None)
    def read(v):
        pay()
        if vals[v][0] != "R":
            read(apply(v, value("R")))

    require(closed(t) and closed(kernel) and
            len(kernel) == len(kernel[0]) == len(kernel[0][0]) == 1, "syntax")
    try:
        read(walk(t, ()))
    except (Limit, RecursionError):
        return None
    return used

BODIES = {
    0: (1, (2, (3, M))),
    3: app(1, (2, 3), M),
    5: (1, (2, (M, 3))),
    49: app(2, 3, M, 1),
    54: app(2, M, 1, 3),
    59: app(2, M, 3, 1),
    86: (3, app(M, 2, 1)),
    88: app(3, (M, 2), 1),
}


def source(t):
    return ((app(1, 1),), ((1, (1, t)),))


def check():
    with (HERE/"results/orders60.tsv").open(encoding="utf-8") as file:
        records = list(csv.DictReader(file, delimiter="\t"))
    for i, (rule, b) in enumerate(BODIES.items(), 1):
        row = records[i-1]
        t = (((b,),),)
        q = source(t)
        bits = encode(q)
        require(len(bits) == 57 and parse(bits) == q and bits == row['source'] and
                row['rule'] == str(rule), "ledger")
        # A A -> A(A T) -> (A T)((A T) T), then reduce both A T.
        a = q[1]
        s = t, (t, t)
        require(step(step(step(q))) == app(a, t, ((a, t), t)) and
                step((a, t)) == s, "common opening")
        if rule in (49, 59):
            from relay49 import lift
            c = ((app(1, 2, M) if rule == 49 else app(1, M, 2),),)
            require(b == (lift(c[0][0]), 1), "extra binder")
            print(i, rule, "beta expansion", encode(source(c)))
        elif rule in (0, 5, 86, 88):
            n = quotient((s, (s, t)), t)
            require(n == {0:1596, 5:252, 86:366, 88:361}[rule], "quotient proof")
            print(i, rule, "quotient", n)


if __name__ == "__main__":
    check()
