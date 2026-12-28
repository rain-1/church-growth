"""Optional discovery of a strict application table. Reports 410 and 414.

Install z3-solver for discovery only. Replay of a frozen table needs no Z3.
"""
import argparse
import z3

from eager49 import compile_table, free, prefix, relevant
from verify_61 import closed, parse, require, step


def synthesize(t, n, timeout, *, root=False):
    """Seek a zero for t t through label 1, or for t directly in root mode."""
    require(closed(t) and relevant(t), "closed non-erasing operand required")
    require(3 <= n <= 10, "label count")
    solver = z3.Solver()
    solver.set(timeout=timeout, random_seed=0)
    sort = z3.IntSort()
    table = z3.Function("apply", sort, sort, sort)
    dom = range(1, n)
    top = n-1

    def le(a, b):
        solver.add(z3.Or(a == 0, a == b, b == top))

    for a in range(n):
        solver.add(table(a, 0) == 0, table(0, a) == 0)
    for a in dom:
        for b in dom:
            solver.add(table(a, b) >= 0, table(a, b) < n)
            if a != top:
                le(table(a, b), table(top, b))
    if not root:
        solver.add(table(1, 1) == 0)
    labels = {}

    def value(u, env):
        if isinstance(u, int):
            return env[u]
        if len(u) == 2:
            return table(value(u[0], env), value(u[1], env))
        captured = tuple((i, env[i]) for i in free(u))
        key = u, captured
        if key in labels:
            return labels[key]
        f = z3.Int("label" + str(len(labels)))
        labels[key] = f
        solver.add(f > 0, f < n)
        for x in dom:
            body = value(u[0], {1: x, **{j+1: v for j, v in captured}})
            le(body, table(f, x))
        return f

    solver.add(value(t, {}) == (0 if root else 1))
    if solver.check() != z3.sat:
        return None
    model = solver.model()
    code = "".join(str(model.eval(table(i, j))) for i in range(n) for j in range(n))
    require(compile_table(code)(t if root else (t, t)), "independent table check")
    return code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blc", help="closed BLC source")
    parser.add_argument("--root", action="store_true", help="target the first relevant core directly")
    parser.add_argument("--max-states", type=int, default=6)
    parser.add_argument("--timeout", type=int, default=3000, help="milliseconds per table size")
    args = parser.parse_args()
    if args.root:
        core = prefix(args.blc)
        require(core, "no relevant core found")
        t = core[0]
    else:
        pair = step(parse(args.blc))
        require(len(pair) == 2 and pair[0] == pair[1], "expected self-application")
        t = pair[0]
    for n in range(3, args.max_states+1):
        if code := synthesize(t, n, args.timeout, root=args.root):
            print(code)
            return
    print("unknown")


if __name__ == "__main__":
    main()
