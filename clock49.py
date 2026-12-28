"""Report 412. Find induction steps for the double-square clock in row 70.

An edge is a directed beta reduction, a descent to a subterm, or one
of the two explicitly supplied hypotheses. Variable x is opaque.
"""
from collections import deque
from csv import DictReader
from pathlib import Path
from verify_61 import app, encode, parse, require
from eager49 import relevant
from hits49 import D

U, I, X, Z = "U", "I", "x", "z"


def P(t):
    return (t,)


def L(t):
    return P(t), I


A = P(I), P(U)
T = P(A)


def head(t):
    args = []
    while isinstance(t, tuple) and len(t) == 2:
        t, a = t
        args.append(a)
    if t == U and args:
        a = args.pop()
        v = a, app(a, I, P(a))
    elif t == I and args:
        v = args.pop()
    elif t == X and args and args[-1] == I:
        args.pop()
        v = L(A)  # hypothesis x I ->* P_A I
    elif isinstance(t, tuple) and len(args) >= 2:
        a, b = args.pop(), args.pop()
        v = t[0], (b, (b, a))
    else:
        return None
    return app(v, *reversed(args))


def paths(t, goal, allow_subterm):
    queue = deque([(t, "")])
    seen = set()
    while queue and len(seen) < 15000:
        t, path = queue.popleft()
        if t == goal:
            return path
        if t in seen or len(path) >= 32:
            continue
        seen.add(t)
        if v := head(t):
            queue.append((v, path+"h"))
        if isinstance(t, tuple) and len(t) == 2:
            a, b = t
            if allow_subterm:
                if a == X:
                    # Only at the root, never under an enclosing application.
                    queue.append(((b, I), path+"c"))
                queue.append((a, path+"l"))
                queue.append((b, path+"r"))
            if v := head(b):
                queue.append(((a, v), path+"a"))
    return None


def check():
    with (Path(__file__).parent / "results/probe49.tsv").open() as stream:
        row = list(DictReader(stream, delimiter="\t"))[69]
    p = ((app(3, (1, (1, 2))),),)
    u = ((1, app(1, (1,), p)),)
    source = ((D, u),)
    require(parse(row["blc"]) == source and encode(source) == row["blc"], "row 70")
    require(relevant(source[0]), "lambda-I")
    for start, goal, descend in [
        ((U, U), (U, A), False),
        ((U, A), (U, (P(U), (P(U), T))), True),
        ((U, (P(U), Z)), (U, Z), True),
    ]:
        path = paths(start, goal, descend)
        require(path and path.startswith("h"), "launch")
        print("launch", path)

    # Try placements of a new constant and an argument. Prove the two
    # hypotheses for the new member, plus the base and general returns.
    for name, f in [("P(x)", P), ("P(I) x", lambda x: (P(I), x)),
                    ("I (P(x))", lambda x: (I, P(x))), ("P(x) I", L)]:
        proof = [paths((f(t), I), L(A), False) for t in (T, X)]
        proof += [paths((f(t), Z), (Z, I), True) for t in (T, X)]
        if not all(proof):
            continue
        returns = [paths((U, t), (U, f(t)), True) for t in (T, X)]
        if all(r and r.startswith("h") for r in returns):
            print("constructor", name, *proof, *returns)
            return name


if __name__ == "__main__":
    require(check() == "P(x) I", "inductive constructor")
