"""Report 438. Literal beta checks for separators of semantic type levels."""
from itertools import product

from check_feedback49 import read
from composition_pilot import check, operator
from relay49 import power
from relay49 import lam, pair
from verify_61 import app, closed, require

I = (1,)


def constant(t, n):
    require(closed(t) and n >= 0, "closed constant")
    for _ in range(n):
        t = (t,)
    return t


def head(t):
    # Krivine stack. In these tests the answer must be a closed subterm
    # so no environment quotation or expansion of the normal form is needed.
    env = ()
    args = []
    for _ in range(1000000):
        if pair(t):
            args.append((t[1], env))
            t = t[0]
        elif lam(t):
            if not args:
                require(closed(t), "expected a closed subterm")
                return t
            env = (args.pop(),)+env
            t = t[0]
        else:
            require(1 <= t <= len(env), "unexpected rigid head")
            t, env = env[t-1]
    raise ValueError("head check budget")


def probes(w):
    b = operator(w)
    witnesses = 0
    for s, extra in product(range(1, 4), (2, 4)):
        n = s+extra
        f = constant(I, n-1)
        # One f, s separate arguments I, then a fresh rigid.
        term = app(power(b, s, f), *([I]*s), 1)
        require(head(term) == constant(I, n-2), "minimum shift")
        witnesses += 1
    # The operand of the shift test is I. Apply the result to f,
    # then probe the resulting power with identities and a rigid.
    a = w.count("a")
    f = constant(I, a+2)
    require(head(app(b, b, I, f, *([I]*a), 1)) == constant(I, a+1),
            "B B cannot have a finite shift")
    for j in range(2, 7):
        g = constant(b, j-1)
        require(head(app(b, g, I, 1)) == constant(b, j-2), "higher level")
    return witnesses+6


if __name__ == "__main__":
    rows = read("permutations49")
    require(len(rows) == 7, "roster")
    for r in rows:
        require(check(int(r["k"]), r["word"]) == r["blc"], "source")
        print(r["word"], probes(r["word"]))
    words = ["".join(w) for n in range(2, 6)
             for w in product("ab", repeat=n) if len(set(w)) == 2]
    print(len(words), "words,", sum(map(probes, words)), "checks")
