"""Report 409. Finite tests of the exact padding on the identity input."""
from collections import Counter
from itertools import product

from aha49 import H, recurrent
from verify_61 import M, app, require

I = (1,)


def spell(w):
    # Replacing a syntactic square S(t) by M t merely expands one beta step.
    t = 1
    for letter in reversed(w):
        t = (H if letter == "H" else M, t)
    return (t,)


def pads(w):
    """None means the uniform divergence case. Intended for small words."""
    if "H" not in w:
        return 2**len(w)
    pieces = w.split("H")
    if len(pieces) not in (2, 3) or (len(pieces) == 3 and pieces[2]):
        return None
    a, b = (2**len(x) for x in pieces[:2])
    if len(pieces) == 2:
        return (2*a)**b - 2*a + 1
    return (2*a)**(2*b) - 4*a - 3*a*b + 3


def read_pads(t, limit=2000000):
    """Read the entire normal form when it is a single chain of binders
    ending in the innermost variable. No arithmetic summaries are used.
    """
    s, env = [], ()
    depth = 0
    for _ in range(limit):
        if isinstance(t, int):
            if t < 0:
                require(t == -depth and not s, "normal form is not a padded I")
                return depth-1
            t, env = env[t-1]
        elif len(t) == 2:
            s.append((t[1], env))
            t = t[0]
        else:
            if not s:
                depth += 1
                s.append((-depth, ()))
            env = (s.pop(),) + env
            t = t[0]
    raise ValueError("normalization budget")


def main():
    categories = Counter()
    for n in range(10):
        for letters in product("HS", repeat=n):
            w = "".join(letters)
            p = pads(w)
            require((p is None) == recurrent(w), w)
            require(p is None or p >= 0, "negative prediction")
            if p is None:
                categories["recurrent"] += 1
            elif p > 10000:
                categories["large"] += 1
            else:
                got = read_pads(app(H, spell(w), I))
                require(got == p, (w, p, got))
                categories["checked"] += 1
    print(categories)
    require(pads("HH") == 0 and pads("HSH") == 9, "boundary examples")


if __name__ == "__main__":
    main()
