"""Report 421. Discover and replay a self-sustaining block of compositions."""
from functools import lru_cache

import queue49 as q
from verify_61 import app, parse, require, subst
from self49 import spine, small

H = ((app(2, (((3, (2, 1)),),), 1, 2),),)


def deltas(v):
    return [b-a for a, b in zip(v, v[1:])]


def invariant(v, d, r):
    if not v or v[0] < 0:
        return False
    p = v[0]+3
    return (len(v) >= p+2 and all(0 <= j < r for j in deltas(v))
            and v[p]-v[p-1] <= d)


def closes(seed, block):
    """Sufficient condition for all future copies, independent of the program."""
    if len(block) < 3 or block[0] < 0 or min(deltas(block)) < 0:
        return
    d = max(deltas(block))
    r = 1 + d + block[0]
    if len(block) >= r+2 and invariant(seed, d, r):
        return d, r


def prefix(stack, t):
    # Payload identity is sufficient. A missed structural match is harmless.
    out = []
    for k, kind, payload in stack:
        if kind != t[1] or payload is not t[2]:
            break
        out.append(k)
    return out


def advance(s):
    k, op, args = s[0]
    need = {"A": 3, "Q": 4, "j": 1}[op]
    require(k >= 0 and len(s) >= k+1+need, "access beyond known prefix")
    return q.step(s)


def action(t, cap):
    # Fresh opaque terms. Discovery must reach the first without inspecting it.
    f, x, z, w = [(0, letter, ()) for letter in "fxzw"]
    s = [(0, t[1], t[2]), f, x, z, w]
    for j in range(1, cap+1):
        try:
            s = advance(s)
        except (ValueError, KeyError, IndexError):
            return
        if s[0][1] in ("f", "x", "z", "w"):
            if s[:2] == [f, x]:
                return j, prefix(s[2:], z)
            return


def discover(s, budget=300000):
    attempted = {}
    for i in range(budget+1):
        t = s[0]
        if t[1] in ("A", "Q"):
            seed = prefix(s, t)
            if len(seed) >= t[0]+5:
                key = (t[1], id(t[2]))
                if key not in attempted:
                    attempted[key] = t, action(t, budget)
                _, result = attempted[key]
                if result and no_holes(t):
                    steps, exps = result
                    for m in range(3, len(exps)+1):
                        if win := closes(seed[:m], exps[:m]):
                            return i, steps, seed[:m], exps[:m], win
        s = advance(s)


def no_holes(t):
    # Different erased tails may use the same opaque marker. A reusable
    # payload may contain none of these markers.
    todo = [t]
    while todo:
        _, op, args = todo.pop()
        if op not in ("A", "Q", "j"):
            return False
        todo.extend(args)
    return True


def replay(s, cert):
    start, steps, seed, block, bound = cert
    require(0 <= start and steps > 0, "transition counts")
    for _ in range(start):
        s = advance(s)
    t = s[0]
    require(no_holes(t) and prefix(s, t)[:len(seed)] == seed, "initial operator")
    f, x, z, w = [(0, letter, ()) for letter in "fxzw"]
    s = [(0, t[1], t[2]), f, x, z, w]
    for _ in range(steps):
        s = advance(s)
    require(s[:2] == [f, x] and prefix(s[2:], z)[:len(block)] == block,
            "symbolic action")
    require(closes(seed, block) == bound and bound, "cursor")
    return seed, block


@lru_cache(maxsize=1)
def theorem():
    require(H == q.H, "rule source")
    q.check()
    cert = discover(q.S)
    require(cert, "no block found")
    replay(q.S, cert)
    return cert


def prove(bits):
    t = parse(bits)
    for i in range(20):
        if not small(t, 180):
            return
        f, args = spine(t)
        if f == H and args[:2] == [H, H]:
            return i, theorem()[0]
        if type(f) == int:
            return
        t = (app(subst(f[0], args[0]), *args[1:]) if args
             else subst(f[0], -i-1))


def expanded_bits(t):
    """Exact unshared BLC size of a closed queue token."""
    a, overhead = q.raw(costs=True)
    total = 0
    todo = [t]
    while todo:
        k, op, args = todo.pop()
        total += 13*k + {"A": a, "Q": overhead, "j": 2*(len(args)-1)}[op]
        todo.extend(args)
    return total


if __name__ == "__main__":
    from ast import literal_eval
    from pathlib import Path
    from check_feedback49 import read
    from verify_61 import encode
    b = read("probe49")[147]["blc"]
    require(parse(b) == ((app(1, 1, 1),), H), "probe 148")
    require(prove(b)[0] == 1, "launch")
    print(theorem())
    start, _, seed, block, (d, r) = theorem()
    lean = Path(__file__).with_name("Church").joinpath("Cursor.lean").read_text()
    indices = lean.split("def indices : List Nat :=", 1)[1].split("def witness", 1)[0]
    require(seed == block == literal_eval(indices.strip()), "Lean block")
    s = q.S
    for _ in range(start):
        s = advance(s)
    _, op, args = s[0]
    bits = expanded_bits((0, op, args))
    require(expanded_bits(s[0]) == bits + 13*seed[0], "leading B cost")
    print("operator bits", bits, "applied prefix bits",
          len(seed)*bits + 13*sum(seed) + 2*(len(seed)-1))
    require(not closes(seed, block[:-1]), "one short")
    require(not closes(seed, [8, 7] + block[2:]), "negative slope")
    require(not closes(seed[:10], block), "unfunded cursor")
    require(not prove(encode((H, H))), "two copies")
    require(not prove(encode((((1,),), app(H, H, H)))), "eraser")
    # Independent finite test of the cursor update, with no lambda terms.
    v = seed
    for _ in range(2500):
        p = v[0]+3
        v = v[1:p] + [v[p]+a for a in block]
        require(invariant(v, d, r), "lost cursor")
    print("cursor rounds", 2500, "final leading exponent", v[0])
