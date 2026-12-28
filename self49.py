"""Two full-normalization tests from the runtime probe, report 418.

Positive de Bruijn indices. Negative integers are permanently rigid names.
A name can stand for a variable bound by an outer lambda that we opened.
"""
from functools import lru_cache

from eager49 import free, relevant
from verify_61 import app, parse, require, subst

I = (1,)
CODE = "0000000007735537070014170770444701734577077444770700446707777777"


def turn(t):
    return ((app(1, 2, t),),)


def spine(t):
    args = []
    while type(t) == tuple and len(t) == 2:
        t, a = t
        args.append(a)
    return t, args[::-1]


@lru_cache(maxsize=16384)
def stride(h):
    if type(h) != tuple:
        return
    a, b, c = -1001, -1002, -1003
    goal = app(h, a, b, c)
    for _ in range(10):
        f, args = spine(goal)
        if f == a and len(args) == 3 and args[1:] == [c, a]:
            t = c
            for d in range(1, 7):
                t = turn(t)
                if t == args[0]:
                    return d
            return
        if type(f) == int or not args or not small(goal, 200):
            return
        goal = app(subst(f[0], args[0]), *args[1:])


def peel(t):
    i = 0
    while (type(t) == tuple and len(t) == 1 and type(t[0]) == tuple
           and len(t[0]) == 1 and type(t[0][0]) == tuple and len(t[0][0]) == 2
           and t[0][0][0] == (1, 2) and not any(k > 0 for k in free(t[0][0][1]))):
        t = t[0][0][1]
        i += 1
    return i, t


def race(h, args):
    if len(args) < 3 or not (d := stride(h)):
        return
    i, f = peel(args[0])
    j, g = peel(args[2])
    if f == h and i <= j:
        return d, i, j, "left"
    if g == h and i >= j+d:
        return d, i, j, "right"


def small(t, limit):
    todo = [t]
    for _ in range(limit):
        if not todo:
            return True
        u = todo.pop()
        if type(u) != int:
            todo.extend(u)
    return False


def simplify(t):
    if type(t) == int:
        return t
    if len(t) == 1:
        return (simplify(t[0]),)
    f, a = map(simplify, t)
    return a if f == I else (f, a)


def revisit(t, past):
    # A match is exact, with the same rigid names. Positive indices in a
    # stored target are locally bound. They cannot capture any new names.
    todo = [(t, "")]
    while todo:
        u, path = todo.pop()
        if type(u) != int:
            if len(u) == 2 and u in past:
                return past[u], path or "-"
            todo.extend((v, path+str(i)) for i, v in enumerate(u))


def trace(t, clean=True, limit=44, cap=640):
    require(0 < limit <= 1000, 'rigid name budget')
    past = {}
    relevant_core = False
    path = ""
    for i in range(limit):
        if not small(t, cap):
            return
        if clean:
            reduced = simplify(t)
            if reduced != t:
                path += "i"
                t = reduced
        h, args = spine(t)
        if win := race(h, args):
            return "race", path or "-", *win
        if not relevant_core:
            relevant_core = relevant(t)
        if relevant_core:
            if match := revisit(t, past):
                return "cycle", path, *match
            if args:
                past[t] = len(path)
        if type(h) == int:
            return
        if args:
            t = app(subst(h[0], args[0]), *args[1:])
            path += "h"
        else:
            t = subst(h[0], -i-1)
            path += "p"


def search(bits):
    t = parse(bits)
    try:
        return trace(t) or trace(t, False)
    except RecursionError:
        return None


def tower(t, n):
    for _ in range(n):
        t = turn(t)
    return t


if __name__ == "__main__":
    from check_feedback49 import read
    from eager49 import compile_table
    data = {int(r["probe"]): r["blc"] for r in read("open49") if r["family"] == "feedback49"}
    for i, b in data.items():
        if proof := search(b):
            print(i, proof)
    require(search(data[234])[0] == "race", "234")
    require(search(data[272])[0] == "cycle", "272")
    require(compile_table(CODE)(parse(data[290])), "290")
    for d in range(1, 7):
        h = (((app(3, tower(1+2*d, d), 1, 3),),),)
        require(stride(h) == d, "stride")
        for i in range(7):
            for j in range(7):
                left = race(h, [tower(h, i), I, tower(I, j)])
                right = race(h, [tower(I, i), I, tower(h, j)])
                require(bool(left) == (i <= j), "left race")
                require(bool(right) == (i >= j+d), "right race")
    require(peel(((app(1, 2, 1),),))[0] == 0, "capture")
    from hits49 import D
    require(not trace(((I,), (D, D))), "erasing context")
