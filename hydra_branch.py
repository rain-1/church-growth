"""A finite launch of the request-dependent Buchholz branch. See report 533.

These certificates use the same raw moves, trimming and fan lemma as
hydra_buchholz. check_buchholz replays them using application expressions.
"""
import buchholz as b
import check_buchholz as checker
import hydra_buchholz as h
import hydra_stack as hs
from hydra_projection import M, S, append


def generator(i):
    """Q_i, with a single spare at depth 3 of Q_i V."""
    if type(i) is not int or i < 1:
        raise ValueError("positive index required")
    branch = h.chain(i + 1, 2, hs.leaf(i + 1))
    return i, (append(branch, S),)


def observe(tree):
    return h.chain(0, 3, tree)


def launch(n, height=None, zeros=None):
    """Project X_h M M M onto (M^[zeros] Q_(h-4)) M M M."""
    height = n if height is None else height
    zeros = n if zeros is None else zeros
    if type(height) is not int or height < 5 or type(n) is not int or n < 2:
        raise ValueError("need height >= 5 and n >= 2")
    if type(zeros) is not int or zeros < 0:
        raise ValueError("need a nonnegative number of zeros")
    i = height - 4
    before = hs.initial(height, 3)
    p = h.Proof(before, n, 2, record=True)
    p.raw(3)
    p.trim(4, hs.leaf(height-1))
    p.raw(4)
    p.trim(5, hs.leaf(height-2))
    p.raw(5)
    p.raw(7)
    p.fan(6, 3)
    q = generator(i)
    p.trim(4, append(q[1][0], S))
    p.fan(5, zeros+1)
    target = append(q, *((M,)*zeros))
    p.trim(3, target)
    checker.verify(before, observe(target), p.log, n, 2)
    return p


def branch_code(i, x):
    """Ready list for B_i[x], at ceiling i-1, with a compact final unit."""
    if type(x) is not int or x < 2:
        raise ValueError("need x >= 2")
    z = h.Block(0, (), 0)
    for _ in range(x):
        z = h.Block(i-1, (z,))
    code = (h.Block(0, (z,)),)
    if h.value(code) != b.step(b.diagonal(i), x):
        raise ValueError("unexpected first branch")
    return code


def project(n, x, operand=M, i=None):
    """Compile and independently verify Q_i V -> list(B_i[x]) V.

    Restrict finite checks to x justified by the visible budget. The paper
    gives the general argument when x <= nu(V) without computing nu(V).
    """
    if type(n) is not int or n < 2:
        raise ValueError("need n >= 2")
    i = n-4 if i is None else i
    q = generator(i)
    if not (type(x) is int and 2 <= x <= max(n**n, len(operand[1]))):
        raise ValueError("request outside visible budget")
    k = i+x+1
    before = hs.apply(q, operand)
    p = h.Proof(before, n, 2, record=True)
    p.fan(3, k)
    chunk = q[1][0][0], q[1][0][1][:-1]
    d = 1
    for remaining in reversed(range(k)):
        p.raw(d+3)
        p.trim(d, h.chain(i, 5, (i, (chunk,)*remaining)))
        d += 5

    code = branch_code(i, x)
    frames, _ = h.path(code, i-1)
    # path stops just before the compact unit 1[S].
    p.trim(1, h.spine(frames[1:], h.chain(1, 2, S)))
    p.fan(len(frames)+2, 2)
    p.up(frames, len(frames))
    shown = h.listing(code, i-1)
    p.trim(1, shown)
    checker.verify(before, hs.apply(shown, operand), p.log, n, 2)
    return p


def audit():
    for n in (5, 6, 7, 8, 12):
        start = launch(n)
        print(f"n={n}  launch {dict(start.counts)}")
        for x in (2, n, n+1):
            operand = append(M, S, M) if x == n+1 else M
            p = project(n, x, operand)
            print(f"  B_{n-4}[{x}]  k={n-4+x+1}  {dict(p.counts)}")
            # Exercise the next limit transition on the newly generated code.
            code = branch_code(n-4, x)
            first = p.tree
            old = len(p.log)
            following = p.project(code, n-5, x)
            if h.value(following) != b.step(b.step(b.diagonal(n-4), x), x):
                raise ValueError("wrong second branch")
            checker.verify(first, p.tree, p.log[old:], n, 2)

    # The 87-bit launch has height 16 at base two. Its spare can fund 15 zeros.
    for z in (2, 15):
        p = launch(2, height=16, zeros=z)
        print(f"87 bits, {z} zeros", dict(p.counts))
    print("B_12[3]", dict(project(2, 3, M, i=12).counts))

    # At base two, nu(M) = 4 cannot pay for x=7. Earlier children can.
    v = append(M, *((M,)*7))
    p = project(2, 7, v, i=3)
    print("base 2, seven waiting children", dict(p.counts))
    for run in (lambda: launch(2, height=16, zeros=16),
                lambda: project(2, 7, M, i=3),
                lambda: project(2, 2, M, i=20),
                lambda: checker.verify(hs.apply(generator(3), M), p.tree,
                                       p.log, 2, 2)):
        try:
            run()
        except ValueError:
            continue
        raise AssertionError("unfunded or altered projection accepted")
    print("15 first and second branches, 1 waiting-operand case, 4 rejections passed")


if __name__ == "__main__":
    audit()
