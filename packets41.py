"""Recognize three orders of the same arguments. Notes 138–142."""

import coupled41
from arithmetic import KM, I, M
from balance41 import split
from levels41 import height
from proof37 import homogeneous
from symbolic import lam


def packet(a, b, c):
    # X (λa b. ...), open in X=0 and M=1 outside the two binders.
    return (0, ((((a, b), c),),))


def decide(g):
    if not lam(g):
        return
    for (counts, step, seed), args in split(g[0]):
        if seed not in (M, KM):
            continue
        delay = int(seed == KM)
        h3 = height(counts, 3, 6, 4) - delay
        if step == packet(0, 1, 2) and h3 >= 3:
            return "no", "packet-odd", 3, ()
        if step == packet(0, 2, 1):
            # The first use needs level (1021-1)/2. The checker
            # establishes the offset identity for all larger levels.
            base, rows = coupled41.certificate()
            if base <= 510 and dict(rows).get((0, 512), False) is None:
                return "no", "packet-coupled", 4, (base, 512)
        if step in (packet(1, 0, 2), packet(1, 0, 3)):
            if not args and delay:
                return "no", "packet-triple", 3, ()
            if (
                len(args) >= 2
                and args[0] in (I, KM, M)
                and all(homogeneous(a) for a in args[1:])
            ):
                return "yes", "packet-triple", 2, ()
            if counts == [M, M] and delay and args == [M]:
                return "yes", "packet-square", 3, ()
        if step == packet(0, 1, 3):
            if not args and h3 % 4 == 2:
                return "no", "packet-four", 3, ()
            if (
                len(args) >= 2
                and args[0] in (I, M)
                and args[1] == M
                and all(homogeneous(a) for a in args[2:])
            ):
                return "yes", "packet-four", 2, ()
        if (
            step == packet(0, 3, 1)
            and height(counts, 2, 6, 4) - delay == 2
            and args == [M, M]
        ):
            return "no", "packet-fixed", 2, ()
