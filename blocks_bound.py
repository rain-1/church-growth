"""Conditional size certificates by descent on operator height. Note 170."""
import ait_import
from proof37 import homogeneous
from symbolic import I, app, lam


def descending(body):
    """0=argument, 1=previous block, 2=numeral parameter.

    The output categories are static below the builder, below the maximum,
    or potentially as high as the operand. See the two passes in note 170.
    """
    def below(t, offset=0):
        if type(t) == int:
            return t in (offset + 1, offset + 2)
        if t == I:
            return True
        if app(t):
            return all(below(u, offset) for u in t)
        # K v or R v with v static
        if lam(t):
            u = t[0]
            return below(u, offset + 1) or (
                app(u) and u[0] == 0 and below(u[1], offset + 1)
            )
        return False

    def mark(t):
        if t == 0:
            return 2
        if below(t):
            return 0
        if not app(t):
            raise ValueError
        left, right = map(mark, t)
        if right == 2:
            if left != 0:
                raise ValueError
            return 2
        return 1

    try:
        return mark(body) == 1
    except ValueError:
        return False


def towers(term):
    """Use any number of numerical applications on exit, and I as a probe."""
    def value(t):
        if homogeneous(t) or t == I:
            return True
        if lam(t) and t[0] == 1:  # K applied to the input numeral
            return True
        if not app(t):
            return False
        head, seed = t
        h = head
        while app(h) and homogeneous(h[0]):
            h = h[1]
        if h != head and lam(h) and lam(h[0]) and descending(h[0][0]):
            return value(seed)
        return value(head) and value(seed)

    return lam(term) and value(term[0])


def term(s):
    return ait_import.compile_term(ait_import.parse(s))


# Structural matches for the separate derivations in notes 170 and 171.
# Expand named abbreviations at parse time, never eta-contract them.
def named(s):
    return term(s.replace("D", r"(\x.x x)").replace("I", r"(\x.x)")
                .replace("Z", r"(\x\y.y)").replace("K", r"(\x\y.x)"))


LEMMAS = {
    named(r"\n.n (\b\c.c b c) n D n"): "right-duplicate",
    named(r"\n.n (\b.b (\c\d.d (c d))) n n n"): "commuting",
    named(r"D (\a\b.a (b a a Z))"): "zero-orbit",
    named(r"D (\a\b.a b (b (a b a)))"): "two-clocks",
    named(r"D (\a\b.a b a (\c.b) I)"): "six-columns",
    named(r"\n.(\b.b (b (\c.b))) (n (\b\c.b c I))"): "erase-I",
    named(r"\n.n (\b\c.b (\d\e.d (c e)) c) n"): "successor-left",
    named(r"\n.n (\b\c.b (\d\e.c (d e)) c) n"): "successor-right",
}
SHAPE = named(r"\n.n n n n (\b\c.b c c) (\b.n)")


# The updater shape, rather than a verdict on numericality, controls growth.
LEMMAS.update({
    named(r"\n.n (\b\c.c b (\d\e\f.d)) (\b.n) n"): "double-constant",
    named(r"\n.n (\b.b b (\c.c (b c))) (\b.n) n"): "oracle-word",
    named(r"\n.n (\b.b b (\c.c b c)) (\b.n) n"): "triangular",
    named(r"\n.n (\b\c\d.b d (d d)) n n n"): "ignored-square",
    named(r"\n.n (\b\c\d.d (b d) d) n n n"): "ignored-iterate",
    named(r"\n.n (\b\c\d.d b d d) n n n"): "ignored-return",
    named(r"(\a.a a a) (\a\b\c.c a c c c)"): "ignored-power",
    named(r"\n.n (\b.b (\c\d.d (b d))) n n n"): "constant-builder",
    named(r"D (\a\b.a b (a (a b) a))"): "square-clock",
    named(r"D (\a\b.b (a (\c\d.a) b) b)"): "two-projections",
    named(r"D (\a\b.b a (\c.c b c) b)"): "moving-right",
    named(r"D (\a\b.b a b (a I) b)"): "fixed-right",
})

for body in ("d (c d)", "c (d d)", "d c d", "c d d"):
    LEMMAS[named(r"\n.n (\b\c.b (\d." + body + ")) n n n")] = "precompose"

TRAP = named(r"\n.n (\b\c.c (c (\d.b) c)) n n n")
TRAP_ITERATED = named(r"\n.n (n (\b\c.c (c (\d.b) c)) n) n")


def rejection(f):
    if f == SHAPE:
        return "one-binder", 2
    if lam(f) and app(f[0]) and homogeneous(f[0][1]):
        head = f[0][0]
        if not app(head):
            return
        if homogeneous(head[0]):
            tower = head[1]
        elif homogeneous(head[1]):
            tower = head[0]
        else:
            return
        if (app(tower) and homogeneous(tower[1]) and tower[0] == TRAP[0][0][0][0]):
            return "growing-power", 3


def eta(t):
    from symbolic import free, replace
    if type(t) == int:
        return t
    t = tuple(map(eta, t))
    if lam(t) and app(t[0]) and t[0][1] == 0 and not free(t[0][0]):
        return replace(t[0][0], 0)
    return t


def certificate(f):
    """Fixed-row bound conditional on literal numericality, or None."""
    from tier35 import simplify
    from word_bound import prove
    g = simplify(f)
    for target, v in (("original", f), ("reduct", g)):
        if prove(v):
            return "word-" + target
        if towers(v):
            return "height-" + target
        u = eta(v)
        if u != v and prove(u):
            return "eta-word-" + target
    return LEMMAS.get(f)
