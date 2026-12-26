"""Sharp growth windows and running-record comparisons for rank 157839678.

Notes 214–216. A comparison describes two infinite tails. Its two signs
need not agree. Bounds refer to Church indices before the affine size map.
"""
import argparse
from dataclasses import dataclass
from functools import cache

import blc
import feedback_ladder
import mutual41
import tromp_ladder
from symbolic import D, app, lam

SOURCE = mutual41.SOURCE
SWAP = (((1, 0), (0, 1)),)  # λb.a b (b a), just inside λa
RANK = 157839678


def relabel(t, old, new):
    """Change the sole allowed leaf in a nonempty application tree."""
    if t == old:
        return new
    if not app(t):
        raise ValueError("expected an application tree in the input alone")
    return relabel(t[0], old, new), relabel(t[1], old, new)


def program(q=0):
    """Insert a tree Q(m) for M in F a = a M (T a)."""
    return ((D, (((0, relabel(q, 0, 1)), SWAP),)),)


def row_window(u):
    """Strict finite-row bounds on one Y call at an even index u >= m.

    The upper argument is max(6,u). The lower argument is u. Note 214.
    """
    if type(u) is not int or u < 2 or u % 2:
        raise ValueError("expected a positive even numeral index")
    h = u * (u + 1)
    return h + 1, h + 5


def triple_window(u):
    """F_5 call budget on an odd index u >= m, note 215."""
    if type(u) is not int or u < 3 or not u % 2:
        raise ValueError("expected an odd numeral index at least three")
    triples = u * (u + 1) // 3
    return triples, 2 * triples + 2


def valid_diagonal(step, cutoff=96):
    """Check the two short paths used in the lower bound. See note 214."""
    for h in range(1, cutoff + 1):
        a = step(h, h)
        if a != 0 and step(h, a) != 0:
            return False
        if step(h, step(h, 0)) != 0:
            return False
    return True


def margins(x):
    """Degree <= 6 polynomial slacks for the loop budgets, notes 214–215.

    x >= 6. The two-call rule absorbs up to (x+1)^6 lower calls.
    """
    h = x * (x + 1)
    budget = (x + 1)**6
    return {
        "top column": budget - 2*(1 + (x+1)*h + h + h*(2*h+1)),
        "one odd step": budget - 20*(x+1)**2,
        "two B runs": budget - (2*x*(1+h)+2),
        "triple": budget - (2*(x+1)+5),
        "even seed": x**3 - (h+5) - 1,
        "odd seed": 3*x**3 - (2*h+6) - 1,
    }


def newton(values):
    """Coefficients of a polynomial in binomial(x-start, i)."""
    while values:
        yield values[0]
        values = [b-a for a, b in zip(values, values[1:])]


def budgets():
    rows = [margins(x) for x in range(6, 13)]
    return all(min(newton([r[key] for r in rows])) >= 0 for key in rows[0])


@cache
def certificate():
    """Finite hypotheses only. The inductions are in notes 209 and 214–216."""
    return (program() == SOURCE and
            mutual41.prove(SOURCE) == ("yes", "swapped-application") and
            valid_diagonal(mutual41.step) and budgets())


def recognize(t):
    """Return a strict input clock. Refuse when Q(C_0) is I."""
    if not (lam(t) and app(t[0]) and t[0][0] == D and lam(t[0][1])):
        return None
    body = t[0][1][0]
    if not (app(body) and body[1] == SWAP and app(body[0]) and body[0][0] == 0):
        return None
    try:
        q = relabel(body[0][1], 1, 0)
    except ValueError:
        return None
    clock = tromp_ladder.tree(q)
    # TreeClock.accepts_zero is the implication bit: True denotes I, False C_0.
    if clock and not clock.accepts_zero and certificate():
        return clock
    return None


@dataclass(frozen=True)
class Window:
    row: str
    left: int
    right: int
    source_input: int


def window(n, *, record=True):
    """Consecutive reference inputs enclosing the index, for the original S."""
    if type(n) is not int or n < 2:
        raise ValueError("inputs zero and one give the input itself")
    if record:
        n -= n % 2
    return Window("7" if n % 2 else "omega+1", n+1, n+2, n)


@dataclass(frozen=True)
class Race:
    """Sign of the left record minus the right record, by input parity."""
    even: int
    odd: int
    start: int | None = None  # None means eventual, no effective cutoff supplied
    before: tuple = ()  # certified signs starting at two, before the parity rule

    def sign_at(self, n):
        if type(n) is not int or n < 0:
            raise ValueError("expected a natural input")
        if n < 2:
            return 0
        if n - 2 < len(self.before):
            return self.before[n - 2]
        if self.start is None or n < self.start:
            return None
        return self.odd if n % 2 else self.even

    def reverse(self):
        return Race(-self.even, -self.odd, self.start, tuple(-s for s in self.before))

    def __str__(self):
        result = {1: "left wins", -1: "right wins", 0: "tie"}
        start = "eventually" if self.start is None else f"from {self.start}"
        prefix = "".join(f"at {n} {result[s]}, " for n, s in enumerate(self.before, 2))
        return (f"{prefix}{start} {result[self.even]} on even inputs, "
                f"{result[self.odd]} on odd inputs")


def compare(left, right):
    """Compare strict running maxima. At least one side must be a swapped tree."""
    a, b = recognize(left), recognize(right)
    if a and b:
        d = a.compare(b)
        return Race(d, d, 2 if not d else None)
    if b:
        result = compare(right, left)
        return result.reverse() if result else None
    if not a:
        return None
    feedback = feedback_ladder.recognize(right)
    if feedback:
        k, q = feedback
        threshold = max(6, a.leaves, q.leaves)
        if k == 1 and a.leaves == 1:
            return Race(1, -1, 2 if q.leaves == 2 else threshold)
        d = 1 if k <= 1 else -1
        return Race(d, d, threshold)
    clocks = tromp_ladder.clocks(right)
    if clocks and tromp_ladder.strict(clocks):
        if left == SOURCE and right == tromp_ladder.program():
            return Race(-1, -1, 3, (1,))
        return Race(-1, -1, max(6, a.leaves))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", nargs="*", help="one or two closed BLC programs")
    args = parser.parse_args()
    if len(args.terms) > 2:
        parser.error("expected at most two programs")
    if len(args.terms) == 2:
        print(compare(*map(blc.parse, args.terms)) or "unsupported")
        return
    t = blc.parse(args.terms[0]) if args.terms else SOURCE
    clock = recognize(t)
    if not clock:
        print("unsupported")
        return
    print(len(blc.encode(t)), blc.encode(t))
    print("Strict. Clock leaves:", clock.leaves)
    print("Record at 2k and 2k+1, k >= 1, m = Q(2k): F[omega+1](m+1) < record < F[omega+1](m+2)")
    print("Odd argument m = Q(2k+1) >= 3: F[7](m+1) < raw index < F[7](m+2)")
    for name, other in [("37-bit feedback", feedback_ladder.program(1)),
                        ("41-bit feedback", feedback_ladder.program(2)),
                        ("41-bit transformer", tromp_ladder.program())]:
        print("Left vs", name, "—", compare(t, other))


if __name__ == "__main__":
    main()
