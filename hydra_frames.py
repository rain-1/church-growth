"""First-zero returns for the two-copy hydra. See notes 324 and 325.

Indices are listed by zero-head phase, starting with the phase of the
initial positive atom. A zero of phase p+2 leaves copies in a phase-p
frame. The evaluator stops immediately before consuming the target zero.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product

import hydra_stack as hs


def check_indices(indices):
    if len(indices) != 5 or any(type(n) is not int or n < 1 for n in indices):
        raise ValueError("expected five positive numerical indices")


def pure(t):
    return not t[0] and all(map(pure, t[1]))


def zero_order(forest):
    """Hereditarily finite multiset, for a forest of numerical trees."""
    return tuple(sorted((zero_order(t[1]) for t in forest), reverse=True))


@dataclass(frozen=True)
class Rule:
    name: str
    boundaries: tuple
    origin: int = 0

    def phase(self, r):
        return (r-self.origin) % 5

    def well_formed(self, tree, p):
        """Waiting trees only. The active spine can cross a boundary."""
        a, children = tree
        if type(a) is not int or a < 0:
            return False
        if self.name != "sparse":
            if a > 5-p:
                return False
            if p == 4:
                return all(map(pure, children))
        return not children or (
            (p+1) % 5 not in self.boundaries and
            all(self.well_formed(v, (p+1) % 5) for v in children))

    def level(self, p):
        """Nesting depth of a token. The two sorts have different depths."""
        if self.name == "sparse":
            return int(p == 1)
        return 4-p

    def priority(self, p, a):
        if self.name == "sparse":
            return a
        return (5*(4-p) + a if a else 0), ()

    def token(self, t, p):
        """Compare finite multisets by their descending lists."""
        a, f = t
        q = self.priority(p, a)
        if self.name != "sparse" and p == 4:
            return a, zero_order(f)
        depth = self.level(p)
        if not depth:
            if f:
                raise ValueError("expected an atom")
            return q
        return tuple(sorted([lift(q, depth-1)] +
                            [self.token(v, p+1) for v in f], reverse=True))

    def family(self, f, p):
        return tuple(sorted((self.token(v, p) for v in f), reverse=True))

    def weight(self, frames, phase):
        """Cut the four frames into groups and form the outer multiset."""
        if len(frames) != 4 or phase not in range(5):
            raise ValueError("expected four frames and a phase")
        if phase in self.boundaries and frames[-1][1]:
            raise ValueError("first dispatch the waiting children")
        depth = self.level(1)
        blocks = []
        i = 0
        while i < 4:
            p = (phase+i-3) % 5
            a, f = frames[i]
            if p in self.boundaries:
                blocks.append(lift(self.priority(p, a), depth))
                q = p+1
                blocks.extend(lift(self.token(v, q), depth-self.level(q)) for v in f)
                i += 1
                continue
            # Join consecutive slots up to the next boundary.
            end = i
            while end < 3 and (p+end-i+1) % 5 not in self.boundaries:
                end += 1
            if (self.name == "sparse" and i == 2 and p == 1
                    and not f and a < frames[3][0]):
                # A higher bare head arriving from the previous window.
                blocks.append((frames[3][0],))
            else:
                t = frames[end]
                for j in reversed(range(i, end)):
                    t = hs.apply(t, frames[j])
                blocks.append(lift(self.token(t, p), depth-self.level(p)))
            i = end+1
        return tuple(sorted(blocks, reverse=True))


def lift(q, depth):
    for _ in range(depth):
        q = (q,)
    return q


def certify(height, indices):
    """Sufficient tests for a single atom over three numerical arguments."""
    check_indices(indices)
    if type(height) is not int or height < 0:
        raise ValueError("expected a natural height")
    for start in range(5):
        if indices[(start+1) % 5] == indices[(start+4) % 5] == 1:
            return Rule("sparse", (0, 3), start)
    # A shift is allowed only if the atom fits the descending label bounds.
    for start in range(5):
        if indices[(start+1) % 5] == 1 and height <= 5-((-start) % 5):
            return Rule("ladder", (0,), start)
    return None


def extend(parent, child, count):
    if count < 0:
        raise ValueError("negative repeat count")
    return parent[0], parent[1] + (child,)*count


@dataclass(frozen=True)
class Return:
    parent: tuple
    steps: int


class BudgetExceeded(Exception):
    """No conclusion about termination follows from hitting a limit."""


class ImpureCopy(Exception):
    """The guarded calculation stops here. The original run continues."""


class Machine:
    def __init__(self, indices, rule=None, *, limit=1000):
        self.indices = tuple(indices)
        check_indices(self.indices)
        if rule is not None:
            if ((rule.name, rule.boundaries) not in
                    (("sparse", (0, 3)), ("ladder", (0,)), ("guarded", (0,))) or
                    rule.origin not in range(5) or
                    (rule.name != "guarded" and
                     any(self.indices[(rule.origin+p+1) % 5] != 1
                         for p in rule.boundaries))):
                raise ValueError("rule does not apply to these indices")
        self.rule = rule
        self.limit = limit
        self.audit = Counter()

    def charge(self):
        if self.limit <= 0:
            raise BudgetExceeded
        self.limit -= 1

    def first_zero(self, frames, phase):
        """Exact first return, with optional descent checks on every call."""
        if len(frames) != 4 or phase not in range(5):
            raise ValueError("expected four frames and a phase")
        if self.rule is not None:
            for i, t in enumerate(frames):
                if not self.rule.well_formed(t, self.rule.phase(phase+i-3)):
                    raise ValueError("bad initial frames")
        before = self.limit
        result = self._run(*frames, phase, None)
        return Return(result, before-self.limit)

    def _extra(self, parent, residual, zero_phase):
        n = self.indices[zero_phase]
        if (n > 1 and self.rule and self.rule.name == "guarded"
                and self.rule.phase(zero_phase) == 1 and not pure(residual)):
            raise ImpureCopy("a phase-0 residual still has a positive label")
        return extend(parent, residual, n-1)

    def _pure_return(self, parent, u, r):
        """Stop at a pure target's first zero. No ancestor is read."""
        while u[1]:
            f = u[1]
            v = self._pure_return((0, f[:-1]), f[-1], (r+1) % 5)
            self.charge()
            if zero_order(v[1]) >= zero_order(f):
                raise ArithmeticError("numerical forest did not decrease")
            parent = self._extra(parent, v, (r+1) % 5)
            u = v
        return parent

    def _run(self, w, x, y, t, r, bound):
        rule = self.rule
        p = rule.phase(r) if rule else None
        original, parent = t, y
        if rule and p in rule.boundaries:
            # Remove the waiting forest under the caller's bound. Every
            # child replaces one token with a family of smaller tokens.
            while t[1]:
                a, f = t
                v = self._run(x, y, (a, f[:-1]), f[-1], (r+1) % 5, bound)
                self.charge()
                if rule.family(v[1], p+1) >= rule.family(f, p+1):
                    raise ArithmeticError("dispatch did not decrease")
                self.audit["dispatch", p] += 1
                y = self._extra(y, v, (r+1) % 5)
                t = v

        if rule:
            new = rule.weight((w, x, y, t), p)
            if bound is not None and not new < bound:
                raise ArithmeticError(("frame descent", p, new, bound))
            bound = new
            self.audit["charged", p] += 1

        b, f = t
        if f:
            rest = b, f[:-1]
            if rule and rule.name != "sparse" and p == 4:
                u = self._pure_return(rest, f[-1], (r+1) % 5)
            else:
                u = self._run(x, y, rest, f[-1], (r+1) % 5, bound)
            self.charge()
            y1 = self._extra(y, u, (r+1) % 5)
            result = self._run(w, x, y1, u, r, bound)
        elif not b:
            result = y
        else:
            l = hs.leaf(b-1)
            self.charge()
            a = self._run(y, l, l, w, (r+2) % 5, bound)
            self.charge()
            left = self._extra(l, a, (r+2) % 5)
            v = self._run(x, y, left, a, (r+1) % 5, bound)
            self.charge()
            right = self._extra(y, v, (r+1) % 5)
            result = self._run(w, x, right, v, r, bound)

        if rule:
            k = len(parent[1])
            extra = result[1][k:]
            if (result[0] != parent[0] or result[1][:k] != parent[1] or
                    not rule.well_formed(result, (p-1) % 5) or
                    (p not in rule.boundaries and
                     any(rule.token(v, p) >= rule.token(original, p) for v in extra))):
                raise ArithmeticError("invalid return")
        return result


def census(height):
    """One support mask for each choice of phases allowing repetition."""
    counts = Counter()
    for indices in product((1, 2), repeat=5):
        rule = certify(height, indices)
        counts[rule.name if rule else "unknown"] += 1
    return counts


if __name__ == "__main__":
    for h in range(1, 7):
        print("height", h, sorted(census(h).items()))
    for indices in ((5, 1, 5, 5, 1), (5, 1, 5, 5, 5), (5,)*5):
        cert = certify(5, indices)
        print("height 5", indices, cert.name if cert else "unknown")
