"""Exact weak-head cost of a forced Church result. See note 185."""
from typing import NamedTuple

from atlas import numeral
from symbolic import I, app


class Cost(NamedTuple):
    head: int
    copies: int

    @property
    def forced(self):
        return self.head + self.copies


def measure(m, *, limit=2_000_000):
    """Trace a closed M applied to two distinct free atoms.

    Count left-spine contractions and move past each unary head F. This is
    an observation of M F X. It does not certify M's literal numeral shape.
    """
    t, env = m, ()
    stack = [(-2, ()), (-1, ())]
    steps = count = 0
    for _ in range(limit):
        if type(t) is int:
            if t >= 0:
                t, env = env[t]
            elif t == -1 and len(stack) == 1:
                count += 1
                t, env = stack.pop()
            elif t == -2 and not stack:
                return Cost(steps, count)
            else:
                raise ValueError("unexpected rigid head or arity")
        elif app(t):
            stack.append((t[1], env))
            t = t[0]
        elif stack:
            steps += 1
            env = (stack.pop(),) + env
            t = t[0]
        else:
            raise ValueError("unexpected lambda")
    raise TimeoutError("no verdict")


if __name__ == "__main__":
    from epsilon import program
    import blc

    for n in range(3):
        m = program("original"), numeral(n)
        cost = measure(m)
        concrete = blc.run(((m, I), numeral(n)), limit=cost.forced + 1, nodes=200000)
        if concrete.status != "halt" or concrete.steps != cost.forced:
            raise ValueError((cost, concrete))
        print(f"n={n}   head={cost.head}   copies={cost.copies}   forced={cost.forced}")
