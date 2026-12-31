"""Finite proof dependencies for the even sector of 37.13772261, report 644.

The classes and induction rules have handwritten proofs. The checker never
assumes a period for the W2 orbit, nor does it run the large concrete counts.
"""
import blc

SOURCE = "0001011000011010000001100101101110110"


def source():
    # m D (lambda a b. b (b m a))
    d = ((0, 0),)
    g = (((0, ((0, 2), 1)),),)
    return (((0, d), g),)


def bare(h, k):
    """W_h W_k. None means a regenerating collision, integer bounds D."""
    assert 1 <= h <= 3 and 1 <= k <= 4
    if k == 1 or h == 2 or h == k:
        return None
    if k == 2:
        return 0
    return k-1


class Table:
    def __init__(self):
        # lower contains h when W_h is known on ordinary data and D_(h-1).
        # U has its own transient argument and output rules.
        self.lower = {1}
        self.cells = set()
        self.collisions = set()

    def repeat(self, j, b):
        """Long iteration of W_j from D_b, returning a bound on D."""
        assert j in self.lower
        if j == 1:
            # At most three drops, then ordinary U dynamics.
            assert b <= 3 and set(range(1, b+1)) <= self.lower
            return 0
        for k in range(j, b+1):
            assert (j, k) in self.cells, (j, k)
        return j-1

    def right(self, h, k):
        """Q_h W_k, stopping at a bare collision."""
        d = bare(h, k)
        if d is None:
            self.collisions.add((h, k))
            return None
        # The safe bare calls use only ordinary data and lower rows through k.
        assert set(range(1, k+1)) <= self.lower
        return self.repeat(h, d)

    def verify(self, i, j):
        """W_i Q_j = W_j^p ((W_j^p M) W_(i-1))."""
        assert i >= 2 and (i, j) not in self.cells
        k = i-1
        assert j in self.lower and k in self.lower
        # The inner result can be an ordinary power, a numeral (j>1),
        # or Q_h with 1 <= h < j. Apply each to W_k.
        inputs = {0}  # ordinary power times W_k gives D_0
        if j > 1:
            inputs.add(k)  # numeral times W_k gives Q_k
        for h in range(1, j):
            outcome = self.right(h, k)
            if outcome is not None:
                inputs.add(outcome)
        for b in inputs:
            assert self.repeat(j, b) <= max(i, j)-1
        self.cells.add((i, j))

    def extend(self, d):
        assert self.lower == set(range(1, d))
        # Ordinary row uses X Q_(d-1), X W_(d-1), already available.
        for j in range(1, d):
            self.verify(d, j)
        self.lower.add(d)
        # Now W_d is closed on D_(d-1). Certify the upper column.
        if d <= 4:
            for i in range(2, d+1):
                self.verify(i, d)


def check():
    assert blc.parse(SOURCE) == source()
    table = Table()
    for d in range(2, 6):
        table.extend(d)
    assert table.cells == {(i, j) for i in range(2, 6) for j in range(1, 5)}
    print("13772261 even: power products", len(table.cells))
    print("bare collisions", sorted(table.collisions))
    print("Closure through W5. Whole source open.")
    return table


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
