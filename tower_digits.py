"""Three independent readouts for the last common index at input two. Note 272."""
from functools import cache


def stable(digits):
    """The index lies deep on the orbit of f(x)=2^(x^(2^x))."""
    if not 1 <= digits <= 65535:
        raise ValueError('the proof uses 1 through 65535 digits')
    m = 4 * 5**digits
    x = 65536  # f(2)
    for _ in range(digits):
        x = pow(2, pow(x, pow(2, x, m), m), m)
    # The answer vanishes modulo 2^digits.
    return (x * pow(2**digits, -1, 5**digits) % 5**digits) * 2**digits


class Counts:
    """Keep small counts exactly and larger counts by their decimal suffix."""
    def __init__(self, digits):
        if digits < 1:
            raise ValueError(digits)
        self.mod = 10**max(2, digits)
        self.cut = 4 * digits + 64

    def pack(self, x):
        return x if x < self.cut else self.cut + (x-self.cut) % self.mod

    def power(self, x, y):
        if x == 1:
            return 1
        if x < self.cut and y < self.cut.bit_length():
            return self.pack(x**y)
        return self.cut + (pow(x, y, self.mod)-self.cut) % self.mod

    def iterate(self, step, x, count, half=False, shift=0):
        """Use exponent count//divisor + shift only when the orbit justifies it."""
        div = 2 if half else 1
        if count % div or count//div + shift < 0:
            raise ValueError('invalid count')
        steps = count//div + shift
        limit = self.cut//div + shift if count >= self.cut else steps
        path, seen = [], {}
        while True:
            i = len(path)
            if count < self.cut and i == steps:
                return x
            if x in seen:
                a = seen[x]
                period = i-a
                if count >= self.cut and (a > limit or self.mod % (div * period)):
                    raise ValueError('orbit does not certify the count')
                return path[a+(steps-a) % period]
            if i > 2 * self.cut:
                raise ValueError('no short orbit found')
            seen[x] = i
            path.append(x)
            x = step(x)


def direct(digits, height=4):
    """Evaluate X_height C_2 C_2 by the actual body b a b a, with no formulas."""
    if not 0 <= height <= 4:
        raise ValueError(height)
    c = Counts(digits)
    m = (0, 2)

    @cache
    def apply(u, v):
        i, p = u
        j, q = v
        if i == 0:
            return j, c.power(q, p) if j == 0 else c.pack(q*p)
        if p > 1:
            return c.iterate(lambda b: apply((i, 1), b), v, p)
        a = m if i == 1 else (i-1, 1)
        return apply(apply(apply(v, a), v), a)

    try:
        index, answer = apply(apply((height, 1) if height else m, m), m)
        if index:
            raise ValueError('non-numerical')
        return answer % 10**digits
    finally:
        apply.cache_clear()


def recurrence(digits):
    """Evaluate the arithmetic recurrence of note 272 in the same quotient."""
    c = Counts(digits)
    power, it = c.power, c.iterate

    def f(x):
        return power(2, power(x, power(2, x)))

    @cache
    def q(x):
        return it(f, x, x)

    @cache
    def a(p):
        return it(f, 2, c.pack(p + 65535))

    def beta(p):
        return a(c.pack(p * a(p)))

    def g(x):
        return beta(q(x))

    e = beta(1)
    r = q(it(g, e, e, half=True, shift=-1))

    @cache
    def b(p):
        return it(g, beta(r), p, half=True, shift=-1)

    def w(x):
        v = it(g, x, x, half=True)
        return b(c.pack(v * b(v)))

    try:
        return it(w, 2, w(2), half=True) % 10**digits
    finally:
        for func in (q, a, b):
            func.cache_clear()


def check(digits):
    x = stable(digits)
    if x != direct(digits) or x != recurrence(digits):
        raise ValueError('readouts disagree')
    return f'{x:0{digits}d}'


if __name__ == '__main__':
    import sys
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 80
    print(check(d))
