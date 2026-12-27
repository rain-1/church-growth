"""Inductive arithmetic tables for reversal towers, notes 203 and 204.

A prediction is a conjecture until verify() has discharged every dependency.
The special rule for inputs 8 modulo 12 is used only up to height n**n.
"""
from functools import lru_cache


class Outside(Exception):
    pass


def require(condition):
    if not condition:
        raise Outside


def pack(x):
    require(x >= 1)
    return x if x < 12 else 12 + x % 12


# A flat height is a nonnegative int. A moving height is i + stride*t,
# t >= 0. Most proofs use stride three. Note 280 also uses six.
def moving(i):
    require(i > 0)
    return (i,)


def shift(i, delta=0):
    return i if type(i) is int else i[0] + delta


def slide(i, delta):
    return i if type(i) is int else moving(i[0] + delta)


class Reversals:
    """Fix the base numeral class n. X_0 is M, X_{i+1} b = b X_i."""

    def __init__(self, n, cut=24, *, stride=3):
        require(stride in (3, 6))
        self.n = n
        self.cut = cut
        self.stride = stride
        self.agenda = set()
        self.checked = set()
        self.concrete = lru_cache(maxsize=30000)(self.concrete)
        self.predict = lru_cache(maxsize=30000)(self.predict)

    def X(self, i):
        return i, 1 if i else self.n

    def power(self, p, k):
        i, a = p
        if not k:
            raise Outside
        return i, pack(a*k if i else a**k)

    def unfold(self, a, b, call):
        i,k = a
        if i == 0:
            return self.power(b, k)
        child = self.X(i-1 if type(i) is int else moving(i[0]-1))
        seen = {}
        for r in range(k if k < 12 else 25):
            if b in seen:
                j = seen[b]
                period = r-j
                require(k < 12 or (j <= 12 and 12 % period == 0))
                return list(seen)[j+(k-j) % period]
            seen[b] = r
            b = call(b, child)
        require(k < 12)
        return b

    def concrete(self, a, b):
        return self.unfold(a, b, self.concrete)

    def predict(self, a, b):
        batch = a,b
        if self.n in (8,20):
            # In this branch tag 16 has the stronger lower bound n**n.
            require(a[1] in (1,self.n,16) and b[1] in (1,self.n,16))
            require(not (a==(0,self.n) and b[0] and b[1]==self.n))
            if a[0]==1 and a[1]!=1 and b[1]==1 and type(b[0]) is tuple:
                return (0,16)  # six-append lemma, proved simultaneously

        if all(type(i) is int for i,_ in batch):
            return self.concrete(a,b)
        m = max(i[0] for i,_ in batch if type(i) is tuple)
        h = self.cut + (m-self.cut) % self.stride
        d = h-m
        row = tuple((slide(i,d),k) for i,k in batch)
        require(all(shift(i)<=h for i,k in row))
        self.agenda.add(row)
        def sample(offset):
            return self.concrete(*((shift(i,offset),k) for i,k in row))
        i,k = sample(0)
        j,l = sample(self.stride)
        require(k==l and j in (i,i+self.stride))
        if i==j:
            p = i,k
        else:
            p = moving(i-d),k
        for offset in range(-d,0,self.stride):
            require(sample(offset)==(shift(p[0],offset+d),k))
        return p

    def verify(self):
        if self.n in (8,20):
            # Auxiliary conclusions used to prove the six-append lemma.
            for j in range(1,self.cut+self.stride):
                i = j if j<self.cut else moving(j)
                if j%3==0:
                    require(self.predict((i,16),self.X(i)) == (0,16))
                if j%3!=1:
                    target = 0 if j%3==2 else (i-1 if type(i) is int else slide(i,-1))
                    require(self.predict((i,16),self.X(0)) == (target,16))
        while self.agenda:
            row = self.agenda.pop()
            if row in self.checked:
                continue
            self.checked.add(row)
            require(len(self.checked)<5000)
            a,b = [(slide(i,self.stride),k) for i,k in row]
            v = self.unfold(a,b,self.predict)
            require(v==self.predict(a,b))
        return len(self.checked)

    def clear(self):
        self.concrete.cache_clear()
        self.predict.cache_clear()


def probe(calc, block, z):
    """Append I, Z or K M to a reversal power."""
    i,k = block
    if not i:
        return z
    child = calc.X(i-1 if type(i) is int else slide(i,-1))
    seen = {}
    for r in range(k if k < 12 else 25):
        if z in seen:
            j = seen[z]
            period = r-j
            require(k < 12 or (j <= 12 and 12 % period == 0))
            return list(seen)[j+(k-j) % period]
        seen[z] = r
        if z == "I":
            z = child
        elif z == "K":
            z = calc.X(0)
        elif z == "Z":
            z = "I"
        else:
            z = calc.predict(z,child)
    require(k < 12)
    return z


def audit(n):
    """A fixed n below 24, then the whole progression n+12t."""
    require(2 <= n < 36)
    calc = Reversals(pack(n))
    X, A = calc.X, calc.predict
    M = X(0)

    def tower(i):
        # This is used on separate expressions, each with a single
        # independent growing height and its integer displacements.
        return X(moving(i) if n>=24 else i)

    def Q(p):
        a = probe(calc,p,"K")
        return M if a=="K" else A(a,M)

    try:
        top = tower(n)
        b = A(top,M)
        p = A(calc.power(top,pack(n)),M)
        i = probe(calc,b,"I")
        z = "Z" if i=="I" else probe(calc,i,"Z")
        require(z=="Z" or isinstance(z,tuple) and z[0]==0)             # 139
        require(A(A(b,b),M)[0]==0)                                    # 224, 158
        require(A(calc.power(top,pack(n)),p)[0]==0)                  # 152
        lower = tower(n-1)
        require(A(A(lower,A(lower,M)),M)[0]==0)                      # 553
        require(Q(p)[0]==0)                                         # 717
        if n==32:
            # At i=n-1 the two possible outcomes of the reset lemma
            # are a numeral or a strong power at i-1. Q accepts both.
            require(Q((slide(top[0],-2),16))[0]==0)
        else:
            require(Q(A(b,M))[0]==0)                                # 724
        square = X(n*n) if n<6 else X(moving(30 + n*n%3))
        power = X(n**n) if n<4 else X(moving(30 + pow(n,n,3)))
        require(Q(A(square,M))[0]==0 and Q(A(power,M))[0]==0)       # 722,723

        # 540, see the odd-height argument for odd inputs from nine.
        def step(y):
            return A(A(y,M),y)

        if n<9 or n%2==0:
            y = tower(2*n-1)
            if n<24:
                for _ in range(n-1):
                    y = step(y)
            elif n==32:
                require(step(y)==(slide(y[0],-3),16))
                for j in range(3,27,3):
                    h = j if j<24 else moving(j)
                    require(step((h,16))==(j-3 if j<24 else slide(h,-3),16))
                # n-1 steps suffice to reach zero from 2n-1.
                y = M
            else:
                y = step(y)
                require(y==step(y))
            require(A(y,M)[0]==0)
        return calc.verify()
    finally:
        calc.clear()


@lru_cache(maxsize=1)
def replay():
    return tuple(map(audit, range(2,36)))


if __name__=="__main__":
    print("Induction rows per input class", replay())
    print("Total", sum(replay()))
