"""Reduced feedback table on a Boolean graph and one odd orbit. Note 244."""
import argparse
from functools import lru_cache
import sys


class Unresolved(Exception):
    pass


class Reduced:
    """B_i = X_(2i), A_i = X_(2i+1). Flags False/True are single/long.

    Use at height h only after checking all smaller heights. R and even
    are Boolean. All other internal outputs are half-indices.
    """

    def __init__(self, parity):
        if parity not in (0, 1):
            raise ValueError(parity)
        self.parity = parity
        # The only stored data are two numericality bits and four odd
        # output indices per pair. All other columns are calculated.
        self.even = lru_cache(None)(self.even)
        self.odd_result = lru_cache(None)(self.odd_result)

    def even(self, i, j, q):
        """B_i applied to B_j^q is numerical."""
        if not i:
            return j == 0
        if not j:
            return True
        r = self.odd_result(j, i-1, q, False)
        s = self.odd_result(i-1, i-1, True, False) if self.R(i-1,j,q) else i-1
        return self.odd_pair(r, s, True, True) == 0

    def R(self, i, j, q=False):
        """Both B_i B_j^q and B_j^q B_i are numerical."""
        return self.even(i,j,q) and (q and j > 0 or self.even(j,i,False))

    def odd_pair(self, i, j, p, q):
        """A_i^p A_j^q returns a block B_t. Give t."""
        if self.R(j,i):
            return 0
        t = self.odd_result(i,j,False,q)
        if not t or not self.R(t,i):
            return 0
        if not p:
            return t
        return i if self.R(i,t,True) else 0

    def odd_result(self, i, j, p, q):
        """B_i^p A_j^q returns a block A_t. Give t."""
        if not i:
            return j
        if self.R(i-1,j):
            # This holds for the first step. Later steps preserve the
            # predecessor by the smaller diagonal.
            return i-1
        if p:
            r = self.odd_result(i,j,False,q)
            prev = None
            for k in range(1, max(2*i,2*j+1)+1):
                s = self.odd_result(i,r,False,True)
                if s == r or s == prev:
                    return r if k%2 == self.parity else s
                prev,r = r,s
            raise Unresolved(('orbit', i, j, q))
        u = self.odd_pair(j,i-1,q,False)
        v = self.odd_pair(i-1,j,False,q)
        t = self.odd_result(v,i-1,True,False)
        return self.odd_result(u,t,True,True)

    def height(self, a, p, b, q):
        """Reconstruct any height. Assumes numerical columns up to a,b."""
        i,j = a//2,b//2
        if not a:
            return b
        if not b:
            return 0
        if a%2:
            if b%2:
                return 2*self.odd_pair(i,j,p,q)
            return 2*i if self.R(i,j,q) else 0
        if b%2:
            return 2*self.odd_result(i,j,p,q)+1
        if p or self.even(i,j,q):
            return 0
        return 2*self.odd_result(j,i-1,q,False)

    def check(self, limit):
        """Verify successive numerical columns and diagonals by induction."""
        for h in range(1,limit+1):
            # The column at h follows from the preceding column and
            # diagonal. Check the actual diagonal before advancing.
            for q in (False,True):
                if self.height(h,False,h,q) != 0:
                    raise Unresolved(('diagonal', h, q))
            if h%2 and h >= 3:
                i = h//2
                r = self.odd_result(i,i,False,False)
                if r != (i-3 if i%3==0 else i-1) or self.odd_result(i,r,False,True) != r:
                    raise Unresolved(('neighbour', i, r))
            if h%2==0 and h >= 6:
                # The two unpowered tests in note 243, independently of
                # the neighbour test. Neither is used as a rewrite rule.
                i = h//2-1
                if self.R(i-1,i) != (i%3 != 0):
                    raise Unresolved(('consecutive', i))
                if i>=6 and i%3==0 and not self.R(i-4,i-1):
                    raise Unresolved(('gap-three', i))
        return self.even.cache_info().currsize, self.odd_result.cache_info().currsize

    def cycles(self, limit):
        """After check(limit), audit every lower odd long operand."""
        exceptions = []
        rises = 0
        for i in range(1,limit//2+1):
            image = [self.odd_result(i,j,False,True) for j in range(i)]
            for j,y in enumerate(image):
                if not 0 <= y < i:
                    raise Unresolved(('range',i,j,y))
                if j <= y < i-1:
                    r = self.odd_result(i-1,j,False,True)
                    if not (r > y and self.R(r,i-1) and self.odd_result(r,i-1,True,False)==y):
                        raise Unresolved(('ascent',i,j,y))
                    rises += 1
                if y < j and image[y]==j:
                    exceptions.append((i,y,j))
                # Require that every orbit reaches a fixed point or two-cycle.
                self.odd_result(i,j,True,True)
        return rises, exceptions


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int,default=512)
    opts = parser.parse_args()
    if opts.limit < 2:
        parser.error('limit must be at least two')
    sys.setrecursionlimit(10000)
    for parity in (0,1):
        table = Reduced(parity)
        print('parity',parity,'through',opts.limit,'cached bits and odd indices',
              table.check(opts.limit))
        print('nondecreasing exceptions and two-cycles',table.cycles(opts.limit))
