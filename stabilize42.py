"""Symbolic proofs for families of B_i iterations. See note 246."""
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations


class Outside(Exception):
    """No conclusion with this set of operations and fuel."""


@dataclass(frozen=True, order=True)
class Index:
    var: str
    delta: int = 0

    def __sub__(self, k):
        return Index(self.var,self.delta-k)

    def __str__(self):
        return self.var + (str(self.delta) if self.delta else '')


I, J = Index('i'), Index('j')


class Proof:
    def __init__(self, relation):
        self.relation = relation
        self.facts = {}
        self.bounds = {}
        self.fuel = 128
        self.power = lru_cache(None)(self.power)
        self.step = lru_cache(None)(self.step)
        self.pair = lru_cache(None)(self.pair)
        self.cycle = lru_cache(None)(self.cycle)
        self.max_steps = 1

    def require(self,*terms):
        self.fuel -= 1
        if self.fuel < 0:
            raise Outside
        for t in terms:
            self.bounds[t.var] = max(self.bounds.get(t.var,1),1-t.delta)

    def R(self,i,j):
        self.require(i,j)
        if i==j:
            return True
        key = tuple(sorted((i,j)))
        if key not in self.facts:
            ans = self.relation(*key)
            if type(ans) is not bool:
                raise Outside
            self.facts[key] = ans
        return self.facts[key]

    def pair(self,i,j,p,q):
        # A_i^p A_j^q. None is a proved numeral, an index is a long B block.
        self.require(i,j)
        if self.R(i,j):
            return None
        t = self.step(i,j,q)
        if not self.R(i,t):
            return None
        if not p:
            return t
        if t!=i-1:
            raise Outside
        # To preserve the power after another A_i, prove B_i on long
        # powers of B_(i-1) is numerical by coincident orbit endpoints.
        self.power(t,t,False)
        return i

    def step(self,i,j,q):
        # B_i A_j^q. Every returned odd block is long.
        self.require(i,j,i-1)
        if self.R(i-1,j):
            return i-1
        x = self.pair(j,i-1,q,False)
        y = self.pair(i-1,j,False,q)
        u = i-1 if y is None else self.power(y,i-1,False)
        return u if x is None else self.power(x,u,True)

    def even(self,i,j):
        """Numericality of B_i B_j, using only smaller odd pairs."""
        self.require(i,j,i-1)
        a = self.step(j,i-1,False)
        b = self.power(i-1,i-1,False) if self.R(i-1,j) else i-1
        return self.pair(a,b,True,True) is None

    def cycle(self,i,j,q):
        # A trace ends immediately before its first syntactic repetition.
        path = []
        for _ in range(8):
            j = self.step(i,j,q)
            q = True
            if j in path:
                start = path.index(j)
                if start != len(path)-1:
                    raise Outside
                self.max_steps = max(self.max_steps,len(path))
                return tuple(path)
            path.append(j)
        raise Outside

    def power(self,i,j,q):
        return self.cycle(i,j,q)[-1]

    def assumptions(self):
        return tuple(sorted(('' if r else '!')+f'R({u},{v})'
                            for (u,v),r in self.facts.items()))

    def applies(self,relation,**params):
        """Check the precise premises after a substitution for the variables."""
        if any(params[k]<bound for k,bound in self.bounds.items()):
            return False
        def sub(a):
            return params[a.var]+a.delta
        return all(relation(sub(u),sub(v)) is r for (u,v),r in self.facts.items())


def periodic(modulus, edges, **residues):
    """Symmetric predicate over the residues of two independently moving indices."""
    def residue(t):
        return (residues[t.var]+t.delta)%modulus

    def relation(u,v):
        return tuple(sorted((residue(u),residue(v)))) in edges
    return relation


def discover(observations, residue_limit=8):
    """Infer a symmetric periodic relation from the unchecked stencil supplied."""
    for modulus in range(1,residue_limit+1):
        seen = {}
        for (u,v),r in observations.items():
            if type(r) is not bool:
                raise Outside
            k = tuple(sorted((u%modulus,v%modulus)))
            if k in seen and seen[k]!=r:
                break
            seen[k] = r
        else:
            if len(seen)==modulus*(modulus+1)//2:
                return modulus, frozenset(k for k in seen if seen[k])
    raise Outside


def sample():
    from feedback42 import transitions
    table = transitions(0)
    try:
        # A small training square proposes premises. Every use is conditional.
        return discover({(i,j): table(2*i,False,2*j,False)==table(2*j,False,2*i,False)==(0,)
                         for i in range(50,56) for j in range(i,56)})
    finally:
        table.cache_clear()


def laws(rule):
    for i in range(rule[0]):
        for j in range(rule[0]):
            for q in (False,True):
                proof = Proof(periodic(*rule,i=i,j=j))
                path = proof.cycle(I,J,q)
                yield i,j,q,path,proof


class Split(Exception):
    """Request both truth values for one unlicensed comparison."""


def induction(rule, gap, allowed, budget=64):
    """Prove the inner diagonals, then stabilization, by induction on i.

    At distance gap only the listed upper residues may be assumed.
    All other queries outside the induction hypothesis require case splits.
    """
    modulus, _ = rule
    if gap < 1:
        raise ValueError(gap)
    remaining = budget

    def branches(distance, residue, case):
        nonlocal remaining
        remaining -= 1
        if remaining < 0:
            raise Outside
        predicted = periodic(*rule,i=residue)

        def relation(a,b):
            d = b.delta-a.delta
            if d == gap and (residue+b.delta)%modulus in allowed:
                return predicted(a,b)
            if d < gap and (b < I or (b == I and d > distance)):
                return predicted(a,b)
            if (a,b) not in case:
                raise Split((a,b))
            return case[a,b]

        proof = Proof(relation)
        try:
            if distance:
                k = I-distance
                result = proof.even(k,I) and proof.even(I,k)
                if result != predicted(k,I):
                    raise Outside
            else:
                result = proof.cycle(I,I,False)
        except Split as exc:
            key, = exc.args
            for value in (False,True):
                yield from branches(distance,residue,{**case,key:value})
        else:
            yield distance,residue,case,result,proof

    return tuple(leaf for d in reversed(range(gap)) for r in range(modulus)
                 for leaf in branches(d,r,{}))


def synthesize(rule, gap=3):
    """Try smaller sets of boundary assumptions first."""
    for size in range(rule[0]+1):
        for allowed in combinations(range(rule[0]),size):
            try:
                return allowed,induction(rule,gap,allowed)
            except Outside:
                continue
    raise Outside


def barriers():
    """Prove 87 conditional implications. See note 247 for their common base."""
    rule = sample()
    if rule != (3,{(0,0),(0,1),(1,1),(1,2),(2,2)}):
        raise Outside
    for gap in range(3,262,3):
        leaves = induction(rule,gap,(0,2),budget=4*gap+8)
        for d,r,case,result,p in leaves:
            if p.max_steps != 1 or p.bounds['i'] > 301:
                raise Outside
            if not d and result != (I-(3 if r==0 else 1),):
                raise Outside
            for a,b in p.facts:
                if a.delta < -300 or b.delta > 0 or b.delta-a.delta > gap:
                    raise Outside
        yield gap,len(leaves)


def audit(limit):
    """Test the symbolic implications on an independently computed square."""
    from feedback42 import transitions
    proposal = sample()
    modulus = proposal[0]
    rules = {(i,j,q):(path,proof) for i,j,q,path,proof in laws(proposal)}
    for parity in (0,1):
        act = transitions(parity)
        @lru_cache(None)
        def R(a,b):
            x = act(2*a,False,2*b,False)
            y = act(2*b,False,2*a,False)
            if x==(0,) and y==(0,):return True
            if 0 not in x or 0 not in y:return False
            return None
        try:
            hits = 0
            for i in range(1,limit+1):
                for j in range(1,limit+1):
                    params = dict(i=i,j=j)
                    for q in (False,True):
                        path,proof = rules[i%modulus,j%modulus,q]
                        if not proof.applies(R,**params):
                            continue
                        hits += 1
                        current = 2*j+1
                        for k,term in enumerate(path+(path[-1],)):
                            v = act(2*i,False,current,q if k==0 else True)
                            current = 2*(params[term.var]+term.delta)+1
                            if v!=(current,):
                                raise AssertionError((parity,i,j,q,path,v,current))
                        if act(2*i,True,2*j+1,q)!=(current,):
                            raise AssertionError((parity,i,j,q,path))
            yield parity,hits,2*limit*limit
        finally:
            act.cache_clear()


if __name__ == '__main__':
    proposal = sample()
    print('Proposed modulus and edges',proposal)
    for i,j,q,path,proof in laws(proposal):
        print(i,j,'long' if q else 'one',*map(str,path),'given',*proof.assumptions(),
              proof.bounds,'minimum count',proof.max_steps)
    allowed, leaves = synthesize(proposal)
    print('Required residues at gap three',allowed)
    for d,r,case,result,proof in leaves:
        print('gap',d,'residue',r,'splits',len(case),'result',result,
              'given',*proof.assumptions(),proof.bounds,'minimum count',proof.max_steps)
    for bit,hits,total in audit(180):
        print('count parity',bit,'confirmed',hits,'of',total)
    proofs = list(barriers())
    print(len(proofs),'boundaries,',sum(n for _,n in proofs),'leaves')
