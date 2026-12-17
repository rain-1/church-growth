"""Last record insertions. Row numbers refer to the pinned 131-row frontier.
Proofs and notation in notes 59–62. This is a replay of a mathematical
ledger, including both automatic comparisons and hand-supplied lemmas.
"""
from pathlib import Path
import hashlib
import records as r
import records36 as prev

OUT = Path('results/final36')
S = 1_000_000


def rows():
    path = prev.OUT/'frontier.csv'
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        '3355647507d249bcdebd38ed9e8a518bac1fb95a1015c96d006ca4b8d33d6216')
    return dict(enumerate(r.read(path), 1))


def position(term, n):
    key, age = term
    if not age:
        return key, 0, 0
    assert age > 0
    if age == 1 and key in DELAYS:
        return DELAYS[key]
    assert key % 100 == 0
    a, j, d = prev.position((key//100, age), n)
    return a*100, j, d


# Lexicographic slots around earlier retained peaks. Only used on
# residues reached by the corresponding law.
DELAYS = {
    448*S: (442*S+800000, 448, -1),
    450*S: (442*S+800000, 450, -1),
    482*S+1: (453*S+800000, 480, -1),
    2052*S+3: (2041*S+800000, 2053, -1),
    2045*S+900000: (2045*S+50, 0, -1),
    2054*S+1: (2045*S+800000, 2054, -1),
}


def envelope(keys, rising=False):
    """Only the most recent occurrence of each branch can win."""
    assert 6 % len(keys) == 0
    def best(n):
        winner = (keys[n % len(keys)], 0)
        high = winner[0]
        for age in range(1, len(keys) if not rising else 1):
            candidate = keys[(n-age) % len(keys)]
            if candidate > high:
                high = candidate
                winner = max(winner, (candidate, age), key=lambda t: position(t, n))
        return winner
    return tuple(map(best, range(6)))


class Ledger:
    def __init__(self):
        self.inputs = rows()
        self.labels = {100*int(k): v for k,v in r.read(prev.OUT/'branches.csv')}
        self.reference = set(self.labels)
        self.laws = {}
        self.methods = {}

    def slot(self, left, index, offset=50):
        # left is an old branch number or an expanded records36 key.
        key = (left*S if left < 10000 else left*100) + offset
        assert key not in self.labels
        assert 0 < offset < 100 or (left,offset)==(2045,900000)
        self.labels[key] = '5*(' + index + ') + 6'
        return key

    def put(self, nums, method, *keys, rising=False):
        for i in nums:
            assert i not in self.laws
            assert all(k in self.labels for k in keys)
            self.laws[i] = envelope(keys, rising)
            self.methods[i] = method, keys, rising

    def arithmetic(self):
        # Each line inserts an increasing chain immediately after the key.
        for left, chain in (
            (105,[57]), (440,[130]), (452,[61,17]), (517,[34]),
            (816,[19]), (8290001,[37]), (843,[32]), (848,[45,39]),
            (845,[24]), (851,[7]), (854,[74]), (891,[18]), (899,[14]),
            (967,[15]), (985,[9]), (1169,[10]), (11980001,[20]), (1299,[16]),
            (1330,[36]), (1331,[35]), (1332,[38]), (13345000,[21]),
            (13370004,[56]), (13475000,[128]), (1349,[54]), (1364,[4,47,41,46]),
            (1393,[44]), (13960001,[53]), (1447,[43,51]), (1456,[131]),
            (1457,[40]), (1463,[6,52,50]), (15555000,[28]), (1610,[22]),
            (1712,[23]), (17975000,[29]), (2027,[11]), (2030,[63]), (2031,[64]),
            (2032,[25,66]), (2034,[76,62]), (2036,[67]), (2039,[68,8]),
            (2061,[71]), (2088,[3,60,75]), (2180,[69]),
        ):
            for offset,i in enumerate(chain, 1):
                expr = self.inputs[i][-1]
                assert expr
                self.put([i], 'arithmetic', self.slot(left, expr, offset))
        for i,j in [(5,4),(30,29),(33,32),(42,41),(48,46),(49,47),(58,57)]:
            self.put([i], 'commute', *self.methods[j][1])
        for nums,k in [([12,26],849*S),([13,27],479*S+100),([55],1343*S)]:
            self.put(nums, 'fusion', k)
        # n-1 whole n-blocks and the initial n-1 applications
        self.put([70], 'fusion', 1348*S)

    def families(self):
        def new(left, text, off=50):
            return self.slot(left,text,off)
        def fixed(nums,*js):
            self.put(nums,'reduction',*(j*S for j in js))
        def rising(i,*keys):
            self.put([i],'alternating',*keys,rising=True)
        self.put([1,2],'composition',new(453,'n*T(n-2)'))
        fixed([31,65,72,73],38,9)
        fixed([59,97],491)
        fixed([84],469,9)
        fixed([85],68,9)
        fixed([86],491,9)
        fixed([88],469)
        fixed([90,96],9,1,1)
        fixed([104,126],442,450)
        fixed([105],441,448)
        fixed([106],9,38,38)
        fixed([122],608)
        fixed([127],9,137)
        fixed([129],68,9,9)
        rising(78,new(482,'(E o F)^p(n)',2),new(483,'(E o F)^p(P)'))
        self.put([93],'erasure',9*S,new(482,'n^a(p)',1))
        rising(94,2046*S,2047*S)
        rising(95,2041*S,2050*S)
        self.put([125],'list',9*S,new(2052,'T(e)',3))
        self.put([79],'list',new(2045,'U(u,u-2,u)',900000),1*S)
        rising(80,new(2046,'U(u,u,P)',1),new(2047,'P^v'))
        rising(87,new(2046,'U(u,n*u,n)',2),2048*S)
        rising(89,new(2041,'n^(q^n)',1),new(2051,'T(n*q)'))
        rising(103,new(2049,'U(c,c^2,n)',1),new(2049,'n^H3(c)',2))
        rising(101,new(2049,'Z_d^d(n)',3),new(2049,'n^D(d)',4))
        rising(107,new(2183,'U(h,h,n)',1),new(2183,'n^H(h)',2))
        self.put([108],'list',9*S,new(2054,'n^U(v,v-1,n)',1))
        rising(116,new(2041,'n^b',2),new(2052,'T(b^2)',1))
        rising(114,new(2041,'n^z',3),new(2052,'Z_n^z(n)',2))
        rising(121,new(2183,'n^q2',3),new(2183,'T(q2)',4))
        fixed([81],2181)
        for i,left,expr in [
            (82,2167,'F^(K_F^n(1)-1)(n)'), (83,21620009,'T(K_T^n(1)-1)'),
            (91,2062,'n^T^n(1)'), (115,2202,'a(Y^(n-1)(1))'),
            (120,2063,'T(L0^(n-1)(1))')]:
            self.put([i],'counter',new(left,expr))

    def diagonals(self):
        for left,chain in [
            (8220001,[(99,'G253[n](n)')]),
            (1607,[(i,self.inputs[i][2]+'[n](n)') for i in (109,110,112,113,111)]),
            (1637,[(117,'G289[n](n)')]),
            (17120000,[(119,'G292[n](n)'),(118,'F^(sum(j=1..n,n^j))(n)')]),
            (2203,[(123,'n^e[n-1]'),(100,'G255[n](n)'),(124,'n^d[n-1]'),
                   (77,'record(C11,n)')]),
            (2205,[(98,'G241[n](n)')]),
            (2222,[(102,'C47[n](n)')]),
        ]:
            for k,(i,label) in enumerate(chain, 11):
                self.put([i,92] if i==77 else [i], 'map', self.slot(left,label,k))

    def solve(self):
        self.arithmetic()
        self.families()
        self.diagonals()
        assert self.laws.keys() == self.inputs.keys()
        return self


def old_laws():
    for j,_,_,_,_,_,_,tokens,*_ in r.read(prev.OUT/'laws.csv'):
        def term(tok):
            k,_,d = tok.partition('@-')
            return int(k)*100, int(d or 0)
        v = tuple(map(term, tokens.split()))
        yield int(j), v*(6//len(v))


def census():
    from shutil import copyfile
    OUT.mkdir(exist_ok=True)
    p = Ledger().solve()
    import cert36
    old = dict(old_laws())
    extra = {p.inputs[i][0]:v for i,v in p.laws.items()}
    assert len(old)==3205 and len(extra)==131
    def vector(v):
        return tuple(position(t,n) for n,t in enumerate(v))
    def emit(name,header,rows):
        with (OUT/(name+'.csv')).open('w') as f:
            prev.csvfile(f,header).writerows(rows)
    emit("certificates","row rule result",cert36.verify(p))
    copyfile(prev.OUT/'exceptions.csv', OUT/'exceptions.csv')
    emit('frontier','program kind case expression',[])
    emit('branches','key size_formula',sorted(p.labels.items()))
    ids = prev.publish(OUT,old,extra,vector,2946927,prev.OUT)
    def resolutions():
        for i,(b,d,j,k) in p.inputs.items():
            method, keys, rising = p.methods[i]
            yield (i,b,d,j,ids[p.laws[i]],method,' '.join(map(str,keys)),
                   'rising' if rising else 'envelope',k)
    emit('resolutions','row program kind case record method keys proof expression',resolutions())


if __name__=='__main__':
    census()
