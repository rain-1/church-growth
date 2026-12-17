"""Record envelopes of the strict numerical census. See notes 54 and 55."""
from collections import Counter, defaultdict
import csv
import gzip
import hashlib
import io
from multiprocessing import Pool
from pathlib import Path

import atlas
import blc
import numerals
import power35
from census32 import csvfile
from scale import ONE, Unknown, scalar
from symbolic import normalize, num, I

BASE = Path('results/order35')
OUT = Path('results/records')
DATA = [(BASE/'members.csv.gz','6663dcc2db4c30068b12e8dbf5682fa82b4666046fe90ecbafe00f8baf5878d6'),
        (Path('results/36/growth.csv.gz'),'e8822384bec3766e0ece903aaf689ec6b732ef4eefd925b70bb6bdafb61ddbb0')]
CONSTANT = {1:0, 7:1, 9:2, 10:3, 11:4, 12:5, 13:16, 14:27}
BOUND = {v:k for k,v in CONSTANT.items()}
NUMS = [atlas.numeral(i) for i in range(8)]


def read(path):
    with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as f:
        rows = csv.reader(f)
        next(rows)
        yield from rows


def inputs():
    for path,digest in DATA:
        assert hashlib.sha256(path.read_bytes()).hexdigest()==digest
        for b,j in read(path):
            if j:
                yield b,int(j)


def index(f,n,limit=5000):
    """Count the unary spine using two distinct rigid variables."""
    t,env = f,()
    args = [(NUMS[n],())]
    depth = k = 0
    for _ in range(limit):
        if type(t)==int:
            if t < 0:
                assert depth==2
                if t==-2:
                    assert not args
                    return k
                assert t==-1 and len(args)==1
                k+=1
                t,env = args.pop()
            else:
                t,env = env[t]
        elif len(t)==2:
            args.append((t[1],env))
            t = t[0]
        else:
            if args:
                x = args.pop()
            else:
                depth+=1
                x = (-depth,())
            env = (x,)+env
            t = t[0]

    # Specialize at the actual residue and allow only justified prefix peeling.
    assert n>=2
    try:
        g = normalize((f,numerals.N),n,n,True)
    except (Unknown,RecursionError):
        g = None
    if g is not None:
        if num(g) and scalar(g[1]) is not None:
            return int(scalar(g[1]))
        if g==(('i',ONE,((1,0),)),):
            return 1
        if numerals.classify(g,n)==numerals.Z:
            return 0
    a = power35.abstract(f,n,recognize_one=True)
    if a and a[0]=='N' and a[1]<12:
        return a[1]
    # Two self-application updates before I and a chain of appended I's.
    m = numerals.N
    for op,last in [(((0,((1,0),)),),I), (((((1,1),0),),),I),
                    (((((1,0),I),),),m)]:
        if g==((('r',m[1],op,m),last),):
            return 0
    raise ValueError((blc.encode(f),n,g))


def prefix(row):
    b,j = row
    f = blc.parse(b)
    ks = tuple(index(f,n) for n in range(8))
    return b,j,ks


def prefixes():
    OUT.mkdir(parents=True,exist_ok=True)
    counts = Counter()
    with Pool(10) as pool, (OUT/'exceptions.csv').open('w') as f:
        w = csvfile(f,'program law35 prefix_indices tail_index peak_index')
        for b,j,ks in pool.imap(prefix,((b,j) for b,j in inputs() if j in CONSTANT),chunksize=256):
            k = CONSTANT[j]
            peak = max(k,*ks)
            counts[len(b)<=35,peak>k]+=1
            if peak>k:
                assert peak in BOUND
                w.writerow((b,j,' '.join(map(str,ks)),k,peak))
    print(counts,flush=True)


# (source rank, delay) means evaluate that branch at m = n - delay.
# The integer below each delayed branch at the current n. A delay of two
# occurs only for 9, 38, 68. Branch 138 has a parity-dependent cut.
CUT = {9:8, 38:37, 52:51, 68:65, 102:99, 137:136, 138:136, 143:138,
       219:218, 220:219, 491:453, 2055:2045}
# Adjacent steps of the following genuinely alternating orbits already
# increase, even across a fall of the symbolic branch rank. See note 55.
INCREASING = {(441,443),(442,445),(444,443),(447,446),(449,450),
              (450,451),(491,460),(1609,1610),(2041,2050),(2042,2043),
              (2044,2054),(2045,2053),(2046,2047),(2048,2057),
              (2049,2056),(2051,2058),(2052,2059),(2192,2194),(2193,2195)}


def order_key(term,n):
    a,d = term
    if not d:
        return (a,0,0)
    assert d==1 or (d==2 and a in (9,38,68))
    return (CUT[a]+int(a==138 and n%2==1),a,-d)


def envelope(ranks):
    """Compile one period of a law to the six eventual record expressions."""
    assert 6%len(ranks)==0
    def phase(n):
        r = ranks[n%len(ranks)]
        best = (r,0)
        if ranks not in INCREASING:
            # Only strict increases in branch rank as we scan backward
            # could beat the current budget. Ignore a repeated branch.
            for age in range(1,len(ranks)):
                earlier = ranks[(n-age)%len(ranks)]
                if earlier>r:
                    r = earlier
                    best = max(best,(r,age),key=lambda t:order_key(t,n))
        return best
    return tuple(map(phase,range(6)))


def comparison(v):
    return tuple(order_key(x,n) for n,x in enumerate(v))


def score(v):
    """Display convention, with ties for equal multisets of phase positions."""
    return tuple(sorted(comparison(v),reverse=True))


def period(v):
    return next(v[:k] for k in range(1,len(v)+1) if v[:k]*(len(v)//k)==v)


def code(t):
    a,d=t
    return str(a) if not d else f'{a}@-{d}'


def census():
    for name,digest in [('laws','7638cd8121c8118e0c7ef2c1e4a2b3529f14379b20d793288b534ccbd1759a00'),
                        ('branches','a23dd78a8728f89dadc9d58694277e16612efa36cb224ad8f38e3e28e1c81aea')]:
        assert hashlib.sha256((BASE/(name+'.csv')).read_bytes()).hexdigest()==digest
    old = {int(j):tuple(map(int,r.split())) for j,_,_,_,_,r,_ in read(BASE/'laws.csv')}
    new = {j:envelope(v) for j,v in old.items()}
    assert INCREASING<=set(old.values())
    laws = sorted(set(new.values()),key=lambda v:(score(v),comparison(v)))
    ids = {v:j for j,v in enumerate(laws,1)}
    strata = {s:i for i,s in enumerate(sorted(set(map(score,laws))),1)}
    exceptions = {b:BOUND[int(k)] for b,j,ks,tail,k in read(OUT/'exceptions.csv')}
    counts = Counter()
    shortest = {}
    origins = defaultdict(set)
    with ((OUT/'members.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out):
        w = csvfile(out,'program record')
        for b,j in inputs():
            v = new[exceptions.pop(b,j)]
            counts[v,len(b)<=35]+=1
            origins[v].add(j)
            shortest.setdefault(v,b)
            w.writerow((b,ids[v]))
    assert not exceptions and counts.total()==2944496
    assert all(counts[v,True] for v in laws)
    with (OUT/'remap.csv').open('w') as f:
        csvfile(f,'law35 default_record').writerows((j,ids[v]) for j,v in new.items())
    wins,losses,flips,ties = (Counter() for _ in range(4))
    keys = {v:comparison(v) for v in laws}
    layers = {}
    with (OUT/'incomparable.csv').open('w') as f:
        w = csvfile(f,'A B winners_mod_6')
        for i,v in enumerate(laws):
            layers[v]=1
            for u in laws[:i]:
                a,b = keys[u],keys[v]
                if all(x<y for x,y in zip(a,b)):
                    layers[v] = max(layers[v],1+layers[u])
                    wins[v]+=1
                    losses[u]+=1
                    continue
                mask = ''.join('A' if x>y else 'B' if x<y else '=' for x,y in zip(a,b))
                assert 'B' in mask
                count = flips if 'A' in mask else ties
                count[v]+=1
                count[u]+=1
                w.writerow((ids[u],ids[v],mask))
    with (OUT/'laws.csv').open('w') as f:
        w = csvfile(f,'record stratum layer through35 at36 shortest origins branches wins losses crosses ties')
        for v in laws:
            w.writerow((ids[v],strata[score(v)],layers[v],counts[v,True],counts[v,False],
                        shortest[v],' '.join(map(str,sorted(origins[v]))),
                        ' '.join(map(code,period(v))),wins[v],losses[v],flips[v],ties[v]))
    print(len(laws),len(strata),max(layers.values()),wins.total(),flips.total()//2,ties.total()//2)
    for j in (2,5,23,29,2070,2239):
        v = new[j]
        print(j,ids[v],strata[score(v)],layers[v],wins[v],losses[v],flips[v],ties[v])


if __name__=='__main__':
    import sys
    if '--reuse' not in sys.argv:
        prefixes()
    census()
