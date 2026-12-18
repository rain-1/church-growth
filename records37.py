"""Replay the growing twelve-residue record atlas. Run with assertions enabled."""
from pathlib import Path
import blc
import final36
import records as r
import records36
from cuts37 import Cuts
from place37 import FR,REF,S,Ledger,read,OLD,OUT as INPUT

OUT=Path('results/records37')
STEP=10000
PERIOD=12


def position(term,n):
    k,d=term
    if not d:return (k,0,0)
    j,sub=divmod(k,STEP)
    if j==218*S and sub:
        assert d in (1,2) and n%3==d
        return 218*S*STEP,218,-d
    if j==138*S and sub:
        assert d==1 and n%2==0 and sub in (1,2)
        return (135+sub)*S*STEP+STEP*800000,139,-1
    if j==182*S and sub:
        assert d==1 and n%2==0
        return 182*S*STEP,183,-1
    if j==220*S and sub:
        assert d==1 and n%2==0
        return 219*S*STEP,221,-1
    if j==2041*S+3 and sub:
        assert d==1 and n%2==1
        return j*STEP,2042,-1
    if n%2 and not sub and j//S in (444,447,448,449,450) and j%S==0:
        assert d==1
        return ((442 if j<=447*S else 447)*S+800000)*STEP,j//S,-1
    if j in (441*S,442*S):
        assert d==1
        return (440*S+800000)*STEP,j//S,-1
    if j==63*S:
        assert d==1
        return (62*S+800000)*STEP,63,-1
    if j==1331500000 and sub:
        assert d==1 and n%2==0
        return (1327*S+800000)*STEP,1328,-1
    assert not sub,(j,sub,d)
    if j in (89*S,121*S,150*S,223*S):
        assert d==1
        a={89:87,121:119,150:140,223:219}[j//S]
        return (a*S+(900000 if a!=219 else 0))*STEP,j//S,-d
    if j in (143*S,220*S):
        assert d==1
        return (138 if j==143*S else 219)*S*STEP,j//S,-d
    a,x,y=final36.position((j,d),n)
    return a*STEP,x,y


def envelope(keys,rising=False):
    assert PERIOD%len(keys)==0
    def best(n):
        high=keys[n%len(keys)]
        winner=high,0
        for d in range(1,1 if rising else len(keys)):
            j=keys[(n-d)%len(keys)]
            if j>high:
                high=j
                winner=max(winner,(j,d),key=lambda a:position(a,n))
        return winner
    return tuple(map(best,range(PERIOD)))


def vector(v):
    return tuple(position(t,n) for n,t in enumerate(v))


def relocated(j):
    # Correction of final36 law 2145. See note 69.
    if j==1456*S+1:return 1454*S*STEP+5000
    return j*STEP


def previous():
    for j,_,_,_,_,_,_,tokens,*_ in read(OLD/'laws.csv'):
        def term(tok):
            k,_,d=tok.partition('@-')
            return relocated(int(k)),int(d or 0)
        v=tuple(map(term,tokens.split()))
        assert PERIOD%len(v)==0
        yield int(j),v*(PERIOD//len(v))


def census():
    p=Ledger().solve()
    c=Cuts(p).solve()
    import transport37
    maps=transport37.install(c)
    import lists37
    lists=lists37.install(c)
    import powers37
    powers=powers37.install(c)
    import tails37
    tails37.install(c)
    import rank37
    degrees=rank37.install(c)
    OUT.mkdir(exist_ok=True)
    def emit(name,header,rows):
        with (OUT/(name+'.csv')).open('w') as f:
            records36.csvfile(f,header).writerows(rows)
    labels={relocated(j):v for j,v in REF.items()}
    shifts={}
    for j,slot in p.slots.items():
        assert len(slot)<STEP
        for t,k in enumerate(slot,1):
            assert p.rank[k]==(j,k)
            offset=t+(5000 if j==1454*S and p.ids[k] in (1195,1820) else 0)
            labels[j*STEP+offset]=k if k in p.finite and FR[p.ids[k]][1]=='profile' else '5*('+k+') + 6'
            shifts[j,k]=j*STEP+offset

    def code(k):
        v=k if type(k)==int else p.rank[k]
        return relocated(v) if type(v)==int else shifts[v]
    def certificates():
        for a,rel,b,method in p.edges:
            x,y=code(a),code(b)
            assert (x<y if rel=='<' else x==y),(a,b,x,y)
            yield x,rel,y,method,a,b
    import cert37
    emit('checkpoints','lower higher test',cert37.check(c))
    emit('certificates','left relation right method lhs rhs',certificates())
    emit("maps","case update output index",((case,*entry) for case,entry in maps.items()))
    emit("lists","case clock seed step even odd",((case,*vars(law).values()) for case,law in lists.items()))
    emit("powers","case index",powers.items())
    emit("degrees","case extra level",degrees)
    import selfpair37
    emit("pairs","case next_map m next_pair",selfpair37.certificates(c))
    emit('branches','key size_formula',sorted(labels.items()))
    old=dict(previous())
    moved=old.pop(2145)
    old={j:moved if j==2145 else old[j] for j in [*range(1,2143),2145,2143,2144,*range(2146,3302)]}
    assert len(old)==3301
    extra={}
    log=[]
    todo=[]
    exceptions=[]
    for i,(b,d,j,x) in FR.items():
        if i not in p.keys or not all(k in p.rank for k in p.keys[i]):
            todo.append((i,b,d,j,x))
            continue
        keys=tuple(map(code,p.keys[i]))
        v=envelope(keys,i in c.rising)
        if max(keys)<9*S*STEP:
            if i in (2814,2815) and d=='profile':
                assert int(x) in (98421,38127987424941)
            else:
                assert max(keys)==S*STEP,(i,keys)
                # Tail from 2 by reduction or observation for the
                # large cases. All other rows also checked through seven.
                end=2 if i in (2803,2808,2809,2888,2889,2891,2927,2840,2945,2947,3031) else 8
                prefix=[r.index(blc.parse(b),n) for n in range(end)]
                peak=max(prefix)
                if peak:
                    assert peak==1
                    exceptions.append((i,b,' '.join(map(str,prefix)),peak))
                    v=envelope((2*S*STEP,))
        extra[b]=v
        log.append((i,b,d,j,c.manual.get(i,'symbolic'),' '.join(map(str,keys)),x))
    assert len(extra)+len(todo)==3394
    emit('frontier','row program kind case expression',todo)
    emit('exceptions','row program prefix peak',exceptions)
    print('placed',len(extra),'distinct',len(set(extra.values())),'remaining',len(todo),flush=True)
    def matched():
        unresolved=set(extra)|{b for i,b,*_ in todo}
        for b,j in read(INPUT/'growth.csv.gz'):
            if j:yield b,old[int(j)]
            else:unresolved.remove(b)
        assert not unresolved
    ids=records36.publish(OUT,old,extra,vector,5305195-3394,OLD,bits=37,mod=PERIOD,matched=matched())
    emit('resolutions','row program kind case record method keys expression',
         ((i,b,d,j,ids[extra[b]],m,k,x) for i,b,d,j,m,k,x in log))
    remap={str(j):str(ids[v]) for j,v in old.items()}
    back={v:k for k,v in remap.items()}
    assert len(back)==len(old)
    old_masks={(a,b):m*2 for a,b,m in read(OLD/'incomparable.csv')}
    assert old_masks=={(back[a],back[b]):m for a,b,m in read(OUT/'incomparable.csv')
                       if a in back and b in back}


if __name__=='__main__':
    census()
