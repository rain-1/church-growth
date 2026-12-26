"""Incremental running records through 38 bits. Requires assertions. See note 226."""
from collections import Counter
import csv
from pathlib import Path

import records
import records37
from place38 import Chain, FR, REF, S, OLD, SRC, label, read

OUT=Path('results/records38')
STEP=10000
PERIOD=12
G506='0001010101100001110011000110100011010'
G562='0001010110000110000110011101110001010'
RELOCATE={442*S+1:20410000010001*STEP+5000,442*S+2:20520000000006*STEP+5000,
          1608*S+1:1608*S*STEP-1}


def relocated(k):
    return RELOCATE.get(k,k*STEP)


def decode(s):
    def item(token):
        a,_,b=token.partition('@-')
        return int(a),int(b or 0)
    v=tuple(map(item,s.split()))
    assert PERIOD%len(v)==0
    return v*(PERIOD//len(v))


def position(pair,n):
    k,d=pair
    if not d:
        return k,0,0
    j,offset=divmod(k,STEP)
    assert not offset
    # Compare values only on residue classes on which they are used.
    if j==143*S and 1<=d<=3:
        return (138*S+2)*STEP,143,-4*d
    if j==491*S and d==2:
        return 453*S*STEP-1,491,-2
    if j==38*S and 3<=d<=5:
        return position((k,2),n)[:2]+(-d,)
    if j==220*S+1 and d==1:
        return 219*S*STEP,221,-1
    if j in (523*S,524*S,527*S) and d==1:
        return 464*S*STEP-1,j//S,-1
    if j==89*S and d==1:
        return (87*S+10**6)*STEP,89,-1
    if d==1 and j==138*S+2 and n%2==1:
        return (138*S+1)*STEP,139,-1
    if d==1 and j==182*S+1:
        return (182*S+1)*STEP-1,183,-1
    if j==218*S+1 and d in (1,2):
        return (218*S+1)*STEP-1,218,-d
    if d==1 and j in (1609*S,1610*S):
        return 16070000150000*STEP,j//S,-1
    if d==1 and n%2==0:
        if j==64*S:
            return (62*S+8*10**9)*STEP,64,-1
        if j in (141*S,142*S):
            return (138*S+2)*STEP,143,-5 if j==142*S else -6
        if j in (443*S,444*S,445*S,446*S,451*S):
            return ((442 if j==451*S else 440)*S+8*10**9)*STEP,j//S,-1
    a,b,c=records37.position((j,d),n)
    return a*STEP,b,c


def vector(v):
    return tuple(position(t,n) for n,t in enumerate(v))


def envelope(keys,case):
    assert PERIOD%len(keys)==0
    def best(n):
        high=keys[n%len(keys)]
        winner=(high,0)
        for d in range(1,len(keys)):
            k=keys[(n-d)%len(keys)]
            if k>high:
                high=k
                winner=max(winner,(k,d),key=lambda t:position(t,n))
        return winner
    if case=='G928':
        assert keys[1]==460*S*STEP
        return tuple((k,0) for k in keys)*6
    if case=='C85':
        # The two clocks differ by one, the increment in n^n is larger.
        assert keys[1]==1614*S*STEP and keys[0]>keys[1]
        return tuple((k,0) for k in keys)*6
    return tuple(map(best,range(PERIOD)))


def emit(name,header,rows):
    with (OUT/(name+'.csv')).open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(header.split())
        w.writerows(rows)


def dominance(vectors):
    """Bit i is set in below[j] iff law j strictly wins in every residue."""
    below=[(1<<j)-1 for j in range(len(vectors))]
    for column in zip(*vectors):
        seen=0
        prev=None
        for j in sorted(range(len(column)),key=column.__getitem__):
            if prev!=column[j]:
                prev=column[j]
                smaller=seen
            below[j]&=smaller
            seen|=1<<j
    layer=[]
    excluded=[]
    for j,winners in enumerate(below):
        missing=((1<<j)-1)^winners
        while missing:
            bit=missing & -missing
            i=bit.bit_length()-1
            mask=''.join('A' if x>y else 'B' if x<y else '=' for x,y in zip(vectors[i],vectors[j]))
            assert 'B' in mask
            excluded.append((i+1,j+1,mask))
            missing^=bit
    # Extend a predecessor of maximal depth.
    levels=[]
    for j,winners in enumerate(below):
        h=len(levels)
        while h and not levels[h-1]&winners:
            h-=1
        if h==len(levels):
            levels.append(0)
        levels[h]|=1<<j
        layer.append(h+1)
    return [x.bit_count() for x in below],layer,excluded


def publish(extra):
    old={}
    counts=Counter()
    shortest={}
    for j,_,_,a,b,t,_,s,*_ in read(OLD/'laws.csv'):
        v=tuple((relocated(k),d) for k,d in decode(s))
        old[int(j)]=v
        counts[v]=int(a)+int(b)
        shortest[v]=t
    assert len(old)==len(counts)==4886 and counts.total()==5305195
    # Note 225. This change is source specific. Other 259 members stay put.
    assert any(r[1]==G506 and r[3:5]==['G506','259'] for r in read(OLD/'resolutions.csv'))
    assert counts[old[259]]==5 and counts[old[258]]==2
    assert counts[old[729]]==1 and shortest[old[729]]==G562
    counts[old[259]]-=1
    counts[old[258]]+=1
    add=Counter(extra.values())
    for b,v in extra.items():
        shortest.setdefault(v,b)
    unplaced={b for b,*_ in FR.values()}
    for b,j in read(SRC/'growth.csv.gz'):
        if j:
            assert j not in ('258','259','729')
            add[old[int(j)]]+=1
        else:unplaced.remove(b)
    assert not unplaced and add.total()==4377668+len(extra)
    origins={v:j for j,v in old.items()}
    keys={v:vector(v) for v in shortest}
    score={v:tuple(sorted(k,reverse=True)) for v,k in keys.items()}
    laws=sorted(keys,key=lambda v:(score[v],keys[v]))
    ids={v:j for j,v in enumerate(laws,1)}
    fixed=[ids[v] for j,v in old.items() if j!=729]
    assert fixed==sorted(fixed)
    strata={v:j for j,v in enumerate(sorted(set(score.values())),1)}
    wins,layer,excluded=dominance([keys[v] for v in laws])
    crosses,ties=Counter(),Counter()
    for i,j,mask in excluded:
        count=crosses if 'A' in mask else ties
        count.update((i,j))
    back={ids[v]:str(j) for j,v in old.items()}
    masks={(a,b):m for a,b,m in read(OLD/'incomparable.csv')}
    for j in ('261','262'):
        assert masks.pop((j,'270'))=='BA'*6
    masks['3342','3343']='BA'*6
    assert {(back[a],back[b]):m for a,b,m in excluded
            if a in back and b in back and '729' not in (back[a],back[b])}=={
            k:m for k,m in masks.items() if '729' not in k}
    emit('corrections','program previous_record corrected_previous_record record',
         [(G506,259,258,ids[old[258]]),(G562,729,729,ids[old[729]])])
    emit('remap','previous_record record',((j,ids[v]) for j,v in old.items()))
    emit('laws','record stratum layer through37 at38 shortest previous_record branches wins losses crosses ties',
         ((j,strata[score[v]],layer[j-1],counts[v],add[v],shortest[v],origins.get(v,'new'),
           ' '.join(map(records.code,records.period(v))),wins[j-1],
           len(laws)-1-wins[j-1]-crosses[j]-ties[j],crosses[j],ties[j]) for v,j in ids.items()))
    emit('incomparable','A B winners_mod_12',excluded)
    print('placed',len(extra),'open',len(FR)-len(extra),'laws',len(laws),'strata',len(strata),
          'layers',max(layer),'crossing',crosses.total()//2,'ties',ties.total()//2)
    return ids


def members():
    """Stream (source, new record) pairs without a second 9.7M-row archive."""
    remap={j:int(k) for j,k in read(OUT/'remap.csv')}
    fixes={b:int(j) for b,_,_,j in read(OUT/'corrections.csv')}
    for b,j in read(OLD/'members.csv.gz'):
        yield b,fixes.get(b,remap[j])
    for b,j in read(SRC/'growth.csv.gz'):
        if j:yield b,remap[j]
    for _,b,_,_,j,*_ in read(OUT/'resolutions.csv'):
        yield b,int(j)


def census():
    assert __debug__ and len(FR)==5849
    OUT.mkdir(exist_ok=True)
    c=Chain().solve()
    keys={}
    for k in c.order:
        if type(k)==int:
            j=k*STEP
        else:
            j+=1
            assert j%STEP
        keys[k]=j
    assert list(keys.values())==sorted(set(keys.values()))
    keys.update(RELOCATE)
    assert len(set(keys.values()))==len(keys)
    def code(k):
        return keys[k if type(k)==int else c.rank[k]]
    def certify():
        for a,sign,b,why in c.edges:
            u,v=code(a),code(b)
            assert (u<v if sign=='<' else u==v)
            yield u,sign,v,why,a,b
    emit('branches','key size_formula',sorted((j,label(k)) for k,j in keys.items()))
    emit('certificates','left relation right method lhs rhs',certify())
    def intervals():
        for i,ks in c.keys.items():
            for r,k in enumerate(ks):
                if k in c.rank or k not in c.bounds:
                    continue
                lo,why,hi,how=c.bounds[k]
                if lo is None and hi is None:
                    continue
                x,y=keys.get(lo,''),keys.get(hi,'')
                assert not x or not y or x<y,(i,k,x,y)
                yield i,r,len(ks),x,why,y,how,k
    emit('intervals','row residue period lower lower_method upper upper_method formula',intervals())
    extra={}
    unresolved=[]
    log=[]
    for i,(b,d,j,e) in FR.items():
        ks=c.keys.get(i,())
        indices=' ; '.join(map(str,ks))
        if not ks or any(x not in c.rank for x in ks):
            gaps=[c.gaps.get(x,('model',)) for x in ks if x not in c.rank]
            unresolved.append((i,b,d,j,e,indices,' '.join(sorted({g[0] for g in gaps})) or 'extraction'))
            continue
        chain=tuple(map(code,ks))
        try:
            v=envelope(chain,j)
        except (AssertionError, KeyError):
            unresolved.append((i,b,d,j,e,indices,'delay'))
            continue
        extra[b]=v
        log.append((i,b,d,j,' '.join(map(str,chain)),indices))
    assert len(extra)+len(unresolved)==len(FR)
    emit('frontier','row program kind case expression formulas obstacle',unresolved)
    ids=publish(extra)
    emit('resolutions','row program kind case record keys formulas',
         ((i,b,d,j,ids[extra[b]],chain,x) for i,b,d,j,chain,x in log))


if __name__=='__main__':
    census()
