"""Rebuild the expanded record atlas without renumbering its source data."""
from collections import Counter
import gzip
import io

import blc
import records as r
from census32 import csvfile
from place36 import FR, OUT, Placement, SCALE

CUT={**r.CUT,56:55,81:67,469:453}
# Delayed values are after ordinary insertions in a slot except at cut 65.
# In 453, the previous pure tower is smaller than the previous self-power.
def position(term,n):
    key,d=term
    if not d:
        return key,0,0
    a,rem=divmod(key,SCALE)
    assert not rem and (d==1 or (d==2 and a in (9,38,102)) or (a==68 and 2<=d<=5))
    return (CUT[a]+int(a==138 and n%2==1))*SCALE+8000,a,-d


def vector(v):
    return tuple(position(t,n) for n,t in enumerate(v))


def record(ranks):
    assert 6%len(ranks)==0
    if ranks==(818*SCALE,829*SCALE):
        # C42 has heights 2n-2, 2n-1, respectively.
        return tuple((r,0) for r in ranks)*3
    def phase(n):
        best=(ranks[n%len(ranks)],0)
        high=best[0]
        for age in range(1,len(ranks)):
            key=ranks[(n-age)%len(ranks)]
            if key>high:
                high=key
                best=max(best,(key,age),key=lambda t:position(t,n))
        return best
    return tuple(map(phase,range(6)))


def decode(v):
    def term(s):
        a,_,d=s.partition('@-')
        return int(a)*SCALE,int(d or 0)
    parts=tuple(map(term,v.split()))
    return parts*(6//len(parts))


def write(name,header,rows):
    with (OUT/(name+'.csv')).open('w') as f:
        csvfile(f,header).writerows(rows)


def extend(p):
    exceptions=list(r.read(r.OUT/'exceptions.csv'))
    extra={}
    unresolved=[]
    for b,d,j,k in FR:
        ks=p.keys.get(b,())
        if not ks or not all(x in p.rank for x in ks):
            unresolved.append((b,d,j,p.expr.get(b,k)))
            continue
        ranks=tuple(p.rank[x] for x in ks)
        if max(ranks)<9*SCALE:
            key=max(ranks)
            size=int(p.labels[key])
            assert size%5==1
            tail=(size-6)//5
            f=blc.parse(b)
            vals=[r.index(f,n,3000000 if tail>500 else 5000) for n in range(8)]
            peak=max(tail,*vals)
            if peak>tail:
                exceptions.append((b,'',' '.join(map(str,vals)),tail,peak))
                key=r.BOUND[peak]*SCALE
            ranks=(key,)
        extra[b]=record(ranks)
    write('exceptions','program law35 prefix_indices tail_index peak_index',exceptions)
    write('frontier','program kind case expression',unresolved)
    print('new placements',len(extra),'open',len(unresolved),'early peaks',len(exceptions),flush=True)
    return extra


def census(p):
    OUT.mkdir(exist_ok=True)
    extra=extend(p)
    old={int(j):decode(v) for j,s,l,a,b,c,o,v,*_ in r.read(r.OUT/'laws.csv')}
    assert len(old)==len(set(old.values()))==2225
    ids=publish(OUT,old,extra,vector,2944496)
    write('branches','key size_formula',sorted(p.labels.items()))
    write('edges','left relation right proof',p.edges)
    def resolutions():
        for b,d,j,k in FR:
            if b in extra:
                ks=p.keys[b]
                methods=' ; '.join(p.method.get(x,'reference') for x in ks)
                yield (b,d,j,ids[extra[b]],p.proof.get(b,d),methods,
                       ' '.join(str(p.rank[x]) for x in ks),p.expr.get(b,k))
    write('resolutions','program kind case record extraction comparison keys expression',resolutions())


def publish(out,old,extra,order,base,base_dir=r.OUT,*,bits=36,mod=6,matched=()):
    """Shared census writer. Keep each edition and its source IDs separate."""
    def emit(name,header,rows):
        with (out/(name+'.csv')).open('w') as f:
            csvfile(f,header).writerows(rows)
    keys={v:order(v) for v in [*old.values(),*extra.values()]}
    scores={v:tuple(sorted(key,reverse=True)) for v,key in keys.items()}
    laws=sorted(keys,key=lambda v:(scores[v],keys[v]))
    ids={v:j for j,v in enumerate(laws,1)}
    assert list(map(ids.get,old.values()))==sorted(map(ids.get,old.values()))
    strata={k:j for j,k in enumerate(sorted(set(scores.values())),1)}
    emit('remap','previous_record record',((j,ids[v]) for j,v in old.items()))
    def members():
        for b,j in r.read(base_dir/'members.csv.gz'):
            yield b,old[int(j)]
        yield from matched
        yield from extra.items()
    counts=Counter()
    shortest={}
    origins={v:str(j) for j,v in old.items()}
    with ((out/'members.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as f):
        w=csvfile(f,'program record')
        for b,v in members():
            counts[v,len(b)<bits]+=1
            if v not in shortest or len(b)<len(shortest[v]):
                shortest[v]=b
            w.writerow((b,ids[v]))
    assert counts.total()==base+len(extra)
    wins,losses,flips,ties=(Counter() for _ in range(4))
    layers={}
    with (out/'incomparable.csv').open('w') as f:
        w=csvfile(f,f'A B winners_mod_{mod}')
        for j,v in enumerate(laws):
            layers[v]=1
            for u in laws[:j]:
                a,b=keys[u],keys[v]
                if all(x<y for x,y in zip(a,b)):
                    layers[v]=max(layers[v],1+layers[u])
                    wins[v]+=1
                    losses[u]+=1
                    continue
                mask=''.join('A' if x>y else 'B' if x<y else '=' for x,y in zip(a,b))
                assert 'B' in mask
                count=flips if 'A' in mask else ties
                count[v]+=1
                count[u]+=1
                w.writerow((ids[u],ids[v],mask))
    emit('laws',f'record stratum layer through{bits-1} at{bits} shortest previous_record branches wins losses crosses ties',
          ((ids[v],strata[scores[v]],layers[v],counts[v,True],counts[v,False],shortest[v],
            origins.get(v,'new'),' '.join(map(r.code,r.period(v))),wins[v],losses[v],flips[v],ties[v])
           for v in laws))
    print(len(laws),len(strata),max(layers.values()),wins.total(),flips.total()//2,ties.total()//2)
    return ids


if __name__=='__main__':
    census(Placement().solve())
