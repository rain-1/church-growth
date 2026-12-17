"""Complete the immutable results/35 edition. Run on goblin with assertions."""
from collections import Counter, defaultdict
import csv
import gzip
import hashlib
import io
from pathlib import Path

import blc
import finish34 as old
import indices
import integrate as i
import order35 as src
import races
import restart
import scale as m
import strata
import towers as t

OUT=Path('results/order35')
parse=old.parse


def cases():
    for name,digest in [
            ('branches','52f6c7c7b6bb63c99d933f6446b14ca31253593863fa5e2bfbea56670a9aefd6'),
            ('frontier','16a44f7865bb1500604023859fd6201db4151a2e82dfeeeaf8766f0e03c632bc')]:
        assert hashlib.sha256((src.OUT/(name+'.csv')).read_bytes()).hexdigest()==digest
    groups=defaultdict(list)
    for b,j,v in src.read('frontier',src.OUT):
        if j=='expr':
            assert indices.render(indices.extract(blc.parse(b)))==v
        groups[v].append((b,j))
    return {j:(v,rows) for j,(v,rows) in enumerate(groups.items(),1)}


def feedback_models():
    # Transcribe U, F and the map abbreviations into explicit inner loops.
    for j,k,s,g,f in [
        (33,'x0-1','x0','x1^x1','@^x0'),(34,'x0-1','x0','x0^x1','@^x0'),
        (41,'2*x0-1','x0','x0^x1','@'),(43,'x0-3','x0','x0^x1','@'),
        (44,'x0-1','x0^x0','x0^x1','@'),(51,'x0-1','x0','(x1^x1)^x1','@'),
        (52,'x0*x0-1','x0','x1^x1','@'),(53,'x0^x0-1','x0','x1^x1','@'),
        (54,'x0-1','x0','(x0^x1)^x1','@'),(55,'x0-1','x0','x0^(x1^x1)','@'),
        (56,'x0*x0-1','x0','x0^x1','@'),(57,'x0^x0-1','x0','x0^x1','@'),
        (108,'x0-1','x0','x1^x1','x0^@')]:
        step=f.replace('@',f'iter({k},{s},x1 -> {g})')
        yield j,f'iter(n,n,x0 -> {step})'


def key(j):
    return 'H'+str(j) if j<200 else j


class Ledger:
    def __init__(self):
        self.cases=cases()
        self.labels={j:k for j,(k,_) in self.cases.items()}
        self.labels.update(feedback_models())
        self.labels.update({
            32:'T(iter(n,1,k -> k*T(2*k-1))-1)',
            126:'n^(iter(n-2,n,x0 -> n^(x0*x0))^n)',
            127:'iter(n,n,x0 -> n^((n^n)*x0))',
            128:'iter(n,n,x0 -> iter(n,x0,x1 -> n^x1)^n)',
            130:'iter(n,n,x0 -> iter(n,x0^n,x1 -> n^x1))',
            141:'F^n(n)^product(j=0..n-1,F^j(n))',
            142:'fold(j=n-1..0, F^n(n), z -> F^j(n)^z)',
        })
        self.forms={int(r):v for r,k,v in src.read('branches',src.OUT)}
        self.order=list(self.forms)
        self.legacy={j:tuple(map(int,r.split())) for j,_,_,_,_,r,_ in src.read('laws',src.OUT)}
        self.ids={}
        self.edges=[]
        self.checks=[]

    def assign(self,j,*r):
        assert j not in self.ids and all(k in self.forms for k in r),j
        self.ids[j]=r

    def insert(self,after,*js):
        for j in js:
            r=key(j)
            assert r not in self.forms
            self.forms[r]=i.display(self.labels[j])
            self.order.insert(self.order.index(after)+1,r)
            self.assign(j,r)
            after=r
        return after

    def finite(self):
        # Eliminate multiplication loops, including a numerical power outside.
        def reduce(e):
            if type(e)!=tuple:
                return i.polynomial(e)
            if e[0]=='iter':
                _,count,seed,x,step=e
                assert step==('*','n',x)
                return m.mul(reduce(seed),m.power(m.X,reduce(count)))
            return {'^':m.power,'*':m.mul}[e[0]](reduce(e[1]),reduce(e[2]))
        by_label={v:r for r,v in self.forms.items()}
        for j in [1,25,31,123,125,129,135,136,137,140,145]:
            v=reduce(parse(self.labels[j]))
            self.assign(j,by_label[strata.render(i.score(v))])

    def tree(self,j):
        if j<200:
            return parse(self.labels[j])
        return parse(self.forms[j][3:-5])

    def races(self):
        pool={j:self.tree(j) for j in range(2009,2078) if j!=2018}
        pool[2018]=parse(i.inner('x0','x0','x1^x1'))
        for j,g in enumerate(['n^x1','x0^x1','n^x1','x0^x1','x1^x1','x1^x1'],2003):
            s='n' if j in (2003,2004,2007) else 'x0'
            pool[j]=parse(f'iter(n,n,x0 -> iter(x0-1,{s},x1 -> {g}))')
        for j in range(33,113):
            e=self.tree(j)
            if list(t.loops(e[4])) and 'x0' in str(races.inner(e)[1]):
                pool[j]=e
        # Include all old anchors before new keys so ties preserve their ID.
        rep=key(143)
        prev=None
        seen=[]
        for j,sign,why in restart.feedback(pool):
            if prev is not None:
                self.edges.append((key(prev),'<' if sign else '=',key(j),why))
            if j>=200:
                assert sign and self.order.index(j)==self.order.index(rep)+1
                seen.append(j)
                rep=j
            elif sign:
                rep=self.insert(rep,j)
            else:
                self.assign(j,rep)
            prev=j
        assert seen==list(range(2003,2078))

    def cuts(self):
        for rank,js in {
                600:[127],1342:[93],1339:[95,97],1423:[98],1421:[101],
                1364:[102],1359:[49,110]}.items():
            for j in js:
                self.assign(j,rank)
        for j,k in [(2,3),(5,6),(10,11),(15,17),(71,72),(94,96),(117,118),(131,132)]:
            assert races.normal(self.tree(j))==races.normal(self.tree(k))
        for after,js in [
                (452,[21]),(465,[126]),(499,[141]),(566,[13]),(633,[15]),
                (840,[22,24,23]),(877,[2]),(878,[142]),(888,[14]),(955,[16]),
                (1025,[131]),(1026,[138]),(1243,[18]),(1303,[116]),
                (1304,[115,114,113,111,83]),(1311,[36,70]),
                (1320,[128,37,40]),(1329,[27,117,26]),(1335,[94]),(1337,[71]),
                (1339,[5]),(1342,[4]),(1358,[124,130]),
                (1407,[112,48,50,82]),(1408,[100]),(1410,[75]),
                (1415,[73,74]),(1420,[99]),(1421,[8]),(1423,[7]),
                (1508,[122]),(1509,[9,104]),(1659,[29]),(1662,[28]),
                (1745,[134]),(1746,[10,107]),(1970,[139]),(1975,[19]),
                (1981,[20,12]),(2000,[30]),(2002,[143]),(2077,[32]),
                (2079,[120,119,121]),(2088,[133])]:
            self.insert(after,*js)
        for j,k in [(2,3),(5,6),(10,11),(15,17),(71,72),(94,96),(117,118),(131,132)]:
            self.assign(k,*self.ids[j])
        self.insert(1996,144)
        self.forms[key(144)]=i.display('n^U(v,v-1,v)')
        self.ids[144]=(self.rank_n(),key(144))

    def rank_n(self):
        return next(k for k,v in self.forms.items() if v=='5*n + 6')

    def phase(self,j):
        e=self.tree(j)
        if e[0]=='iter' and list(t.loops(e[4])):
            return restart.block(e)
        return restart.phased(e)

    def coordinates(self):
        self.changes=[]
        for j,ref in [(13,566),(15,633)]:
            p,mapped=restart.coordinate(self.tree(ref))
            _,k,s,x,g=self.tree(j)
            assert (mapped[1],mapped[4])==(k,t.rewrite(g,x,'z'))
            assert t.compound(s,t.N)==t.compound(mapped[2],t.N)
            ceiling=self.tree(ref+1)
            assert ceiling==('^',self.tree(ref),i.NN)
            assert 0<t.compare(t.compound(p,t.N),t.ONE)
            assert 0<t.compare(i.P,t.compound(p,t.N))
            self.changes.append((key(j),ref,p,mapped))
        for j in (75,100,1411):
            p,mapped=restart.coordinate(races.inner(self.tree(j)))
            assert p=='x0' and mapped[1]=='n'
            self.changes.append((key(j),key(j),p,mapped))

    def certify(self):
        def edge(a,b,ans):
            assert ans and ans[0]==-1,(a,b,ans)
            left,right=(self.ids[j][0] if j<200 else j for j in (a,b))
            self.checks.append((left,right,ans[1]))
        for chain in [
                [2,878],[840,22,24,23,841],[888,14,889],[955,16,956],
                [1025,131,1026],[1243,18,1244],[1303,116,1304,115,114,113,111,83,1305],
                [36,70,1312],[1329,27,117,26,1330],[1337,71],[94,1336],
                [49,1360],[1408,100,1409],[1415,73,74,1416],[99,1421],
                [1508,122,1509],[1745,134,1746]]:
            for a,b in zip(chain,chain[1:]):
                edge(a,b,restart.phase_order(self.phase(a),self.phase(b)))
        for a,b in [(37,40),(112,48),(48,50),(50,82),(130,49)]:
            edge(a,b,restart.checkpoint(self.tree(a),self.tree(b)))
        for a,b in [(5,1340),(4,1343),(7,1424),(8,1422),(1335,94)]:
            v=t.orbit(self.tree(a))
            step=t.rewrite(v.step,'x','x1')
            inner=('iter','n','x0','x1',step)
            end=t.rewrite(v.finish,'x',inner)
            edge(a,b,restart.checkpoint(('iter','n','n','x0',end),self.tree(b)))
        end=parse('iter(n,n,x0 -> n^iter(n-1,x0,x1 -> x1^(n*x1)))')
        edge(71,1338,restart.checkpoint(self.tree(71),end))
        for a,b,_ in self.checks:
            assert self.order.index(a)<self.order.index(b)

    def complete(self):
        self.finite()
        self.cuts()
        self.races()
        self.coordinates()
        self.certify()
        assert self.ids.keys()==self.cases.keys(),self.cases.keys()-self.ids.keys()
        return self


def write(name,header,rows):
    with (OUT/(name+'.csv')).open('w') as f:
        src.csvfile(f,header).writerows(rows)


def publish(l):
    OUT.mkdir(exist_ok=True,parents=True)
    ranks={k:r for r,k in enumerate(l.order,1)}
    def vector(p):
        return tuple(ranks[k] for k in p)
    vs={p:vector(p)*(12//len(p)) for p in set(l.legacy.values())|set(l.ids.values())}
    assert all(len(v)==12 for v in vs.values()) and len(set(vs.values()))==len(vs)
    levels=strata.layers(vs)
    blocks=strata.blocks(vs,len(ranks)+1)
    keys=sorted(vs,key=lambda p:(levels[p],vs[p]))
    ids={p:j for j,p in enumerate(keys,1)}
    remap={j:ids[p] for j,p in l.legacy.items()}
    todo={b:ids[l.ids[j]] for j,(_,rows) in l.cases.items() for b,_ in rows}
    assert len(todo)==146
    counts=Counter()
    examples={}
    with ((OUT/'members.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out,gzip.open(src.OUT/'members.csv.gz','rt') as f):
        rows=csv.reader(f)
        w=csv.writer(out,lineterminator='\n')
        w.writerow(next(rows))
        for b,j in rows:
            k=remap[j] if j else todo.pop(b)
            w.writerow((b,k))
            counts[k]+=1
            if k not in examples or len(b)<len(examples[k]):
                examples[k]=b
    assert not todo and counts.total()==1625131 and len(counts)==len(ids)
    def size(p):
        return ' ; '.join(l.forms[k] for k in p)
    write('laws','law block layer members shortest branch_ranks size_formulas',
          ((ids[p],blocks[p],levels[p],counts[ids[p]],examples[ids[p]],
            ' '.join(map(str,vector(p))),size(p)) for p in keys))
    write('branches','rank previous_rank_or_case size_formula',
          ((ranks[k],k,l.forms[k]) for k in l.order))
    write('remap','old_law law',remap.items())
    write('resolutions','case program source law size_formulas',
          (('H'+str(j),b,source,ids[l.ids[j]],size(l.ids[j]))
           for j,(_,rows) in l.cases.items() for b,source in rows))
    write('feedback','left relation right proof',l.edges)
    write('coordinates','case transformed_loop exponent mapped',l.changes)
    write('phases','smaller larger proof',l.checks)
    pairs=[]
    for j,a in enumerate(keys):
        for b in keys[j+1:]:
            if blocks[a]!=blocks[b]:
                continue
            s=''.join('A' if x>y else 'B' if x<y else '=' for x,y in zip(vs[a],vs[b]))
            if len(set(s))>1:
                pairs.append((ids[a],ids[b],s))
    write('incomparable','A B winners_mod_12',pairs)
    print(counts.total(),len(ids),max(levels.values()),max(blocks.values()))
    print('new laws',len(ids)-len(remap),'pairs',len(pairs),'cross',sum(
        'A' in s and 'B' in s for _,_,s in pairs))
    print('joining old laws',sum(len(rows) for j,(_,rows) in l.cases.items()
                                  if ids[l.ids[j]] in remap.values()))


if __name__=='__main__':
    publish(Ledger().complete())
