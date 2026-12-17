"""Extend the immutable 34-bit edition. See notes 39–41 for the cuts."""
import ast
import csv
import gzip
import hashlib
import io
from collections import Counter
from pathlib import Path

import blc
import diagonals
import indices
import integrate as i
import lifts
import pairs
import strata
import towers as t

SRC=Path('results/34')
OUT=Path('results/order34')


def read(name):
    with (SRC/(name+'.csv')).open() as src:
        return list(csv.reader(src))[1:]


def cases():
    # Case numbers in the mathematical proof refer to this exact edition.
    assert hashlib.sha256((SRC/'frontier.csv').read_bytes()).hexdigest()==(
        '7207e8dbd6cdd814fec6b96ea8377d9bda9f415ceeeec3ee8266159d7901d5a8')
    count=Counter()
    for bits,kind,key in read('frontier'):
        count[kind]+=1
        name=kind[0].upper()+str(count[kind])
        f=blc.parse(bits)
        if key:
            assert indices.render(indices.extract(f))==key
        yield name,bits,key or diagonals.classify(f)


def parse(k):
    """Read a fully parenthesized index from the earlier orbit ledger."""
    def visit(node):
        if type(node)==ast.Name:
            return node.id
        if type(node)==ast.Constant:
            return node.value
        if type(node)==ast.BinOp:
            op={ast.Pow:'^',ast.Sub:'-',ast.Add:'+',ast.Mult:'*'}[type(node.op)]
            return op,visit(node.left),visit(node.right)
        assert node.func.id=='iter' and len(node.args)==4
        return ('iter',*map(visit,node.args))
    return visit(ast.parse(k.replace('->',',').replace('^','**'),mode='eval').body)


def old_orbits(forms):
    old=i.ordinary()
    anchors=dict(zip([5759,5766,5774,5794,5805,5808,5847,5891,5896,6068,6365,6521],
                     i.anchors.values(),strict=True))
    for j,v in forms.items():
        if not 5759<=j<=6736 or j in (6353,6355,6362):
            continue
        k=v[3:-5]
        if k!=i.binary:
            yield j,anchors.get(j) or old.get(k) or lifts.flatten(k) or t.orbit(parse(k))


def ordinary():
    # Derived from the append, map and reversal schemas.
    for js,step,count,finish in [
        ('2 74','n^x0','2*n-2','@'), ('7','n^x0','n-2','n^(@^n)'),
        ('8','x0^(n*(x0^n))','n','@'), ('16 32 34 42 72 73 88','n^x0','n','@'),
        ('18','n^(x0^x0)','n-2','n^@'), ('20','x0^x0','n','@^(n^n)'),
        ('22','n^x0','n','@'), ('25','x0^x0','n-1','@^n'),
        ('38','n^x0','(n^n)+1','@'), ('44 105','x0^x0','n','n^(@^n)'),
        ('46','n^x0','n+2','@'), ('55','x0^(x0^x0)','n','@'),
        ('56','n^x0','n*n','@'), ('57','n^(x0*x0)','n','@'),
        ('59 61','x0^(n*x0)','n','@'), ('62','n^(x0^x0)','n','@'),
        ('64','x0^(n^x0)','n','@'), ('65','x0^(x0^n)','n','@'),
        ('71','x0^x0','n-1','n^@'), ('75','x0^x0','n+1','@^n'),
        ('17 92','n^x0','n-1','@')]:
        for j in js.split():
            seed='(n^(n^n))' if j=='22' else 'n'
            expr=finish.replace('@',f'iter(({count}), {seed}, x0 -> ({step}))')
            yield 'D'+j,expr,t.orbit(parse(expr))
    for c,count in [(40,'3*n'),(109,'4*n')]:
        expr=f'iter(({count}), n, x0 -> (n^x0))'
        yield 'C'+str(c),expr,t.orbit(parse(expr))


class Ledger:
    def __init__(self):
        self.legacy={j:tuple(map(int,r.split())) for j,_,_,_,_,r,_ in read('laws')}
        used={v for p in self.legacy.values() for v in p}
        self.forms={int(j):v for j,v in read('branches') if int(j) in used}
        self.order=list(self.forms)
        self.laws={}
        self.labels={k:v for k,b,v in cases()}
        self.edges=[]

    def assign(self,names,*keys):
        for name in names.split():
            if name.isdigit():
                name='D'+name
            assert name not in self.laws and all(k in self.forms for k in keys),name
            self.laws[name]=keys

    def insert(self,after,*entries):
        pos=self.order.index(after)+1
        for item in entries:
            if type(item)==tuple:
                k,v=item
            else:
                k=item.split()[0]
                v=self.labels[k]
            assert v and k not in self.forms,k
            self.order.insert(pos,k)
            pos+=1
            self.forms[k]=i.display(v)
            if type(item)==str:
                self.assign(item,k)

    def orbits(self):
        pool=dict(old_orbits(self.forms))
        for k,v,a in ordinary():
            pool[k]=a
            self.labels[k]=v
        prev=representative=None
        kept=[]
        for k,sign,proof in t.chain(pool):
            if prev is not None:
                self.edges.append((prev,'=' if not sign else '<',k,proof))
            if type(k)==int:
                assert sign
                kept.append(k)
                representative=k
            elif sign:
                self.insert(representative,k)
                representative=k
            else:
                self.assign(k,representative)
            prev=k
        assert kept==sorted(kept)

    def fixed(self):
        a=self.assign
        z,n,p,q=2,131,3104,4693
        a('1',z)
        a('3 53',z,n)
        a('6 15',n,z)
        a('94 95',n,z,z)
        a('13 14 69 70',q,n)
        a('19',4998)
        a('24',q,p)
        a('26 33 36 86 87 91 93 96',n)
        a('30 82',n,p)
        a('31 84 85',q)
        a('40 41 81 83 100 101 103 104 112',p,n)
        a('43',5323)
        a('48 111',q,p)
        self.insert(4514,('l','n^(n^p)'),('l1','n^(n^(p+1))'))
        self.insert(5192,('m','n^(n^(n^p))'),('m1','n^(n^(n^(p+1)))'))
        self.insert(5193,('r','n^(n^r)'))
        self.insert(5494,('mm','n^(n^(n^(n^p)))'),('rr','n^(n^(n^r))'))
        self.insert(5757,('t','T(p)'),('f','F^p(n)'),('t1','T(p+1)'),
                    ('ef','n^F^p(n)'),('ff','F^(p+1)(n)'),
                    ('efn','n^(F^p(n)^n)'),('eef','n^(n^F^p(n))'),
                    ('eff','n^F^(p+1)(n)'),('fff','F^(p+2)(n)'))
        self.insert(6500,('rf','n^F^r(n)'),('rf1','F^(r+1)(n)'))

    def lists(self):
        self.insert(6738,('e','E^p(n)'),('ne','n^E^p(n)'),
                    ('en','n^(E^p(n)^n)'),('nne','n^(n^E^p(n))'))
        self.insert(6742,('vn','n^(v^n)'),('nnv','n^(n^v)'))
        self.insert(6743,('nq1','n^E(q)'),('nhp','n^H^p(P)'),
                    ('ne1','n^E^(p+1)(n)'),('ens','E(n*E^p(n))'),
                    ('uv','n^U(v,v,n)'),('uvn','U(v,v*n,n)'),
                    ('eq','E(E(q))'),('uh','U(H^p(P),H^p(P),n)'))
        self.insert(6770,('re','n^E^r(n)'),('rh','n^H^r(n)'),
                    ('re1','E^(r+1)(n)'),('ruh','U(H^r(n),H^r(n),n)'))

        by_formula={v:k for k,v in self.forms.items()}
        self.paired={}
        for name,b,_ in cases():
            values=pairs.extract(blc.parse(b))
            if values:
                self.paired[name]=values
                self.assign(name,*(by_formula[i.display(x)] for x in values))
        assert len(self.paired)==22

    def check_prefixes(self):
        # The first phase and total height suffice on these sides of a cut.
        # Compare using note 33 with a fictitious continuation at equal height.
        old=dict(old_orbits({k:v for k,v in self.forms.items() if type(k)==int}))
        self.prefixes=[]
        for name,step,count,offset,finish,below,above in [
                ('C50',i.F,2,-1,'x',None,6058),
                ('C1',i.E,2,0,'x',None,6063),
                ('C2',i.F,2,0,'x',6086,None),
                ('C108',('^','n',('*','n','x')),2,0,'x',None,6131),
                ('C111',('^','n',i.S),2,0,'x',6191,None),
                ('C33',i.E,3,-1,'x',6240,6241),
                ('C117',('^','x',('^','x',('*',('*','n','x'),'n'))),2,0,i.E,6350,None)]:
            q=i.loop(step,t.mul(t.N,t.const(count)),offset,finish)
            for j in (below,above):
                if j:
                    a,b=(q,old[j]) if j==below else (old[j],q)
                    assert t.separation(a,b),name
                    self.prefixes.append((name,'>' if j==below else '<',j))

    def phases(self):
        self.check_prefixes()
        self.labels.update(D11='iter(n,n,x -> U(x,n,x^n))',D58='U(F^n(n),n,n)',
                           D4='iter(n,n,x -> U(x,x-1,n))',D5='iter(n,n,x -> U(n,x-1,x))')
        put=self.insert
        put(6057,'C50 D58')
        put(6061,'C41')
        put(6062,'C1')
        put(6086,'C2 C35')
        put(6130,'C108')
        put(6191,'C111')
        put(6240,'C33')
        put(6350,'C117')
        put(6352,'C62','C64')
        put(6362,'C52')
        put(6370,'C55 D9','C6')
        put(6376,'C93 C94')
        put(6378,'C92')
        put(6391,'D11')
        put(6398,'C60')
        put(6421,'C63 C104','C79','C30','C97','C59')
        put(6428,'C96')
        put(6429,'C95')
        put(6474,'C105')
        put(6562,'C47','C3','C48','C39')
        put(6604,'C106')
        put(6736,'C45 C46 C114 C115 C116','C37','C113','C36')
        put(6737,'C34 C44','C110','C38','C32 C43','C112','C107','C31 C42')
        put(6746,'D4','D5')
        self.assign('54',6746)

    def races(self):
        import races
        pool={}
        for k,v in self.labels.items():
            if k.startswith('C') and k not in self.laws:
                pool[k]=parse(v)
        for j in range(6750,6764):
            if j in self.forms:
                pool[j]=parse(self.forms[j][3:-5] if j!=6755 else i.inner('x0','x0','x1^x1'))
        prev=rep=None
        self.race_edges=[]
        for k,sign,proof in races.chain(pool):
            if prev is not None:
                self.race_edges.append((prev,'=' if not sign else '<',k,proof))
            if type(k)==int:
                assert sign and (rep is None or self.order.index(k)==self.order.index(rep)+1)
                rep=k
            elif sign:
                self.insert(rep,k)
                rep=k
            else:
                self.assign(k,rep)
            prev=k
        assert prev==6763

    def complete(self):
        self.orbits()
        self.fixed()
        self.lists()
        self.phases()
        self.races()
        for formula in diagonals.ORDER:
            names=[k for k,v in self.labels.items() if v==formula]
            assert names
            self.insert(self.order[-1],' '.join(names))
        assert set(self.laws)==set(self.labels)
        assert [j for j in self.order if type(j)==int]==sorted(set(
            j for p in self.legacy.values() for j in p))
        assert set(self.forms)==set(self.order)
        return self


def write(name,heading,rows):
    with (OUT/(name+'.csv')).open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(heading.split())
        w.writerows(rows)


def publish(l):
    OUT.mkdir(exist_ok=True)
    ranks={k:j for j,k in enumerate(l.order,1)}
    vectors=set(l.legacy.values())|set(l.laws.values())
    def rank(p):
        return tuple(ranks[k] for k in p)
    vs={p:rank(p)*(12//len(p)) for p in vectors}
    assert len(set(vs.values()))==len(vs)
    levels=strata.layers(vs)
    blocks=strata.blocks(vs,len(l.order)+1)
    keys=sorted(vs,key=lambda p:(levels[p],vs[p]))
    ids={p:j for j,p in enumerate(keys,1)}
    remap={j:ids[p] for j,p in l.legacy.items()}
    todo={b:ids[l.laws[k]] for k,b,_ in cases()}
    counts=Counter()
    examples={}
    with ((OUT/'members.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out,gzip.open(SRC/'members.csv.gz','rt') as f):
        rows=csv.reader(f)
        w=csv.writer(out,lineterminator='\n')
        w.writerow(next(rows))
        for b,old in rows:
            j=remap[old] if old else todo.pop(b)
            w.writerow((b,j))
            counts[j]+=1
            if j not in examples or len(b)<len(examples[j]):
                examples[j]=b
    assert not todo and counts.total()==911794 and len(counts)==len(ids)
    def text(p):
        return ' ; '.join(l.forms[k] for k in p)
    write('laws','law block layer members shortest branch_ranks size_formulas',
          ((ids[p],blocks[p],levels[p],counts[ids[p]],examples[ids[p]],
            ' '.join(map(str,rank(p))),text(p)) for p in keys))
    write('branches','rank old_rank_or_label size_formula',
          ((ranks[k],k,l.forms[k]) for k in l.order))
    write('remap','old_law law',remap.items())
    write('resolutions','case program law size_formulas',
          ((k,b,ids[l.laws[k]],text(l.laws[k])) for k,b,_ in cases()))
    for name,edges in [('orbits',l.edges),('races',l.race_edges)]:
        write(name,'left relation right proof',edges)
    write('prefixes','case relation old_rank',l.prefixes)
    def pairs():
        for j,a in enumerate(keys):
            for b in keys[j+1:]:
                if blocks[a]!=blocks[b]:
                    continue
                s=''.join('A' if x>y else 'B' if x<y else '=' for x,y in zip(vs[a],vs[b]))
                if len(set(s))>1:
                    yield ids[a],ids[b],s
    inc=list(pairs())
    write('incomparable','A B winners_mod_12',inc)
    print(counts.total(),len(ids),max(levels.values()),max(blocks.values()))
    print('new laws',len(ids)-len(remap),'pairs',len(inc),'cross',sum(
        'A' in s and 'B' in s for _,_,s in inc))
    print('previous',*(remap[str(j)] for j in (1270,1271,1302,1304)))


if __name__=='__main__':
    publish(Ledger().complete())
