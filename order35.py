"""Conservative insertion into the complete through-34 order."""
import csv
import gzip
import io
from collections import Counter, defaultdict
from functools import cmp_to_key

import blc
import finish34 as old
import indices
import integrate as i
import lifts
import models35
import order34
import scale as m
import strata as s
import tier35
import towers as t
from census32 import csvfile
from tier35 import OUT


def read(name,folder=old.OUT):
    with (folder/(name+'.csv')).open() as f:
        yield from list(csv.reader(f))[1:]


def write(name,header,rows):
    with (OUT/(name+'.csv')).open('w') as f:
        csvfile(f,header).writerows(rows)


def details():
    with open('work/details35') as f:
        yield from csv.reader(f)



def ordinary(k,e):
    if a:=lifts.flatten(k):
        return a
    if 'x1' in k or 'iter(iter' in k or len(set(t.loops(e)))!=1:
        return
    _,clock,seed,v,g=next(t.loops(e))
    while type(seed)==tuple and seed[0]=='iter' and t.rewrite(seed[4],seed[3],'x')==t.rewrite(g,v,'x'):
        seed=seed[2]
    if 'iter' in indices.render(seed) or 'iter' in indices.render(clock):
        return
    return t.orbit(e)


class Ledger:
    def __init__(self):
        self.legacy={j:tuple(map(int,r.split())) for j,_,_,_,_,r,_ in read('laws')}
        self.forms={int(r):v for r,j,v in read('branches')}
        self.order=list(self.forms)
        self.by_label={v:r for r,v in self.forms.items()}
        self.rank={int(j) if j.isdigit() else j:int(r) for r,j,v in read('branches')}
        remap=dict(read('remap'))
        back={j:remap[r] for j,r in old.read('remap')}
        self.expr={k:self.legacy[back[j]] for b,j,r,k in order34.read('recurrences')}
        self.edges=[]
        self.res={}
        self.indices={}

    def prepare(self):
        extra={}
        seen=set(self.expr)
        def profile(b,vals):
            if any(v not in self.by_label and ('profile',v) not in extra for v in vals):
                for v,form in zip(vals,s.profile(blc.parse(b)),strict=True):
                    if v not in self.by_label:
                        if s.kind((form,))=='iterated growth':
                            assert v=='5*g1^n + 6'
                            continue
                        extra['profile',v]=form
        for b,d,*vals in order34.details():
            if d=='profile':
                profile(b,vals)
            elif d=='expr' and vals[0] not in seen:
                k=vals[0]
                seen.add(k)
                if k not in (lifts.A,lifts.B,lifts.C,lifts.DPOWER):
                    if f:=order34.closed(k,indices.extract(blc.parse(b))):
                        extra[k]=f
        # Include the old finite representatives even if the label is known.
        for b,d,*vals in order34.details():
            if d=='profile' and any(v not in BASE and ('profile',v) not in extra for v in vals):
                for v,form in zip(vals,s.profile(blc.parse(b)),strict=True):
                    if v not in BASE:
                        extra['profile',v]=form
        with gzip.open(old.OUT/'members.csv.gz','rt') as src:
            members=(row for row in csv.reader(src) if len(row[0]) in (33,34))
            for (b,j),(a,d,*vals) in zip(members,order34.details(),strict=True):
                assert a==b
                if d=='expr':
                    assert self.expr.setdefault(vals[0],self.legacy[j])==self.legacy[j]
        bypass={b:(j,k) for j,b,_,_,_,k in read('resolutions',OUT) if k}
        missing=defaultdict(list)
        loops={}
        self.unsupported=[]
        for b,d,*vals in details():
            if d=='missing':
                if b in bypass:
                    self.indices[b]=bypass[b]
                else:
                    missing[tier35.simplify(blc.parse(b))].append(b)
            elif d=='profile':
                profile(b,vals)
            elif vals[0] not in seen:
                k=vals[0]
                seen.add(k)
                if k in self.expr:
                    continue
                try:
                    e=indices.extract(blc.parse(b))
                    if f:=order34.closed(k,e):
                        extra[k]=f
                    elif a:=ordinary(k,e):
                        t.check(a)
                        loops[k]=a
                except (m.Unknown,AssertionError,ValueError,KeyError,TypeError):
                    self.unsupported.append(k)
        ledger=[]
        for name,tree,group,kind,step,k in models35.models(missing):
            ledger.append((name,tree,len(group),kind,step,k))
            for b in group:
                self.indices[b]=name,k
        write('models','case reduced_program members type update index',ledger)
        print('models',len(self.indices),'extra',len(extra),'loops',len(loops),'skip',len(self.unsupported),flush=True)
        return extra,loops

    def finite(self,extra):
        groups=i.finite(extra)
        anchors={}
        add={}
        for pos,(g,v) in enumerate(groups):
            if v in self.by_label:
                anchors[pos]=self.by_label[v]
            elif any(k in extra for k in g):
                add[pos]=v
        assert set(range(1,310))-set(anchors.values())=={56,57,117,118,120,174,175}
        assert list(anchors.values())==sorted(set(anchors.values()))
        for pos,v in add.items():
            r=max((r for j,r in anchors.items() if type(r)==int and j<pos),default=0)
            q=min((r for j,r in anchors.items() if j>pos),default=310)
            if (r,q)==(119,121):
                assert v=='5*n^(3^(n^n)) + 6'
                q=120
            assert q==r+1
            name='f'+str(pos)
            self.order.insert(self.order.index(q),name)
            self.forms[name]=v
            anchors[pos]=name
        for pos,r in anchors.items():
            g,v=groups[pos]
            for k in g:
                if type(k)==tuple:
                    self.by_label[k[1]]=r
                elif type(k)==str:
                    self.expr[k]=(r,)

    def orbits(self,loops):
        numeric={j:self.forms[r] for j,r in self.rank.items() if type(j)==int}
        pool={self.rank[j]:v for j,v in old.old_orbits(numeric)}
        for j,k,v in old.ordinary():
            if j in self.rank:
                pool[self.rank[j]]=v
        def cmp(a,b):
            return t.compare(a.speed,b.speed) or t.compare(t.probe(a),t.probe(b))
        order=sorted([*pool,*loops],key=lambda k:cmp_to_key(cmp)(pool.get(k) or loops[k]))
        assert [k for k in order if k in pool]==sorted(pool)
        left=None
        right=iter(sorted(pool))
        end=next(right)
        for k in order:
            if k in pool:
                assert k==end
                left=k
                end=next(right,None)
                last=k
                continue
            if not left:
                continue
            a=t.relation(pool[last],loops[k])
            b=t.relation(loops[k],pool[end]) if end else None
            if a and a[0]==0:
                r=last
                self.edges.append((last,'=',k,a[1]))
            elif b and b[0]==0:
                r=end
                self.edges.append((k,'=',end,b[1]))
            elif a and b and a[0]<0 and b[0]<0 and end==left+1:
                self.order.insert(self.order.index(end),k)
                self.forms[k]=i.display(k)
                self.edges.extend([(last,'<',k,a[1]),(k,'<',end,b[1])])
                pool[k]=loops[k]
                last=r=k
            else:
                continue
            self.expr[k]=(r,)
        print('orbits placed',len(set(loops)&self.expr.keys()),flush=True)
        write('orbits','left relation right proof',self.edges)


    def derived(self,loops):
        # Reduce particular maps by induction before sending them to the orbit prover.
        for cases,step,count,finish in [
            ('g1','x0^x0','n','@^n'),('O19','x0^x0','n*n-n','@'),
            ('M10','x0^x0','n-1','@'),('M37 M91','x0^x0','n*n','@'),
            ('M45 M93','n^x0','n*n','@'),('M47','n^x0','2*n','@'),
            ('M114','n^x0','n+1','@'),('M53','n^x0','(n^n)-3','@'),
            ('M60','n^x0','n','@^(n^n)'),('M62 M112','n^x0','n+2','@'),
            ('M70','x0^x0','n-1','n^@'),('M88','n^x0','2*n','@'),
            ('M100','n^x0','(n^n)+1','@'),('M110','n^x0','n','n^(@^n)'),
            ('M36','x0^(x0^n)','n','@'),('M52','n^(x0*x0)','n-2','n^@'),
            ('M107','n^(x0*x0)','n-2','n^(n^@)'),
            ('M75','(n^x0)^n','n','@'),('M81','(n^n)^x0','n','@'),
            ('M31','n^x0','n-2','n^(@^(n*n))'),('M32 M46','n^x0','n-1','n^(@^n)'),
            ('M33 M34','n^x0','n-2','n^(@^n)'),('M35','n^(x0*x0)','n-2','n^(@^n)'),
            ('M65','n^x0','n-2','n^((n^n)^@)'),('M76','(x0^x0)^x0','n','@'),
            ('M77','x0^(x0^x0)','n','@'),('M84','n^(x0^n)','n','@')]:
            k=finish.replace('@',f'iter(({count}), n, x0 -> ({step}))')
            a=t.orbit(old.parse(k))
            t.check(a)
            if k not in self.expr:
                loops[k]=a
            for name in cases.split():
                self.rewritten[name]=k

    def exceptional(self):
        for name,k in self.rewritten.items():
            if k in self.expr:
                self.res[name]=self.expr[k]
        if 'g1' in self.res:
            self.by_label['5*g1^n + 6'],=self.res['g1']
        fixed={'0':1,'n':9,'2*n':13,'n*n':16,'n*(n+1)':18,'n^n':33,
               'n^n+1':34,'n^(n^n)':60,'n^P':60,'T(n-1)':320,'T(n)':332,
               'F^n(n)':350,'a(J^n(1))':1408,'T(p+1)':312,
               'n^(n^(p+1))':57,'n^(n^(n^(p+1)))':118,'n^(n^(n^(n^p)))':174}
        for j,r in {14:1348,15:1338,17:1336,26:1342,27:350,39:908,54:60,55:350,
                    57:332,59:81,72:81,78:60,79:89,82:332,89:1347,90:89,109:127}.items():
            self.res['M'+str(j)]=(r,)
        models={j:(step,k) for j,_,_,ty,step,k in read('models',OUT)}
        for after,js in [(1427,[74,87,111]),(1428,[61]),(1430,[80]),(1434,[42]),(1438,[99])]:
            for j in js:
                name='M'+str(j)
                step,k=models[name]
                assert step in models35.HIGH
                self.forms[name]=i.display(k)
                self.order.insert(self.order.index(after)+1,name)
                self.res[name]=(name,)
                after=name
        for after,key,k in [(57,'l2','n^(n^(p+2))'),(120,'r1','n^(n^(r+1))'),
                            (312,'tp','n^(T(p)^n)'),(315,'tp2','T(p+2)'),(1059,'tr','T(r+1)')]:
            assert self.order[self.order.index(after)+1]==after+1
            self.order.insert(self.order.index(after)+1,key)
            fixed[k]=key
            self.forms[key]=i.display(k)
        fixed['n^(n^(n^r))']=175
        for name,k in self.indices.values():
            vals=k.split(' ; ')
            if all(x in fixed for x in vals):
                self.res[name]=tuple(fixed[x] for x in vals)

    def lookup(self,b,d,*vals):
        if d=='profile':
            if all(v in self.by_label for v in vals):
                return tuple(self.by_label[v] for v in vals)
        elif d=='expr':
            return self.expr.get(vals[0])
        else:
            return self.res.get(self.indices[b][0])

    def publish(self):
        self.exceptional()
        counts=Counter()
        examples={}
        for j,_,_,n,b,*_ in read('laws'):
            p=self.legacy[j]
            counts[p]=int(n)
            examples[p]=b
        front=[]
        deriv=[]
        maps={j:step for j,_,_,ty,step,k in read('models',OUT) if ty=='map'}
        for b,d,*vals in details():
            p=self.lookup(b,d,*vals)
            if b in self.indices:
                j,k=self.indices[b]
                deriv.append((b,j,p))
            if p:
                counts[p]+=1
                examples.setdefault(p,b)
            else:
                if d=='missing':
                    if j in maps:
                        k+=' with h[i+1,u](x) = '+maps[j]
                    front.append((b,j,k))
                else:
                    front.append((b,d,' ; '.join(vals)))
        assert counts.total()+len(front)==1625131
        write('frontier','program source expression',front)
        used={k for p in counts for k in p}
        keys=[k for k in self.order if k in used]
        assert len(set(keys))==len(keys)==len(used)
        ranks={k:r for r,k in enumerate(keys,1)}
        def vector(p):
            return tuple(ranks[k] for k in p)
        vs={p:vector(p)*(12//len(p)) for p in counts}
        assert all(len(v)==12 for v in vs.values()) and len(set(vs.values()))==len(vs)
        levels=s.layers(vs)
        blocks=s.blocks(vs,len(keys)+1)
        laws=sorted(vs,key=lambda p:(levels[p],vs[p]))
        ids={p:j for j,p in enumerate(laws,1)}
        print('placed',counts.total(),'open',len(front),'laws',len(ids),'layers',max(levels.values()),flush=True)
        write('laws','law block layer members shortest branch_ranks size_formulas',
              ((ids[p],blocks[p],levels[p],counts[p],examples[p],' '.join(map(str,vector(p))),
                ' ; '.join(self.forms[r] for r in p)) for p in laws))
        write('branches','rank old_rank_or_label size_formula',
              ((ranks[k],k,self.forms[k]) for k in keys))
        write('remap','old_law law',((j,ids[p]) for j,p in self.legacy.items()))
        write('derivations','program case law',((b,j,ids.get(p,'')) for b,j,p in deriv))
        with ((OUT/'members.csv.gz').open('wb') as raw,
              gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
              io.TextIOWrapper(buf) as out,gzip.open(old.OUT/'members.csv.gz','rt') as src):
            w=csvfile(out,'program law')
            rows=csv.reader(src)
            next(rows)
            for b,j in rows:
                w.writerow((b,ids[self.legacy[j]]))
            for row in details():
                w.writerow((row[0],ids.get(self.lookup(*row),'')))


BASE={v for j,v in order34.read('branches')}

if __name__=='__main__':
    l=Ledger()
    extra,loops=l.prepare()
    l.finite(extra)
    l.rewritten={}
    l.derived(loops)
    l.orbits(loops)
    l.publish()
