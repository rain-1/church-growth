"""Search and replay in a separate process using lambweh's survey.py."""
from collections import Counter
import csv
import gzip
import json
from multiprocessing import Pool
from pathlib import Path
import signal
import sys


def stop(*_):raise TimeoutError


def solve(job):
    b,n=job
    bits='01'+b+'0000'+'01110'*n+'10'
    signal.signal(signal.SIGVTALRM,stop)
    signal.setitimer(signal.ITIMER_VIRTUAL,3)
    try:
        for m in ('head','full'):
            for goal in survey.goals(bits,m):
                _,p=survey.job((m,goal,True,False,None))
                if p and survey.check(m,goal,p)=='diverge':return b,n,m,goal,p
    except (TimeoutError,RecursionError,OverflowError,ValueError,AssertionError):
        pass
    finally:signal.setitimer(signal.ITIMER_VIRTUAL,0)


def search(n):
    with open(f'work/pass{n}') as src:
        jobs=[(b,x.find('?') if '?' in x else 0)
              for _,b,t,r,k,x in csv.reader(src) if t=='open' and ('?' in x or not x)]
    print(n,len(jobs),'trials',flush=True)
    with Pool(6) as pool,open(f'work/div{n}','w') as dest:
        for hit in pool.imap(solve,jobs):
            if hit:print(json.dumps(hit),file=dest,flush=True)


def import_head(n):
    # A diverging closed head is still forced with any Church input.
    with open(Path(sys.argv[1])/'all40.jsonl') as f:
        data={k:v for l in f for k,v in json.loads(l).get('certificates',{}).items()
              if v.get('rule')=='algebra'}
    with open(f'work/pass{n}') as f,open(f'work/head{n}','w') as out:
        for _,b,t,*_ in csv.reader(f):
            if t!='open':continue
            for a in (b,b[2:] if b.startswith('00') else ''):
                if a in data and survey.check('head',a,data[a])=='diverge':
                    print(json.dumps([b,0,'operator',a,data[a]]),file=out)
                    break


def restore(n):
    """Rebuild the working inputs from the checked-in proof bundle."""
    replay(n)
    Path('work').mkdir(exist_ok=True)
    with gzip.open(Path('results')/str(n)/'divergence.json.gz','rt') as f:
        proofs=json.load(f)
    for name,head in [('head',True),('div',False)]:
        with open(f'work/{name}{n}','w') as dest:
            for p in proofs:
                if (p[2]=='operator')==head:print(json.dumps(p),file=dest)


def replay(n):
    assert __debug__
    root=Path('results')/str(n)
    with (root/'resolutions.csv').open() as f:
        expected={row['program']:int(row['input']) for row in csv.DictReader(f) if row['proof']=='lambweh'}
    with gzip.open(root/'divergence.json.gz','rt') as f:
        proofs=json.load(f)
    for b,k,m,goal,p in proofs:
        assert k==expected.pop(b)
        if m=='operator':
            assert k==0 and b in (goal,'00'+goal)
            assert survey.check('head',goal,p)=='diverge'
            continue
        assert goal in survey.goals('01'+b+'0000'+'01110'*k+'10',m)
        assert survey.check(m,goal,p)=='diverge'
    assert not expected
    print(n,Counter(p[-1]['rule'] for p in proofs))


if __name__=='__main__':
    sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
    import survey
    for n in map(int,sys.argv[3:]):globals()[sys.argv[2]](n)
