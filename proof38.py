"""Tail proofs at size 38. Each test is a sufficient condition."""
import lift36
import numerals
import power35
import proof37
import tier37
from records import index


def check(g,n):
    if n>=2:
        a=power35.abstract(g,n,recognize_one=True)
        if a:
            if a[0]=='N':return True
            if a[0] in ('short','long','fork'):return False
    a=numerals.concrete(g,n,30000)
    if a is None and n<8:
        try:
            index(g,n)
            return True
        except (AssertionError,ValueError,RecursionError):
            pass
    return a


def infer(g):
    for n in (0,1):
        z=check(g,n)
        if z is False:return 'no','spine',n,''
        if z is None:return
    if v:=proof37.infer(g):
        return v
    for n in range(2,10):
        if check(g,n) is False:
            return 'no','spine',n,''
    y=lift36.extract(g,sandwich=True)
    if y:
        laws=(y,)
    else:
        laws=tuple(lift36.extract(g,t,sandwich=True) for t in (0,1))
    if all(laws) and all(check(g,n) is True for n in range(2,8)):
        return 'yes','transport',8,' ; '.join(laws)


def trial(item):
    j,g=item
    import signal
    from tier38 import Timeout
    def stop(*_):raise Timeout
    signal.signal(signal.SIGVTALRM,stop)
    signal.setitimer(signal.ITIMER_VIRTUAL,2)
    try:
        v=infer(g)
        if v:return (j,*v)
        return (j,'open',''.join({None:'?',True:'+',False:'-'}[check(g,n)] for n in range(5)),'',tier37.show(g))
    except (Timeout,RecursionError):
        return (j,'open','budget','',tier37.show(g))
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL,0)


def search():
    import csv
    from tier38 import groups
    from multiprocessing import Pool
    with Pool(9) as pool,open('work/third38','w') as dest:
        w=csv.writer(dest,lineterminator='\n')
        for row in pool.imap(trial,enumerate(groups(),1)):
            w.writerow(row)
            dest.flush()


if __name__=='__main__':search()
