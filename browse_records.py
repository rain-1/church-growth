"""Build the offline record atlas on goblin after records.py."""
import base64
import gzip
import json
from pathlib import Path

from records import OUT, BASE, read, order_key


def build():
    rows = [None]
    labels = {int(j):formula for j,_,formula in read(BASE/'branches.csv')}
    for j,s,l,old,new,b,orig,v,w,f,c,t in read(OUT/'laws.csv'):
        assert int(j)==len(rows)
        tokens = [tuple(map(int,x.split('@-'))) if '@' in x else (int(x),0) for x in v.split()]
        forms = [[labels[r],d] for r,d in tokens]
        keys = []
        for n in range(6):
            a,r,d = order_key(tokens[n%len(tokens)],n)
            keys.append(a*10000+r*3+d)
        rows.append(dict(id=int(j),s=int(s),layer=int(l),orig=orig,forms=forms,keys=keys,
                         wins=int(w),losses=int(f),crosses=int(c),ties=int(t),codes=[]))
    for b,j in read(OUT/'members.csv.gz'):
        rows[int(j)]['codes'].append(int('1'+b,2))
    # Delta encoding in each row, so nearby programs compress together.
    for row in rows[1:]:
        values = row['codes']
        values.sort()
        for i in range(len(values)-1,0,-1):
            values[i]-=values[i-1]
    open_bits = [b for b,*_ in read(Path('results/36/frontier.csv'))]
    peaks = {b:[ks,k,p] for b,j,ks,k,p in read(OUT/'exceptions.csv')}
    data = json.dumps([rows,open_bits,peaks],separators=(',',':')).encode()
    blob = base64.b64encode(gzip.compress(data,compresslevel=6,mtime=0)).decode()
    common = Path('viewer.html').read_text().split('<style>')[1].split('</style>')[0]
    html = Path('viewer_records.html').read_text().replace('/*COMMON*/',common)
    (OUT/'index.html').write_text(html.replace('/*DATA*/',blob))


if __name__=='__main__':
    build()
