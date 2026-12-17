"""Self-contained offline atlas of the through-35 numerical hierarchy."""
import base64
import gzip
import json
from pathlib import Path

import browse34
from order35 import OUT, read


def build():
    rows=[[int(block),int(height),list(map(int,r.split())),expr.split(' ; '),[]]
          for j,block,height,num,b,r,expr in read('laws',OUT)]
    front=[[int('1'+b,2),kind,v] for b,kind,v in read('frontier',OUT)]
    with gzip.open(OUT/'members.csv.gz','rt') as f:
        for b,j in browse34.list_reader(f):
            if j:
                rows[int(j)-1][-1].append(int('1'+b,2))
    count=sum(len(row[-1]) for row in rows)
    assert count+len(front)==1625131
    data=json.dumps([rows,front],separators=(',',':')).encode()
    blob=base64.b64encode(gzip.compress(data,compresslevel=6,mtime=0)).decode()
    common=Path('viewer.html').read_text().split('<style>')[1].split('</style>')[0]
    page=Path('viewer34.html').read_text()
    ids=dict(read('remap',OUT))
    previous=dict(read('remap'))
    a,b=(ids[previous[j]] for j in ['1270','1271'])
    links=Path('hierarchy.html').read_text().replace('highest 16','highest 23')
    links+='<p>The seven new diagonals use A, C, D and L. See <a href="https://github.com/rain-1/church-growth/blob/main/reports/45-reset.md">the comparison proof</a>. For open map equations h[0,u](x) = x^u.</p>'
    for old,new in [
        ('/*COMMON*/',common),('<!--FORMULAS-->',links),
        ('34 bits','35 bits'),('34 BITS','35 BITS'),('4,34','4,35'),('j<=34','j<=35'),
        ('0 to 5','0 to 6'),('Index from two','Formula on the tail'),
        ('Beyond the 32-bit champion','Seven new diagonals at 35 bits'),
        ('7,199,335','13,177,198'),('911,794','1,625,131'),
        ('We have placed 911,563 in the growth order. The remaining 231 could change the lead.',
         f'The fastest 23 laws are settled. The order below covers {count:,} programs. {len(front)} programs await placement.'),
        ('231 growth',f'{len(front)} growth'),('1304 1302',f'{len(rows)} {len(rows)-3}'),
        ('1304 1303',f'{len(rows)-2} {len(rows)-3}'),
        ('1270 1271',a+' '+b),('1270,1271',a+','+b),
        ('New leader vs 32 bits','Champion vs fastest new program'),
        ('Two self-applications','Carry vs reset'),
        ('retain the full numerical order','retain the order on placed laws'),
    ]:
        assert old in page,old
        page=page.replace(old,new)
    (OUT/'index.html').write_text(page.replace('/*DATA*/',blob))


if __name__=='__main__':
    build()
