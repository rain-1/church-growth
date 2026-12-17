"""Build a self-contained browser for the numerical hierarchy."""
import base64
import csv
import gzip
import json
from pathlib import Path

from order34 import OUT


def build(complete=False):
    folder=Path('results/order34') if complete else OUT
    def read(file):
        with (folder/(file+'.csv')).open() as f:
            return list(csv.reader(f))[1:]
    rows=[[int(block),int(height),list(map(int,r.split())),expr.split(' ; '),[]]
          for j,block,height,num,b,r,expr in read('laws')]
    if complete:
        front=[[int('1'+b,2),case,j] for case,b,j,_ in read('resolutions')]
    else:
        front=[[int('1'+b,2),kind,v] for b,kind,v in read('frontier')]
    with gzip.open(folder/'members.csv.gz','rt') as f:
        for b,j in list_reader(f):
            if j:
                rows[int(j)-1][-1].append(int('1'+b,2))
    data=json.dumps([rows,front],separators=(',',':')).encode()
    blob=base64.b64encode(gzip.compress(data,compresslevel=6,mtime=0)).decode()
    common=Path('viewer.html').read_text().split('<style>')[1].split('</style>')[0]
    page=Path('viewer34.html').read_text().replace('/*COMMON*/',common)
    if complete:
        ids=dict(read('remap'))
        page=page.replace('1304 1302',f"{len(rows)} {ids['1304']}").replace(
            '1304 1303',f"{len(rows)} {len(rows)-1}").replace(
            '1270 1271',ids['1270']+' '+ids['1271']).replace(
            '1270,1271',ids['1270']+','+ids['1271'])
        page=page.replace('New leader vs 32 bits','Winner vs previous leader').replace(
            'Two self-applications','Winner vs lists of lists').replace(
            'Beyond the 32-bit champion','A hierarchy in 33 bits').replace(
            'We have placed 911,563 in the growth order. The remaining 231 could change the lead.',
            f'They form {len(rows):,} eventual laws. All 231 former holdouts have positions.').replace(
            'Explore the 231 growth holdouts','Explore the 231 resolved programs').replace(
            'Choose a holdout','Choose a case')
        page='\n'.join("    if(k)box.innerHTML+=' · Resolved case '+k[1]" if 'if(k)box.innerHTML' in line
                       else line for line in page.split('\n'))
        page=page.replace('<!--FORMULAS-->',Path('hierarchy.html').read_text())
    else:
        page=page.replace('<!--FORMULAS-->','')
    (folder/'index.html').write_text(page.replace('/*DATA*/',blob))


def list_reader(src):
    rows=csv.reader(src)
    next(rows)
    yield from rows


if __name__=='__main__':
    import sys
    build("--complete" in sys.argv)
