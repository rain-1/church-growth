"""Build a self-contained browser for the numerical hierarchy."""
import base64
import csv
import gzip
import json
from pathlib import Path

from order34 import OUT


def build():
    def read(file):
        with (OUT/(file+'.csv')).open() as f:
            return list(csv.reader(f))[1:]
    rows=[[int(block),int(height),list(map(int,r.split())),expr.split(' ; '),[]]
          for j,block,height,num,b,r,expr in read('laws')]
    front=[[int('1'+b,2),kind,v] for b,kind,v in read('frontier')]
    with gzip.open(OUT/'members.csv.gz','rt') as f:
        for b,j in list_reader(f):
            if j:
                rows[int(j)-1][-1].append(int('1'+b,2))
    data=json.dumps([rows,front],separators=(',',':')).encode()
    blob=base64.b64encode(gzip.compress(data,compresslevel=6,mtime=0)).decode()
    common=Path('viewer.html').read_text().split('<style>')[1].split('</style>')[0]
    page=Path('viewer34.html').read_text().replace('/*COMMON*/',common)
    (OUT/'index.html').write_text(page.replace('/*DATA*/',blob))


def list_reader(src):
    rows=csv.reader(src)
    next(rows)
    yield from rows


if __name__=='__main__':
    build()
