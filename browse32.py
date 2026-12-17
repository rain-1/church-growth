"""Build a self-contained offline browser from the published ledgers."""
import argparse
import base64
import csv
import gzip
import json
from pathlib import Path
from census32 import OUT
from leaders import RULES


def read(name,folder=OUT):
    with (folder/name).open() as src:
        return list(csv.reader(src))[1:]


def build(integrated=False):
    folder = Path("results/order32") if integrated else OUT
    forms = [x for i,x in read('branches.csv',folder)]
    rows = [[int(block),int(layer),kind,list(map(int,ranks.split())),[]]
            for i,block,layer,kind,period,size,b,ranks,expr in read('laws.csv',folder)]
    exception = []
    with gzip.open(folder/'programs.csv.gz','rt') as src:
        reader = csv.reader(src)
        next(reader)
        for b,d,a,e,r,k,i in reader:
            n = int('1'+b,2)
            tag = 'A' if a == 'yes' else {'yes':'E','no':'N','open':'U'}[e]
            if not i or d != 'total':
                exception.append([n,[d,tag,bool(i)]])
            if i:
                rows[int(i)-1][4].append(n*4+'AENU'.index(tag))
    extra = [[int('1'+b,2),expr] for b,k,expr in read('indices.csv')]
    top = [[int('1'+b,2),RULES[int(i)-1][-1]] for i,b,e in read('leaders.csv')]
    numerals = [[int(i),int(b),int(h)] for i,b,h,*_ in read('numerical.csv',folder)] if integrated else []
    data = json.dumps([forms,rows,exception,extra,top,numerals],separators=(',',':')).encode()
    blob = base64.b64encode(gzip.compress(data,compresslevel=5,mtime=0)).decode()
    common = Path('viewer.html').read_text().split('<style>')[1].split('</style>')[0]
    page = Path('viewer32.html').read_text().replace('/*COMMON*/',common)
    (folder/'index.html').write_text(page.replace('/*DATA*/',blob))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--integrated', action='store_true')
    build(parser.parse_args().integrated)
