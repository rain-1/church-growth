"""Compare against an archived record atlas using its original representatives."""
from pathlib import Path
import argparse
import csv
import sys
from records import read


def compare(first,current):
    def laws(path):
        return {j:program for j,_,_,_,_,program,*_ in read(path/'laws.csv')}

    def additions(path):
        return {b:j for _,b,_,_,j,*_ in read(path/'resolutions.csv')}

    old=laws(first)
    new=laws(current)
    by_code={b:j for j,b in new.items()}
    extra=additions(current)
    by_code.update(extra)
    remap={j:by_code[b] for j,b in old.items()}
    assert sorted(set(remap.values()),key=int)==list(remap.values())
    assert all(remap[j]==extra[b] for b,j in additions(first).items())
    back={v:k for k,v in remap.items()}

    def masks(path,translate):
        return {(translate[a],translate[b]):m
                for a,b,m in read(path/'incomparable.csv')
                if a in translate and b in translate}

    before=masks(first,{k:k for k in old})
    assert before==masks(current,back)
    print(len(remap),'laws in order and',len(before),'unchanged masks',file=sys.stderr)
    return remap


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first',type=Path,help='directory with previous laws, resolutions and incomparable CSVs')
    parser.add_argument('current',type=Path,default=Path('results/records37'),nargs='?')
    args=parser.parse_args()
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(('first_record','record'))
    writer.writerows(compare(args.first,args.current).items())
