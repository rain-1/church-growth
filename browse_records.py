"""Build the offline record atlas on goblin after records.py."""
import base64
import gzip
import json
from pathlib import Path

from records import OUT, BASE, read, order_key


def build(extended=False, final=False, tier37=False):
    final = final or tier37
    extended = extended or final
    if extended:
        import records36
        out=records36.OUT
        order=records36.position
        if final:
            import final36
            out,order=final36.OUT,final36.position
        if tier37:
            import records37
            out,order=records37.OUT,records37.position
        labels={int(j):v for j,v in read(out/'branches.csv')}
    else:
        out=OUT
        order=order_key
        labels={int(j):v for j,_,v in read(BASE/'branches.csv')}
    placed=0
    rows = [None]
    for j,s,l,old,new,b,orig,v,w,f,c,t in read(out/'laws.csv'):
        placed+=int(new)
        assert int(j)==len(rows)
        tokens = [tuple(map(int,x.split('@-'))) if '@' in x else (int(x),0) for x in v.split()]
        forms = [[labels[r],d] for r,d in tokens]
        keys = []
        for n in range(12 if tier37 else 6):
            a,r,d = order(tokens[n%len(tokens)],n)
            keys.append((a,r,d) if tier37 else a*100000+r*10+d)
        rows.append(dict(id=int(j),s=int(s),layer=int(l),orig=orig,forms=forms,keys=keys,
                         wins=int(w),losses=int(f),crosses=int(c),ties=int(t),codes=[]))
    for b,j in read(out/'members.csv.gz'):
        rows[int(j)]['codes'].append(int('1'+b,2))
    # Delta encoding in each row, so nearby programs compress together.
    for row in rows[1:]:
        values = row['codes']
        values.sort()
        for i in range(len(values)-1,0,-1):
            values[i]-=values[i-1]
    open_bits = [b for b,*_ in read(out/'frontier.csv' if extended else Path('results/36/frontier.csv'))]
    if tier37:
        # Densify the ordered triples before exporting to JavaScript.
        ranks={key:i for i,key in enumerate(sorted({k for row in rows[1:] for k in row['keys']}))}
        for row in rows[1:]:
            row['keys']=[ranks[k] for k in row['keys']]
        open_bits=[b for _,b,*_ in read(out/'frontier.csv')]
        peaks={b:[ks,k,p] for b,j,ks,k,p in read(final36.OUT/'exceptions.csv')}
        peaks.update({b:[ks,k,p] for b,k,ks,p in read(records37.INPUT/'exceptions.csv')})
        peaks.update({b:[ks,'0',p] for _,b,ks,p in read(out/'exceptions.csv')})
    else:
        peaks = {b:[ks,k,p] for b,j,ks,k,p in read(out/'exceptions.csv')}
    data = json.dumps([rows,open_bits,peaks],separators=(',',':')).encode()
    blob = base64.b64encode(gzip.compress(data,compresslevel=6,mtime=0)).decode()
    common = Path('viewer.html').read_text().split('<style>')[1].split('</style>')[0]
    html = Path('viewer_records.html').read_text()
    if extended:
        import re
        ids=dict(read(out/'remap.csv'))
        if tier37:
            ids={j:ids[k] for j,k in read(final36.OUT/'remap.csv')}
        if final:
            ids={j:ids[k] for j,k in read(records36.OUT/'remap.csv')}
            if not open_bits:html=html.replace(' Another {{open}} await placement.', '')
            html=html.replace('max="2219"',f'max="{rows[-1]["s"]}"')
            html=html.replace('Law 23 and its last crossing', 'Law 23 and a surviving crossing')
            html=html.replace('Only #2052 still crosses it.', 'It still crosses #2052.')
        if tier37:
            html=(html.replace('35 + 36 BITS','THROUGH 37 BITS')
                  .replace('through 35 bits are included, plus {{placed}} at 36','through 36 bits are included, plus {{placed}} at 37')
                  .replace('up to 36','up to 37').replace('i<=36','i<=37').replace('{4,36}', '{4,37}')
                  .replace('one closed program through 36','one closed program through 37')
                  .replace('modulo six','modulo twelve').replace('mod 6 ·','mod 12 ·')
                  .replace("six branch positions","twelve branch positions")
                  .replace('2225 2224','LEADERS'))
        html=re.sub(r'(?<![0-9])(2056|2052|500|478|2225|2224)(?![0-9])',
                    lambda m: ids[m[0]],html)
        html=html.replace('data-pair="10 11"',f'data-pair="{ids["10"]} {ids["11"]}"')
        if tier37:html=html.replace('LEADERS',f'{len(rows)-1} {len(rows)-2}')
    fields=dict(laws=f'{len(rows)-1:,}',strata=f'{rows[-1]["s"]:,}',placed=f'{placed:,}',
                open=f'{len(open_bits):,}',source='Previous record' if extended else 'Source laws',
                report='75-atlas37.md' if tier37 else '62-complete36.md' if final else '56-stairs.md' if extended else '54-records.md',staircase='',staircase_text='')
    if extended:
        by_code={v:j for j,*_,v,w,f,c,t in read(out/'laws.csv')}
        scale=1000000 if tier37 else 100 if final else 1
        top=str(680000*scale)
        x=by_code[top+' '+' '.join(f'{top}@-{i}' for i in range(1,6))]
        y=by_code[str(660000*scale)]
        fields.update(staircase=f'<button data-pair="{x} {y}">Five budgets on one peak</button>',
                      staircase_text=f"a.id==={x}&&b.id==={y}?'A sets its record at multiples of six. B passes that record just one input later and stays ahead for the next four.':")
    for name,value in fields.items():
        html=html.replace('{{'+name+'}}',value)
    (out/'index.html').write_text(html.replace('/*COMMON*/',common).replace('/*DATA*/',blob))


if __name__=='__main__':
    import sys
    build("--36" in sys.argv, "--final" in sys.argv, "--37" in sys.argv)
