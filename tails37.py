"""Remaining list, rank and wrapper cuts. See notes 76 and 78."""
from cuts37 import ref
from place37 import REF


def install(c):
    for case,args in [
        ('G296',(469,9)),('G303',(491,9)),('G307',(68,9)),('G390',(849,)),
        ('C148',(63,138)),('C149',(442,450)),('G584',(9,138))]:
        c.set(case,*args)
    c.after(218,'C178',rule='three phases')
    i=c.cases['C178']
    for j,cs,before in [
        (816,['C103'],None),(1607,['G476'],None),(1607.000011,['G480'],None),
        (1607.000015,['G486'],3278),(1633,['G484'],None),
        (2134,['G488'],None),(2162.00095,['C36'],None),
        (2166.0002,['G363'],None),(2202,['G482'],None),
        (2222.000011,['C177','C97','G446'],c.cases['G634']),
        (2226,['G591'],c.cases['G595'])]:
        c.after(j,*cs,before=before,rule='tail induction')

    def branch(case,suffix,where,before=None):
        i=c.cases[case]
        k=case+suffix
        j=ref(where)
        slot=c.p.slots[j]
        pos=slot.index(before) if before else len(slot)
        slot.insert(pos,k)
        c.p.ids[k]=i
        c.p.rank[k]=(j,k)
        return k

    c.p.keys[i]+=(branch("C178","_one",62.0001),branch("C178","_two",136))
    for case,j,k,x,y in [
        ('G566',2045,2054,'C142_even',None),
        ('G564',2045,2054,'C142_even',None),
        ('G563',2045,2054,'G481_even',None),
        ('C53',2045,2054,'G481_even',None),
        ('G487',2052,2052,'G447_even','G447_even')]:
        i=c.cases[case]
        assert i not in c.p.keys
        c.p.keys[i]=(branch(case,'_even',j,x),branch(case,'_odd',k,y))
        c.manual[i]='list orbit'
        c.rising.add(i)

    for case,j,k,x,y in [
        ('C158',2041.000001,2052,None,'G487_even'),
        ('C157',2041.000001,2052,None,None),
        ('C159',2041.000001,2052,None,None),
        ('C147',2183,2183,None,None),
        ('C145',2202,2202,'G482(n)','G482(n)')]:
        i=c.cases[case]
        assert i not in c.p.keys
        c.p.keys[i]=(branch(case,'_even',j,x),branch(case,'_odd',k,y))
        c.manual[i]='paired returns'
        c.rising.add(i)
    c.set('C136',9)
    c.after(827,'C132',before=409,rule='self-pair')
    c.after(1963,'C185',rule='changing exponent')
    c.after(2216,'C134','C133',before=c.cases['G623'],rule='self-pair window')
    c.after(2216,'C156',rule='paired lists')
    c.after(2222.000011,'C139',before=c.cases['C177'],rule='multiplicity')
