"""Insertion ledger for the pinned frontier. See the 37-bit record notes."""
from decimal import Decimal
from place37 import FR,REF,S


def ref(x):
    a=Decimal(str(x))*S
    assert int(a)==a and a in REF,x
    return int(a)


class Cuts:
    def __init__(self,p):
        self.p=p
        self.row={v:k for k,v in p.ids.items() if k not in p.rank}
        self.cases={c:i for i,(_,_,c,_) in FR.items() if c and i not in p.keys}
        self.manual={}
        self.rising=set()

    def set(self,i,*values):
        if isinstance(i,str):
            i=self.cases[i]
        assert i not in self.p.keys
        self.p.keys[i]=tuple(REF[ref(v)] for v in values)
        self.manual[i]='reduction'

    def after(self,left,*chain,before=None,rule='arithmetic'):
        p=self.p
        j=ref(left)
        pos=len(p.slots[j]) if before is None else next(t for t,k in enumerate(p.slots[j]) if p.ids[k]==before)
        for group in chain:
            first=None
            for i in (group if type(group)==tuple else (group,)):
                if type(i)==str:
                    i=self.cases[i]
                    k=FR[i][2]+'(n)'
                    assert i not in p.keys
                    p.keys[i]=(k,)
                    p.ids[k]=i
                else:
                    k=self.row[i]
                assert k not in p.rank
                if first is None:
                    p.slots[j].insert(pos,k)
                    pos+=1
                    first=k
                p.rank[k]=(j,first)
                self.manual[i]=rule

    def same(self,j,*rows):
        for i in rows:
            k=self.row[i]
            assert k not in self.p.rank
            self.p.rank[k]=ref(j)
            self.manual[i]='identity'

    def elementary(self):
        for j,cs in [
            (1,[1,2,7,14,22,23,29,31,37,39,52,57,78,79,80,81,88,90,100,123]),
            (9,[3,11,13,38,40,44,45,46,47,48,51,60,61,69,72,82,83,84,85,92,
                93,104,110,113,121,126,138,150,182]),
            (17,[4,5,18,19]),(10,[10,12]),(38,[20,21,35,49,56,120,124,151,152,169]),
            (68,[125,135]),(114,[30]),(469,[50,137]),(454,[122,166]),(1616,[76]),
            (72,[101]),(83,[102]),(143,[163]),(480,[164])]:
            for c in cs:self.set('C'+str(c),j)
        self.set('C127',9,1)
        self.set('C172',68,9,38,9)
        self.set('C179',9,9,38,38)
        self.after(35.0001,('C15','C16','C17'))
        self.after(508,'C106',rule='word')
        self.after(512,'C107',before=2563,rule='word')
        self.rising.update([2829,3057])
        self.after(2226,'G660','G674','G672','G673',rule='feedback ceiling')
        for j,ids in [(508,[1595]),(98,[1848]),(55.0003,[1850,1851]),(57,[1856]),
                      (139,[2235]),(76.0001,[2237,2238]),(82,[2243])]:
            self.same(j,*ids)
        for j,groups in [
            (73,[(28,29,30)]),(76.0001,[(31,32)]),(62,[(552,553,556,567)]),
            (80,[(555,560,578)]),(87,[(785,786,789)]),(91,[(827,828),(788,793)]),
            (105,[(1062,1063)]),(103.0004,[(1853,1855)]),(144.0002,[(2240,2242)]),
            (138,[2573]),(219,[2775]),(1634,[(2239,2241)]),(543,[(561,582)])]:
            self.after(j,*groups,before={62:195,91:34}.get(j))

    def solve(self):
        self.elementary()
        self.middle()
        self.blocks()
        import tags37
        tags37.install(self)
        self.pairs()
        import heights37
        heights37.install(self)
        return self

    def middle(self):
        self.same(501,264)
        self.same(1350,343)
        self.same(1351,60)
        for j,rows in [
            (452,[111]),(467.0004,[201]),(468,[588,(204,207)]),
            (482,[(2100,2327),2368,2387,2351]),
            (514,[112]),(517,[(622,794)]),(586,[215,1009]),
            (816.000001,[227]),(818.0001,[712]),(822.000111,[707,255,396]),
            (828,[210]),(829.000101,[2461]),(842,[2163]),
            (843,[(390,391,400,401),(2601,2602,2611),(2565,2566),283,(389,399),2612]),
            (848,[1407]),(848.000001,[977]),
            (852,[83]),(887,[2126]),(891,[2164,(206,209),203]),
            (1342,[2074,2337]),(1349,[353,(68,354)]),(1353,[2070,2334]),
            (1375,[2182]),(1463.000001,[2105]),(1557,[2184]),(1637,[2071]),
            (1799,[(2185,2188)])]:
            self.after(j,*rows,rule='orbit ledger')
        self.after(829,251)
        self.after(508.0002,589,before=313)
        self.after(843.000001,213,before=430)
        self.after(853,128)

    def blocks(self):
        self.same(1401,2209)
        self.same(1425,2723)
        self.same(1427,2541)
        self.same(1457.000001,1399)
        self.p.rank[self.row[1457]]=self.p.rank[next(k for k,i in self.p.ids.items() if i==1454)]
        self.manual[1457]='commute'
        for j,groups in [
            (1330,[898]),(1331,[896]),(1334.5,[1462]),(1342,[1538]),
            (1347.500001,[1536]),(1349.000001,[1383]),(1355,[619,974,1381]),
            (1364.000001,[(1453,1455)]),(1368,[75]),(1380,[758]),
            (1394,[(2986,2993)]),(1417,[2968]),(1442,[122]),
            (1447,[184]),(1448,[(220,2463)]),(1450,[(782,1367)]),
            (1453,[(161,2419)]),
            (1456,[(250,2843),172,2438,2826,1196,1844,78,1771]),
            (1457.000001,[1382,1459]),(1472,[759]),(1507.0001,[3000]),
            (1555,[1402,1384]),(1562,[1877]),(1570,[3010,2953]),
            (1712.000001,[2440,224,268,225]),(1712.000012,[363]),
            (1797,[1406,1387]),(1812,[3019])]:
            self.after(j,*groups,rule='block ledger')
        self.after(1347,1400,before=298)
        self.after(1347.5,(1397,1398),before=1852)
        self.after(1447,1460)
        self.after(1454,708,1650,76,before=1339)
        self.after(1454,1195,before=1820)
        self.after(2162.0004,77,before=1627)
        self.after(1578,2036,before=1963)
        self.after(1331.5,3183)
        self.set('G335',442,447)
        self.rising.add(self.cases['G335'])
        for j,g,v,odd in [(138,'G336',63,True),(441,'G342',441,False)]:
            self.after(j,g,**({'before':2573} if odd else {}))
            i=self.cases[g]
            k,=self.p.keys[i]
            self.p.keys[i]=(REF[ref(v)],k) if odd else (k,REF[ref(v)])
            if not odd:self.rising.add(i)
        self.after(1607.000015,'G575')
        self.after(2226,'G662','G656','G652',before=3379,rule='seed transfer')
        self.after(2226,'G595',before=3379,rule='diagonal')

    def pairs(self):
        for g,j in [(6,491),(339,1338),(425,469),(568,1338)]:self.set('G'+str(g),j)
        for g in (39,202,204,212):self.set('G'+str(g),38,9)
        self.set('G203',9,2)
        self.after(596,'G338')
        for j in (270,271,273):
            self.set('G'+str(j),1)
        for g,values in [
            ('G419',(462,)),('G420',(2042,2043)),('G421',(442,445)),
            ('G422',(63,138)),('G505',(9,450)),('G506',(9,138)),
            ('C58',(9,441)),('C63',(442,1)),('C65',(63,1)),('C67',(1,441)),
            ('C128',(441,)),('C160',(441,)),('C155',(9,2052.000003)),('C167',(9,448))]:
            self.set(g,*values)
        for g in ('G420','G421'):
            self.rising.add(self.cases[g])
        self.after(462,'G261')
        self.after(1347.500001,'G491')
        self.manual[self.cases['G333']]='identity'
        self.p.keys[self.cases['G333']]=(self.row[707],)
        def new(g,j,before=None):
            k=g+'(n)'
            i=self.cases[g]
            j=ref(j)
            slot=self.p.slots[j]
            pos=slot.index(before) if before else len(slot)
            slot.insert(pos,k)
            self.p.rank[k]=(j,k)
            self.p.ids[k]=i
            return k
        def pair(g,a,b,rising=False):
            i=self.cases[g]
            assert i not in self.p.keys
            self.p.keys[i]=tuple(REF[ref(v)] if type(v)!=str else v for v in [a,b])
            self.manual[i]='alternation'
            if rising:self.rising.add(i)
        pair('C62',new('C62',2041.000003),1)
        pair('C64',442,new('C64',445),True)
        pair('C66',63,new('C66',138,'G336(n)'))
        pair('G262',2043,new('G262',2043),True)
        pair('G334',new('G334',2045),2044,True)
        pair('G501',141,new('G501',220))
        self.after(1327.5,'C161')
        for g,j,k in [('G562',442,442),('G492',2183.000003,2183.000003),('G493',1327.5,1327.5),('G497',99,182)]:
            def branch(left,r):
                name=g+'_'+r
                self.cases[name]=self.cases[g]
                return new(name,left)
            pair(g,branch(j,'even'),branch(k,'odd'),g!='G497')
