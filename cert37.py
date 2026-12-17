"""Independent replay checks for high diagonals and hand-placed tower laws."""
import blc
import diagonals
import finish34
import place36
import restart
import towers as t
from place37 import ERR,FR,REF,S,index


# Compare on the positive tail. The strict census supplies acceptance at zero.
P='(n^n)'
SHAPES=[
    ('(x^h[i,u]^(x^x)(x))',f'h[{P},n](n)'),
    ('(x^(x^h[i,u]^(x^x)(x)))',f'(n^h[{P},n](n))'),
    ('(x^h[i,u]^(x^x)((x^x)))',f'h[{P},{P}](n)'),
    ('(x^(h[i,u]^(x^x)(x)^x))',f'h[{P},n]^n(n)'),
]


def diagonal(f):
    key=diagonals.compile_self(f)
    if key in SHAPES:
        return SHAPES.index(key)


def phase(k):
    e=index(k) if type(k)==int else k
    try:
        if 'x1' in e:
            return restart.block(finish34.parse(e))
        a=place36.orbit(e)
        if a:return restart.Phase.plain(a)
        return restart.phased(finish34.parse(e))
    except ERR:
        return


def check(c):
    p=c.p
    for j,case in enumerate(('G662','G656','G652'),1):
        assert diagonal(blc.parse(FR[c.cases[case]][0]))==j
    # Search for counterevidence to the manual ledger. The height test
    # needs the envelope hypotheses separately, so keep it out of the
    # unconditional edge list. Unsupported cases do not pass as proofs.
    order=[]
    for j in REF:
        if 452*S<=j<=2024*S:
            order.append(j)
            order.extend(p.slots[j])
    old=1456*S+1
    order.remove(old)
    order.insert(order.index(c.row[1195]),old)
    phases={k:phase(k) for k in order}
    for i,a in enumerate(order):
        for b in order[i+1:i+5]:
            if phases[a] is None or phases[b] is None:continue
            try:
                proof=restart.phase_order(phases[a],phases[b])
            except ERR:
                continue
            if proof:
                assert proof[0]==-1,(a,b)
                yield a,b,proof[1]
