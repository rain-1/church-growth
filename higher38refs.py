"""Algebraic aliases for subset of 37-bit branch keys (report 225)."""


def table():
    d = {}

    def add(key, *exprs, offset=0):
        for expr in exprs:
            value = key * 10**10 + offset
            assert d.setdefault(expr, value) == value

    def e(x):
        return f'(n^{x})'

    def t(k, seed='n'):
        return f'iter({k}, {seed}, x0 -> (n^x0))'

    def f(k, seed='n'):
        return f'iter({k}, {seed}, x0 -> (x0^x0))'

    def diag(a):
        return f'({a}^{a})'

    def mul(a):
        return (f'(n*{a})', f'({a}*n)')

    def halves(k):
        return (f'({k}/2)',f'(({k}-1)/2)')

    n = 'n'
    s, p, q = '(n*n)', e(n), e(e(n))
    add(1,'0')
    add(2,'1')
    add(9,n)
    add(13,'(2*n)')
    add(38,p,'n^n')
    add(52,e(s))
    add(68,q)
    add(81,*map(e,mul(p)))
    add(102,e(e(s)))
    add(143,e(q))
    add(453,t('(n-2)'))
    add(454,t('(n-1)'),e(t('(n-2)')),e(e(t('(n-3)'))))
    add(457,e(f'({t("(n-2)")}^n)'))
    add(460,f('(n-1)'))
    add(462,f'({f("(n-1)")}^n)')
    add(469,t(n),t('(n-1)',p),e(t('(n-1)')),e(e(t('(n-2)'))))
    add(491,f(n),f('(n-1)',p))
    add(1616,t('((n^n)-1)'))
    add(1620,f('((n^n)-1)'))
    add(1632,t(p))
    add(1918,f(p))
    add(2068,'iter(n, n, x0 -> iter((x0-1), x0, x1 -> (x0^x1)))')
    add(2071,'iter(n, n, x0 -> iter((x0-1), x0, x1 -> (x1^x1)))')
    # A divided count only appears on a branch where division is exact.
    for a in halves(n):
        add(63,e(e(a)))
        add(64,*map(e,mul(e(a))))
        add(65,e(f'({s}*{e(a)})'))
        add(137,e(e(e(a))))
        add(138,*map(e,(e(z) for z in mul(e(a)))))
        add(138,e(e(f'({s}*{e(a)})')),offset=2)
        for z in mul(e(a)):
            add(138,*[e(e(y)) for y in mul(z)],offset=2)
        add(219,e(e(e(e(a)))))
        add(441,t(a))
        add(442,f(a))
        add(443,e(t(a)),t(a,p))
        add(444,e(f'({t(a)}^n)'))
        add(445,e(f(a)))
        add(445,*map(e,mul(f(a))), offset=1)
        add(446,diag(f(a)),f(a,p))
        add(447,e(f'({f(a)}^n)'))
        add(448,e(e(t(a))))
        add(449,e(e(f(a))))
        add(450,e(diag(f(a))),e(f(a,p)))
        add(451,diag(f(a,p)))
    for a in ('((n-2)/2)','(((n-1)-1)/2)','(((n-2)-1)/2)'):
        add(63,*map(e,mul(e(a))))
        add(441,e(t(a)))
        add(442,diag(f(a)),f(a,p))
        add(443,e(t(a,p)))
    for a in halves(s):
        add(99,e(e(a)),offset=2)
        add(182,*[e(e(y)) for y in mul(e(a))],offset=1)
        add(1327,t(a),offset=5000000003)
        add(1327,f(a),offset=5000000004)
        add(1327,e(f(a)),offset=5000000005)
    add(99,*map(e,mul(e('((((n*n)-1)-1)/2)'))),offset=2)
    add(1327,e(t('((((n*n)-1)-1)/2)')),offset=5000000003)
    for a in halves(p):
        add(141,e(e(a)))
        add(142,*map(e,mul(e(a))))
        add(220,e(e(e(a))))
        add(220,*[e(e(y)) for y in mul(e(a))],offset=1)
        add(1608,f(a),offset=1)
        add(1609,e(f(a)))
        add(1610,diag(f(a)))
    add(218,e(e(e(e('(n/3)')))),offset=1)
    # 2p even and 2p+1 odd give the same total exponent / step count.
    a,b = halves(n)
    add(68,e(f'({e(a)}*{e(a)})'),e(f'(({e(b)}*n)*{e(b)})'))
    add(469,t(a,t(a)),t(b,e(t(b))),e(t('(((n-1)-1)/2)',t(a))),
        e(t('(((n-2)-1)/2)',e(t(b)))))
    return d


KEYS = table()
