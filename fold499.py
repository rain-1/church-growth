"""A 93-bit universal fold and a small compiler search. See note 499."""
import argparse
from functools import lru_cache
from itertools import product

import blc
from blocks_bound import named
from universal492 import I, K, S, S_DEF, interpret as jot, nf, numeral, quote
from universal496 import Z, payload, push_number

BITS = (
    "00010101011000000001011110010111101100101100000000101111010011101000"
    "0011000000110111000101010"
)
BODY = r"(\g\t\x.g (g t (x S K)) (\a\b.b x))"
F = named(BODY.replace("S", S_DEF))
U = named(r"\n.n F I n n".replace("F", BODY).replace("S", S_DEF))
H = named(r"\x\a\b.b x")
ONE = "1011100110000"


def step(b,t):
    return ((t,S),K) if b=="0" else (H,t)


def interpret(word,t=I):
    for b in word:
        t=step(b,t)
    return t


@lru_cache(None)
def reduce_at(word,root=I):
    """Finite positive checks only. All intermediates used here normalize."""
    if not word:
        return root
    return nf(step(word[-1],reduce_at(word[:-1],root)))


def words(maximum):
    for i in range(1,1<<maximum):
        yield bin(i)[2:]


@lru_cache(None)
def prefixes():
    out={}
    for s in words(14):
        key=(int(s,2)%5,len(s)%5)
        if key not in out and reduce_at(s)==I:
            out[key]=s
        if len(out)==25:
            return out
    raise AssertionError("padding table incomplete")


def pad(w):
    v=w.replace("1",ONE)
    r=(2-int("0"+v,2))*pow(2,-len(v),5)%5
    q=prefixes()[r,(2-len(v))%5]
    return "10100"*4 + q + v


def address(w):
    return int(pad(w),2)-3


def discover():
    # Search for a unary instruction on an open variable. A search miss
    # would imply nothing about semantic reachability.
    tgt=nf(jot("1",0))
    return next(w for w in words(13) if reduce_at(w,0)==tgt)


def verify():
    assert len(BITS)==93 and blc.encode(U)==BITS and blc.parse(BITS)==U
    assert nf(interpret(ONE,0))==nf(jot("1",0))
    assert nf(interpret("10",0))==(1,)
    assert nf(interpret("11100110000",0))==nf((S,0))
    assert reduce_at("10100")==I
    assert len(prefixes())==25
    for (r,m),s in prefixes().items():
        assert s[0]=="1" and int(s,2)%5==r and len(s)%5==m and nf(interpret(s))==I
    for j in range(6):
        x=1
        for i in range(1<<j):
            word=format(i,f"0{j}b") if j else ""
            x=x,interpret(word,0)
        assert nf(((((numeral(j),F),I),1),0))==nf(x)
    for n in range(5):
        x=numeral(n)
        for i in range(1<<n):
            x=x,interpret(format(i,f"0{n}b") if n else "",numeral(n))
        assert nf((U,numeral(n)))==nf(x)
    for n in (9,14,19):
        root=numeral(n)
        a,b=reduce_at("0"*n,root),reduce_at("0"*(n-1)+"1",root)
        assert a==K and b==nf((H,Z))
        z=(root,a),b
        for i in range(2,n+6):
            z=z,i
        assert nf(z)==(((n+3,Z),n+4),n+5)
    for k in range(10):
        for bits in product("01",repeat=k):
            w="".join(bits)
            u=pad(w)
            n=address(w)
            assert n%5==4 and n>=len(u)+2 and (n-2-len(u))%5==0
            assert len(u)<=34+13*k and n+3==int(u,2)
            if k<=3:
                assert reduce_at(u)==nf(jot(w))
    # Three nested application markers and the arguments of the decoder.
    for p in (K,S,I,numeral(2)):
        a,b=quote(I),quote(p)
        w=payload(a,b)
        assert w=="111"+a+push_number(a)+push_number(b)+b
        n=address(w)
        assert n.bit_length()<=34+13*len(w)
        assert n%5==4 and (n-2-len(pad(w)))%5==0
        # The suffix is Z followed by entries n+4 through 2^n-1.
    for n in range(9,24,5):
        assert 1+len(range(n+4,2**n))==2**n-n-3


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--discover",action="store_true")
    if args.parse_args().discover:
        print("composition", discover())
    verify()
    print("93 bits. Selector, compiler and all 25 padding states verified.")
