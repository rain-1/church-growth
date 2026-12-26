"""Parity and exact two-step cancellation for powered towers. Note 252."""
from arithmetic import I, Z
from correlated42 import prefix
from levels41 import factor
from proof37 import homogeneous
from stack_round42 import split
from symbolic import app, free, lam, replace
from tier35 import simplify


def count(t,x):
    """Recognize x, C_p x or an explicit positive composition of x.
    Return its parities on even and odd inputs.
    """
    if t==x:
        return (1,1)
    if app(t) and t[1]==x and homogeneous(t[0],2):
        return (0,1)
    if lam(t):
        k=0
        t=t[0]
        while app(t) and t[0]==x+1:
            t=t[1]
            k+=1
        if k and t==0:
            return (k%2,k%2)


def shape(u):
    if not lam(u):
        return
    b=u[0]
    if lam(b) and app(b[0]) and b[0][1]==0 and not free(b[0][0]):
        b=replace(b[0][0],I)
    if not app(b):
        return
    if b[0]==0:
        k=0
        while app(b) and b[0]==0:
            k+=1
            b=b[1]
        r,s=(k%2,k%2),count(b,1)
    else:
        r,s=count(b[0],0),count(b[1],1)
    if r and s:
        return r,s


def classify(u,z,tail):
    if not homogeneous(z) or not tail or not homogeneous(tail[0]):
        return
    v=shape(u)
    if not v:
        return
    r,s=v
    if len(tail)==2 and homogeneous(tail[1]) and s[1]:
        # At three the height is at least three. An odd power leaves
        # a positive level after the second numeral.
        return 'no','odd-survivor',3
    if r[0] and s[0]:
        return
    if len(tail)>=2 and not s[1] and all(map(homogeneous,tail)):
        return 'yes','even-payload'
    if (len(tail)>=3 and lam(tail[1]) and homogeneous(tail[1][0],1)
            and all(map(homogeneous,tail[2:]))):
        return 'yes','constant-interruption'


def even_words(t):
    # X_{i+1} = (R X_i)^[p]. Test a further powered application on zero.
    if not app(t) or t[1]!=Z:
        return
    head=t[0]
    while app(head) and homogeneous(head[0]):
        head=head[1]
    if not app(head) or not homogeneous(head[1]):
        return
    part=factor(head[0])
    if not part or not homogeneous(part[2]):
        return
    step=part[1]
    if app(step) and homogeneous(step[0],1) and step[1]==((0,1),):
        return 'yes','append-in-pairs'


def prove(t):
    f=simplify(t)
    if lam(f):
        if (why:=even_words(f[0])) and prefix(t):
            return why
        for _,u,z,tail in split(f[0]):
            answer=classify(u,z,tail)
            if answer and (answer[0]=='no' or prefix(t)):
                return answer
