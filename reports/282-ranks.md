# 282. A conserved rank rules out seven feedback programs

The [one-leaf feedback construction](277-feedback.md) has nineteen siblings of exactly the same cost. Which of them might win if we allow arbitrarily many missing answers?

Write applications left-associatively. For each binary application tree $B$ with three leaves $a$ and one leaf $t$, put

    T = λt a. B
    D = T T
    P = (λb. b (b b)) T    →    T D

Use full β-normalization without η on $M=C_n=λf x.f^{[n]}x$. A numerical answer must be literally a Church numeral up to renaming. Compare the maximum index among the numerical answers up to $N$, with an empty set of answers scoring below every index. Either a nonnumerical normal form or failure to normalize gives no score at that input.

**Result.** In this family of twenty 33-bit programs the unique eventual winner has $B=a\,t\,a\,a$, BLC `010001100110100000010101101101010`. Fourteen siblings cannot produce a numeral on **any positive input**. For seven of those, one small computation on the syntax tree proves the obstruction at every input and even works for arbitrary feedback depth.

This is a family comparison. The [reset program](278-reset.md), for example, has 33 bits and lies outside this family.

## The syntax test

Give a leaf its **left depth**, the number of times the path from the root to it goes left. Equivalently, count how many times the subtree containing that leaf is used as the function in an application on this path. The rightmost leaf has depth zero. For instance $a\,(a\,t\,a)$ has $t$ at left depth one, inside $(a\,t)\,a$.

| Left depth of t | Leftmost leaf | Bodies, grouped by the proof below | Count |
|---|---|---|---:|
| 0 | a | Every tree ending in t | 5 |
| 1 | a | `a (a (t a))`, `a (t (a a))`, `a (a t a)`, `a a (t a)`, `a t (a a)`, `a (a t) a`, `a a t a` | 7 |
| 1 | t | `t (a (a a))`, `t (a a a)` | 2 |
| 2 | either | `a (t a a)`, `t a (a a)` | 2 |
| 2 or 3 | either | `a (t a) a`, `t (a a) a`, `t a a a` | 3 |
| 2 | a | `a t a a` | 1 |

Every tree costs 15 bits for its body, four for the two binders and fourteen for the enclosing application and sharing binder. There are five parenthesizations and four positions for t.

## Rank conservation

Allow any number of leaves now. Assume that **both ends of B are a** and that the **minimum left depth of t is one**. Multiple copies of t are allowed. Fix $n≥1$. Treat $M,T$ as combinators, with the two head rules

    M X Y  →  X^[n] Y
    T X Y  →  B[t := X, a := Y]

Each rule abbreviates two ordinary head β-contractions. Give closed trees built from these two combinators a rank in $\{0,1,2\}$.

$$r(M)=0,\qquad r(T)=2,\qquad r(X\,Y)=\max(r(X)-1,r(Y)).$$

Every application tree has rank equal to the maximum over its leaves of leaf rank minus left depth. This follows by induction from the application rule. Consequently the second head rule preserves rank. With $u=r(X), v=r(Y)$, each side has rank $\max(u-1,v)$, using the rightmost a and a shallowest t. For the first head rule the same formula holds on both sides because there is at least one iteration. The application rule propagates equality through any closed context.

**Probe lemma.** If $r(E)=1$, then $E\,f$ with fresh variable f either has a rigid head f or has no weak head normal form. In particular it cannot reduce to a lambda.

Here is a head machine that proves it. Maintain a nonempty list of closed rank-one trees $E_1,\ldots,E_s$ forming the expression

$$E_1(E_2(\cdots(E_s\,f)\cdots))\;V_1\cdots V_j.$$

The trailing arguments $V_i$ are arbitrary and may contain f. Start with E alone and no trailing arguments. Reduce the closed head of $E_1$ while a combinator has two arguments **inside** it. Rank is preserved. If this stops, the only possible shapes of $E_1$ are

* $M\,X$ with $r(X)=1$. Replace $E_1$ by n copies of X. This uses the first rule with the remainder of the list ending in f as its second argument.
* $T\,X$. Write Y for that same remainder ending in f. Since the leftmost leaf of B is a, $T\,X\,Y$ reduces to $Y\,W_1\cdots W_k$. Remove $E_1$ and prepend the $W_i$ to the trailing arguments.

Bare M and T have the wrong rank. Every transition above performs head β-contractions, including when there are trailing arguments. If the list empties, evaluation has reached the rigid head f. If the machine runs forever, weak-head reduction is infinite. This proves the lemma by the normal-order head theorem. In particular the reasoning never assumes the intermediate arguments $V_i$ normalize.

Now $r(T\,(T\,T)\,M)=1$. In fact, starting at T and repeatedly applying T on the left always keeps rank two, then applying M gives rank one. Every Church numeral applied to f reduces to a lambda. By confluence the probe lemma therefore excludes every numerical answer. This is a shape obstruction. It does not distinguish divergence from a nonnumerical normal form.

## Two other ways to get the wrong head

**Rightmost t.** Here t occurs once. The path to it gives $T\,t\,M=A_1(M)(A_2(M)(\cdots(A_j(M)\,t)))$ where every $A_i$ is a nonempty pure tree of M. For $n≥1$ each tree is a positive numeral because $C_u C_v$ reduces to $C_{v^u}$ for positive indices. Thus $T\,D\,M\,f$ applies D to f a positive number of times, the product of those indices. D sends a rigid-headed argument to a rigid head because B starts with a. The result has head f, ruling out a numeral.

**Leftmost t, left depth one.** Now $T\,t\,a=t\,Q(a)$ for a pure tree Q with at least two leaves. We get

$$T\,D\,M=D(Q(M))=T(Q(Q(M))).$$

So $P\,M\,f\,x$ applies $Q(f)$ to x a positive number of times, the index of $Q(Q(M))$. Since $Q(f)$ already has at least one argument on its rigid f head, the result has at least two. A numeral on fresh f and x would give either x or a unary f head.

## The six remaining programs

Two reduce to fixed application trees on M. For $B=a\,(t\,a\,a)$ substitute $D\,M=M\,(T\,M\,M)$ into $P\,M=M\,(D\,M\,M)$. For $B=t\,a\,(a\,a)$ substitute $D\,M=T\,M\,(M\,M)$ into $P\,M=D\,M\,(M\,M)$. A fixed tree on positive numerals gives a primitive recursive index by exponentiation.

Three are strict according to the [archived census](../results/34/strict.csv.gz). The [strict upper bound](66-feedback.md) puts all three below $A_{p(n)}(n)$ eventually for some primitive recursive p, with $A_0(y)=y^2$ and $A_{i+1}(y)=A_i^{[y]}(y)$. It applies because none is among the three exceptional 37-bit sources. The same form of bound covers the two pure trees above.

For the last body, $a\,t\,a\,a$, zero gives I. On $n≥2$ the [feedback equations](277-feedback.md) give the index $n^{H_0^{[n]}(n)}$, where $H_0(x)≥A_x(x)$ eventually. In brief, $D\,C_x$ iterates T on $C_x$ for x steps, then supplies $C_x$. The initial map on indices is $y\mapsto y^x$, and each new map from h is $y\mapsto y^{h^{[y]}(y)}$. These dominate the corresponding A rows by induction for $x,y≥2$.

Two calls suffice. The first reaches $z≥A_n(n)$, eventually exceeding the primitive recursive prefix maximum of p. The second reaches at least $A_z(z)$, which beats every earlier comparison bound through n by monotonicity. Finitely many small answers are absorbed as well. This transfers the separation to running records even with holes.

## Replay

From the repository root, this checks the twenty syntax trees, the rank identity on every pair of ranks for the seven cases and the strict accounting. The argument about all positive inputs is mathematical.

```python
from collections import Counter
import blc, csv, gzip

def trees(n):
    if n == 1:
        yield 0
    for i in range(1, n):
        for l in trees(i):
            for r in trees(n-i):
                yield l, r

def mark(t, j):
    if t == 0:
        return next(j)
    return mark(t[0], j), mark(t[1], j)

def paths(t, d=0):
    if type(t) == int:
        return [(t, d)]
    return paths(t[0], d+1) + paths(t[1], d)

rows = {}
for t in trees(4):
    for i in range(4):
        body = mark(t, iter(int(j == i) for j in range(4)))
        b = blc.encode((((0, (0, 0)),), ((body,),)))
        p = paths(body)
        d = next(k for v, k in p if v == 1)
        if p[0][0] == 0 and d == 1:
            for a in range(3):
                for w in range(3):
                    assert max((a, w)[v]-k for v, k in p) == max(w-1, a)
        rows[b] = d, 'at'[p[0][0]]
assert len(rows) == 20 and all(len(b) == 33 for b in rows)
counts = Counter()
with gzip.open('results/34/strict.csv.gz', 'rt') as src:
    for row in csv.DictReader(src):
        b = row['program']
        if b in rows:
            counts[(*rows.pop(b), row['always'])] += 1
        if not rows:
            break
assert not rows
print(sorted(counts.items()))
```

The sorted counts by depth, leftmost leaf and strict status are

```text
0 a no 5
1 a no 7
1 t no 2
2 a no 2
2 a yes 1
2 t no 1
2 t yes 1
3 t yes 1
```
