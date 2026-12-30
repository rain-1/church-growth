# 500. The eight programs that reached 256

What would we lose by watching only the biggest early scores? Here is a controlled experiment. In the [987 programs left by the 38-bit follow-up](../results/unrouted/open38.csv), eight reached 256, the highest completed observation in [the short run](498-period.md). Seven turn out to compute $n^n$ on the tail. The eighth computes
$$
n^{n^{n+1}}.
$$
Only that one reached 256 on input **two**. The others got there on input four. The [new prover](../collapse500.py) explains **all eight** and 24 further programs. There are now [955 left](../results/unrouted/remaining38.csv) in this particular search.

Supply each closed source with $M=C_n=\lambda f x.f^{[n]}x$, using square brackets for iteration. Use normal-order β normalization without η. Only a literal $C_k$ scores k. The record through N is the largest score through that input, initially $-1$. The following answers hold **for every $n\ge2$**. The [results table](../results/unrouted/collapse38.csv) contains all the BLC and ordinary lambda sources.

| Rank | Index | Nested iteration arguments used by the checker |
|---:|---|---:|
| 25747952 | $n^n$ | 1 |
| 27305587 | $n^n$ | 1 |
| **33137009** | $n^{n^{n+1}}$ | 1 |
| 33137108 | $n^n$ | 2 |
| 34778934 | $n^n$ | 0 |
| 34778952 | $n^n$ | 0 |
| 34822440 | $n^n$ | 0 |
| 35657175 | $n^n$ | 0 |

## One shape with two very different explanations

~~~text
33137009  00010101100001100000011001011010101010
          λm.m (λa.a (λb c.c (c c c))) m m

33137108  00010101100001100000010111000110101010
          λm.m (λa.a (λb c.b (λd.c) c)) m m
~~~

Both have the form $M\,(\lambda a.a\,B)\,M\,M$. They supply **n successive arguments B** to M, then one final argument M. Write $K x y=x$ and $D x=x x$.

In the first program $B=K A$, where $A c=c(c c c)$. The first two copies give $M B B=B^{[n]}B=A$. Since $A B=B(B B B)=A$, all later copies give A as well. The last M gives $M(M M M)$. For positive numeral indices u and v, $C_u C_v=C_{v^u}$ by β. Thus the index is
$$
(n^{n^n})^n=n^{n\,n^n}=n^{n^{n+1}}.
$$
The values at two and three are 256 and $3^{81}$.

In the second program $B b c=b(K c)c$. Here $B B c=B(K c)c=c c$ and $B D c=D(K c)c=c c$. Thus the **inner** iteration $B^{[n]}B$ stabilizes at D. The **outer** iteration stabilizes there too because $D B=B B=D$. The answer is $D M=M M$, of index $n^n$. The checker discovers both fixed points using the same rule.

## An infinite term hidden in a terminating calculation

~~~text
27305587  00010001010111010110011010000001110110
          λm.(λa.m a m (a a)) (λa b.a a)
~~~

Put $T a b=a a$. The program becomes $(T^{[n]}M)(T T)$. Now $T T\to\lambda b.T T$, exposing unboundedly many leading lambdas and ruling out a finite normal form. Yet $T M=K(M M)$ and $T(K X)=K X$ for any X. The last argument disappears entirely. This input program normalizes to $M M$ for every positive n. It is an example where a proof demanding that every argument normalize would fail.

## The automatic rule

Keep the input as a free variable. A nonempty application tree of that variable denotes a numeral with index $q\ge n$ of the same parity as n. This follows by induction from $v^u\ge v$ and $v^u\equiv v\bmod 2$ for positive u. Under the assumption $n\ge2$ the following rewrites preserve β conversion.

1. Contract an ordinary β redex anywhere, using capture-avoiding substitution. A numeral applied to I or a constant abstraction returns that same function.
2. On $C_q T X$, try to construct representatives $y_j$ of $T^{[j]}X$, starting with X. For $0\le j\le2$, if the next representative is syntactically $y_j$, the answer is $y_j$ because $q\ge j$. Each attempted step may recursively use the rule with a smaller depth budget.
3. On a branch with fixed input parity, if $y_{j+1}=y_{j-1}$ for $j=1$ or 2, the answer is $y_j$ when q has parity j and $y_{j-1}$ otherwise. The branch split must cover **both** parities.

The equality can be found before complete normalization. Every step establishing a representative is a conversion on the entire indicated tail, proved by induction on nesting depth and the finite rewrite trace. Congruence then allows the next application of T to be repeated indefinitely. Hitting a budget returns the expression reached so far. Merely making no progress while reducing $T y$ does not identify it with y. The program compares the actual terms. All charges for work and tree size affect only discovery.

Finally a pure input tree gives an exact index expression by reading application as reversed exponentiation. An identity or three leading lambdas miss. An unused first binder excludes positive scores. A closed remainder is independent of the input, so it has a constant bound even if it diverges. All of these conclusions exclude universal record growth. The depth column records the first successful search policy, without a minimal-proof claim.

## What to keep looking for

Run `python3 collapse500.py` from the repository root. This repeats the deductions and checks small scores by direct evaluation when the predicted answer is at most 256. [The observations](../results/unrouted/observations38.csv.gz) come from [498](498-period.md), using 2,200 machine steps per input through 32. To rebuild that extract, run `python3 collapse500.py --observations work/obs498.csv` after the observer step there. A dash records a wrong shape. A question mark followed by a number records an incomplete observation with that many letters seen.

Among the 955, **587** produced at least one numeral in this test and **220** produced a positive one. The largest completed score is just **32**. This tells us very little about their eventual records. In particular a program can appear quiet for millions of inputs [even when its record dominates every computable function](492-universal.md). No row was removed on the basis of a short run.
