# 498. A 38-bit period of sixty and a 54-bit moving modulus

In the [38-bit unclassified set](489-wild.md), rank **29354020** passes through four different modular tests. Its numerical domain has **least eventual period 60**. The mechanism generalizes to a closed family with periods $\operatorname{lcm}(2,3,\ldots,d+2)$.

We can make the modulus itself depend on the input. This leads to a **54-bit construction** whose numerical domain has **no eventual period**. It normalizes on every input, sometimes scoring n, sometimes $n^n$, sometimes missing. Each outcome occurs infinitely often. This is a way of introducing irregularity that can be analyzed exactly through modular arithmetic. Earlier examples using a different mechanism appear in [note 86](86-least-nondivisor.md).

Throughout, supply the free numeral $M=C_n=\lambda f x.f^{[n]}x$, and use full normal-order β reduction without η. A literal $C_k$ scores k. Missing inputs contribute nothing to the running maximum. Write $K=\lambda x y.x$ and $K^d M$ for d iterations of K on M, or d unused lambdas around M. Brackets or words below count repetitions. For example $X[A B]^r$ means $X\,A\,B\,A\,B\ldots A\,B$ with r pairs, associated to the left.

## The fixed family

~~~text
00010110000110000110000000111111000110
λm.m (λa.a (λb.b (λc d e.m))) (λa.m)
~~~

For parameter $d\ge1$ put $V=K^d M$ written as d abstractions, $T=\lambda b.b\,V$, and supply
$$
P_d(M)=M\,(\lambda a.a\,T)\,(K M).
$$
The final $K M$ is written as one abstraction too. The closed program costs $3d+29$ bits, including the outer binder on M. The displayed source is $d=3$.

**Theorem.** Put $q=d+1$ and let $p=2+((d-n)\bmod q)$ using least nonnegative residues. A score occurs exactly when $p\mid n-1$, and the score is n.

For $n=0$ the output is $K M$, a miss. For $n>0$ the first T consumes the constant wrapper. The result is $E_{n-1}$, where $E_r=M[T]^r$. We have $E_0=M$. The normal form of $E_1$ is $\lambda x.x[V]^n$, which has just one leading binder.

For $r\ge2$ the first two copies do something special,
$$
M\,T\,T=T^{[n]}T=T[V]^n=V[V]^n.
$$
This last expression is $K^s M$ where $s=(d-n)\bmod q$. Indeed, reading each V argument counts down one wrapper while any remain. At zero wrappers, the operation $M\,V$ returns $K^d M$ because $V^{[n]}x=K^{d-1}M$ at every positive n. Thus the counter wraps after exactly q positions.

The s extra wrappers discard the next s copies of T. If enough remain we get $E_{r-p}$. Otherwise the result has unused binders around M, hence cannot score. This proves total normalization and the test by descent on r.

For the 38-bit example, the domain consists of all odd inputs, the numbers $10\bmod12$ and the numbers $16\bmod20$. Density is $1/2+1/12+1/20=19/30$. Its record is always n or $n-1$ on positive inputs.

### Why the stated period is minimal

The test selects one $p\in\{2,\ldots,q+1\}$ per residue class modulo q. The class selecting p is $n\equiv1-p\bmod q$. Within that class precisely one out of every $p/\gcd(p,q)$ consecutive entries succeeds, since $n-1=-p+tq$ must be a multiple of p.

Any eventual period must permute the q classes preserving these densities. The class with $p=q+1$ is uniquely sparsest. Therefore the period is a multiple of q. Restricted to a single class it must now be a multiple of $\operatorname{lcm}(p,q)$. Combining all classes gives the claimed least period. The converse follows directly from the test.

| Bits | 32 | 35 | 38 | 41 | 44 | 47 | 50 | 53 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Least period | 6 | 12 | 60 | 60 | 420 | 840 | 2,520 | 2,520 |

## Replacing d with a computation

~~~text
000101100001010110110000110010111100000110001111011010
λm.m (λa.a m (λb.b (m (λx y.x) (λc.m))) m) m
~~~

Now $V=M\,K\,(K M)=K^{n+1} M$, $T=\lambda b.b\,V$, and the program starts at $M[M\,T\,M]^n$. This **new construction** came from changing the 38-bit pattern. It lies beyond the exhaustive search.

For $n\ge2$ put $q=n+2$. Use states
$$
E(x,r)=C_x[M\,T\,M]^r.
$$
Start at $(n,n)$. Return x if $r=0$. Otherwise compute
$$
s=(-n^x)\bmod q,\qquad s=3a+b,\quad 0\le b<3.
$$
Take the following transition, declaring a miss when it would leave a negative r.

| b | New x | Subtract from r |
|---:|---:|---:|
| 0 | n | $a+1$ |
| 1 | $n^n$ | $a+3$ |
| 2 | $n^n$ | $a+2$ |

To prove the rule, the first triple gives
$$
C_x\,M\,T\,M=C_{n^x}\,T\,M=M[V]^{n^x}=K^s M.
$$
The modular countdown is the one proved above, now starting at zero wrappers. Discard $a$ complete triples. With b zero the head M is ready. With b two, the next triple leaves $M\,M=C_{n^n}$. With b one it leaves $M\,T\,M=M[V]^n=K^2 M$, which discards the first two members of one further triple, again leaving $M\,M$. Any shortage leaves unused wrappers. The counter r decreases at every transition. This proves full normalization. Zero scores zero and one reduces to $K^2 C_1$, a miss.

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Score | 0 | – | 2 | – | 256 | – | 6 | – | 16,777,216 | 9 | – |

The whole computation reduces to **at most two modular powers**, whatever the original iteration count. Let c and e be the costs in triples at the two possible states n and $z=n^n$.

* If n maps to itself, the test is $c\mid n$ and the score is n.
* If n maps to z and z stays there, the test is $n\ge c$ and $e\mid n-c$. The score is z.
* Otherwise the states alternate. The residues 0 and c modulo $c+e$ score n and z respectively. All other residues miss.

This follows by grouping the transition sequence into cycles. The graph at each input has just two states. Its edge costs still depend on that input.

### No eventual period

First, $n=2^k-2$ always scores n for $k\ge2$. Here $n^n$ is divisible by $q=2^k$, so s stays zero and each step costs one triple.

Fix any proposed positive period h, and write its odd part as H. Choose an odd $u\ge3$ with $2^u\equiv2\bmod H$, for example one plus a sufficiently large even multiple of Euler's totient of H. Set $t=2^u-1$, so $t\equiv1\bmod H$. We will find arbitrarily large k such that
$$
n'=t\,2^k-2
$$
misses. These inputs are eventually congruent to $2^k-2$ modulo h.

Choose k among multiples of $\varphi(u)$, so $2^k\equiv1\bmod u$. Then $n'-k\equiv t-2-k\bmod u$. As k varies in these multiples the least residues fill one class modulo $D=\gcd(\varphi(u),u)$ within $[0,u)$. The odd divisor D is strictly smaller than u. Consecutive representatives in this class have opposite parity. Fix an **even** representative j and take arbitrarily large k attaining it.

Since $n'$ is even and $n'\equiv-2\bmod q'$ for $q'=t2^k$, we have
$$
(n')^{n'}\equiv 2^{n'}\equiv 2^k 2^j\pmod{q'}.
$$
Indeed $2^u\equiv1\bmod t$ and $n'-k$ is nonnegative. Hence $s=2^k(t-2^j)$. The factor $t-2^j$ is positive and divisible by three because u is odd and j even. Thus every transition is the first row of the table, returning to the same x. Success would require
$$
p=1+2^k(t-2^j)/3\quad\text{to divide}\quad n'=t\,2^k-2.
$$
But $n'/p<t$, while an integral quotient would be $-2\bmod 2^k$. For sufficiently large k this is impossible. The two inputs in the same h class give opposite answers, proving the claim.

### Infinitely many large spikes

Take $a=2^b$ for $b\ge1$, $k=2^a$, and $n=2^k$. Then $a\mid k$, so $n\equiv1\bmod(k-1)$ by $2^a=k$. Both possible x values, n and $n^n$, are even and congruent to 1 modulo the odd $k-1$. Thus $x\equiv k\bmod 2(k-1)$.

Modulo $q/2=2^{k-1}+1$ we have $2^{k-1}\equiv-1$. Consequently $n^x\equiv2^x\equiv2^k\equiv-2$ there. Both sides are even, giving the same congruence modulo q. This makes s equal to two throughout. Every transition uses two triples and sets x to $n^n$. Since n is even we finish exactly, scoring $n^n$.

The running record therefore attains its computable upper bound $n^n$ infinitely often. In particular this source cannot have a universal running record. It demonstrates how repeated execution of a short fixed instruction can lead to provably irregular domains through a modulus constructed at runtime.

## How we found it and how to check it

The [observer](../observe498.cpp) uses an environment machine with a stack of unevaluated operands. It demands exactly two outer binders and follows the one path of a literal numeral. It reports a wrong shape as a dash and a fuel stop as a question mark with the observed prefix length. A prefix is never counted as a score.

* I ran all 228,349 unclassified 38-bit sources at inputs 0 through 32 with 2,200 machine steps per input.
* Among the 6,655 with at least eight observed hits from 7 to 32, seven showed a conflict for every candidate period from one to six. A conflict requires an observed hit and an observed miss that distance apart. Unknowns establish no conflict.
* I reran those seven through input 160 with 500,000 steps. All observations finished. The minimum periods fitting the **finite** hit vectors from inputs 25 through 160 were 2, 60, 3, 2, 12, 12 and 3 in rank order. This singled out 29354020. The finite test has no power to exclude sparse or delayed universality elsewhere.

[Arithmetic checker and discovery replay](../period498.py). The first command checks source encodings, small β reductions, fixed-family periods, the moving countdown, its two-state shortcut and explicit conflicts for all proposed periods through 50. The remaining commands replay the selection from scratch.

~~~sh
python3 period498.py
python3 unknown495.py --jobs 1 38
g++ -O3 -std=c++17 observe498.cpp -o work/observe498
gzip -dc work/unknown/38.csv.gz | work/observe498 38 32 2200 > work/obs498.csv
python3 period498.py --audit work/obs498.csv
~~~

The infinite claims are mathematical arguments, without a Lean verification.
