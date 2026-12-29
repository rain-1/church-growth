# 461. The 43-bit program beats the 44- and 46-bit entries

The smallest win in this round comes from revisiting a known source. Write $N_b$ for the normal-form bit length of the **particular** b-bit entry below from the [Busy Beaver Wiki table](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions). Then

$$
\boxed{N_{44}<N_{46}<N_{43}<N_{48}.}
$$

In fact both gaps are larger than an exponentiation.

$
\boxed{2^{N_{46}}<N_{43},\qquad 2^{N_{43}}<N_{48}.}
$

The 43-bit program is credited to **mxdys**. The result here is the comparison and an infinite interleaving theorem. It does not improve the lower bound for *exactly* 44 or 46 bits. Under an *at most* budget both listed sources can be dropped. Under an exact budget adding an unused binder to the 43-bit program gives the still larger 45-bit entry.

Use full β-normalization without η and count bits of the unshared BLC syntax tree. Application associates left. Square brackets count iterations. Let $C_n=\lambda f z.f^{[n]}z$ and $D=C_2$.

~~~text
F = λx.x (λy.y D x)
L = λx.x D x

43  (λu.u u) F           0100011010000110000101100000011100111010110
44  (λu.u u u u) L       01000101011010101000010110000001110011101010
46  λv.((λu.u u u u) L)  0001000101011010101000010110000001110011101010
48  (λu.u u u u u) L     010001010101101010101000010110000001110011101010
~~~

## Why the first clock has two rounds

Here we derive the score from [Lambweh's 43-bit analysis](https://github.com/rain-1/lambweh/blob/c14ede91e3620163afc5ed3e2789ea8fa829404a/reports/score43.md). Only its lower-bound calculation is needed. Write $H_0=1$, $H_{i+1}=2^{H_i}$. A left spine of i copies of D represents $C_{H_i}$ by $C_a C_b\to^* C_{b^a}$ for positive indices. Let $T(X)=\lambda y.y\,D\,X$ with fresh y. Write $Z[A,B]_i$ for Z followed by i argument pairs A,B.

$$
 F F\to^*T(F)\,T(T(F))\to^* D\,D\,T(F)\,F\to^*F[D,F]_4 .
$$

Indeed $D D=C_4$ up to β, and each T(F) appends a pair. For $N=C_n$ the term $F N$ reduces to $P=\lambda z.z[D,N]_n$. Thus $F D F$ reduces to F followed by four copies of D, producing a left spine of seven copies of D. The next D makes eight. The expression left is $C_{H_8}\,F\,D\,F\,D\,F$.

The crucial step is that **two F calls return to a numeral**. For the P just defined,

$$
 F P\to^*T(P)\,D\,N[D,N]_{n-1}
 \to^* D\,D\,P\,N[D,N]_{n-1}
 \to^*N[D,N]_{5n-1}.
$$

Four copies of P each add n pairs. Each pair sends an index x to $B_n(x)=n^{2^x}$. Define

$$
 S(n)=B_n^{[5n-1]}(n),\qquad G(t)=S^{[t/2]}(2),\qquad m=G(G(H_8)).
$$

All the inputs to G are even since the seeds are even and S preserves evenness. Hence $C_t F D$ gives $C_{G(t)}$ and the remaining F in the original term yields $C_m F$.

Its normal form has a single leading binder around $U_m$, where $U_0=z$, $U_{i+1}=U_i(\lambda y.y\,D\,U_i)$. Each body has $2^i$ free copies of z. In the second copy all these indices gain one bit. So $s_0=2$, $s_{i+1}=2s_i+26+2^i$ for body sizes. Solving and restoring the binder gives

$$
 N_{43}=(m+56)2^{m-1}-24 .
$$

## The clock on the other side

As in [388](388-spines.md), let

$$
 f(x)=x^{2^x},\quad A_x=f^{[x]}(2),\quad g(x)=xA_x,\qquad
 k_2=16,\quad k_{j+1}=g^{[k_j-1]}(16).
$$

We have $L C_x\to^*C_{f(x)}$ and $L L\to^* C_{16} L$. Writing $Q_k=C_k L$, we obtain $L Q_k\to^* C_{A_k}Q_k=_\beta Q_{k A_k}$ by composition. Consequently $Q_k L$ uses the first of its k operations on L itself, then uses the remaining $k-1$ on $Q_{16}$. The left spine of j copies of L yields $Q_{k_j}$. Its normal body starts at z and replaces v by $v D v$ at each step. Each step doubles the body cost and adds 20. Thus

$$
 N_{44}=22\cdot2^{k_4}-18,\qquad N_{46}=N_{44}+2,\qquad
 N_{48}=22\cdot2^{k_5}-18 .
$$

These arguments establish normalization by finite iteration. They never require a reduction to be completed by brute force.

## One step fits between one and two

The two clocks seem to use different operations. The useful unit of comparison is a whole block. For $2\le x\le n$ and $2\le n\le y$ we have

$$
 g(x)\le S(n)\le g(g(y)).
$$

For the lower inequality, at $2\le v\le w$,

$$
 f(v)\le 2^{v2^v}\le 2^{2^{2v}}\le 2^{2^{B_n(w)}}\le B_n(B_n(w)).
$$

Here $B_n(w)\ge 2^w\ge2v$. Thus $2x$ steps of $B_n$ from n suffice to reach $z\ge A_x\ge x$. One more gives at least $z^2\ge g(x)$, and $2x+1\le5n-1$.

For the upper inequality, first spend y applications of f from two to reach at least n. After that $B_n(v)\le f(w)$ for $n\le v\le w$. This takes at most $y+5n-1$ applications of f in total, less than $g(y)\ge16y$. Hence $S(n)\le A_{g(y)}\le g(g(y))$. Comparing one block at a time gives

$$
 g^{[t/2]}(2)\le G(t)\le g^{[t]}(16).
$$

## The two sequences stay interleaved

Write $k'=g^{[k-1]}(16)$ and $k''=(k')'$. Suppose $k\ge16$ and $2(k+1)\le t\le k'-2$. Then

$$
 \boxed{16k'\le G(t),\qquad 16G(t)\le k''.}
$$

On the left, the first g step from two reaches at least 16. The next $k-1$ reach at least $k'$, with one step still available. On the right, the budget $k'-1$ exceeds t by at least one. Each spare step buys a factor of at least 16. These bounds imply the starting hypotheses again with $k',G(t)$.

Start at $k=16,t=H_8$. We have $H_8\ge65536$ and $H_8\le f^{[7]}(2)$ since $f(v)\ge2^v$. Thus $H_8+2\le A_{16}\le g(16)\le k_3$. After two steps,

$$
 16k_4\le m,\qquad 16m\le k_5.
$$

For the lower score comparison use $m-1\ge k_4$ and $m+56>22$. For the upper use $m+56\le 2^m$ and $2m\le k_5$. These give the claimed strict order including the two bits of padding. At every further round the same arithmetic puts the nested score strictly between the two adjacent spine scores.

## The exponential gap

Keep the spare g applications instead of spending them on factors of 16. The same argument gives $g(k')\le G(t)$ and $g(G(t))\le k''$. Also $g(x)\ge2^{2x}$ for $x\ge2$. Indeed $f(v)\ge2^v\ge 2v\ge v+2$, so starting at two, the first $x-1$ applications of f reach at least $2x$. The last one exponentiates.

At the second round this gives

$
 N_{46}<2^{k_4+5}\le2^{2k_4}\le g(k_4)\le m,\qquad
 N_{43}< 2^{2m}\le g(m)\le k_5.
$

But $N_{43}>2^m$ and $N_{48}>2^{k_5}$. This proves both inequalities advertised at the top. The argument works at every positive round.

## Checks and boundaries of the proof

[Shorter.lean](../Church/Shorter.lean) verifies the arithmetic from the definitions through `gaps`, `review`, `jump` and `exponential`. The correspondence from λ terms to these recurrences is the handwritten argument above. [small43.py](../small43.py) parses the four literals, checks 17 then 10 head contractions for the 43-bit launch, and checks the pair counts and β-normal trees for indices one through ten. [Independent replay](461-replay.txt#L266-L298) includes the general theorem. [462](462-third.md) explains why simply copying F again fails.

~~~sh
python3 -BO small43.py
bash replay-lean.sh
~~~
