# 672. A quadratic number of finite rows in 31 bits

[The 25 sources](../results/size670/rivals.csv) · [Paired-level checks](../short672.py) · [The 30-bit moving base](664-knots.md) · [Comparison with Tromp](671-tromp.md)

Use the first 25 rows in the rivals table, numbered from one, all exact 31-bit sources. Give the program the Church numeral $M=C_n=\lambda f z.f^{[n]}z$ for free. Count all bits of the unshared full normal-order β-normal form, without η. Work at $n\ge3$. Put $F_0(x)=x+1$, $F_{r+1}(x)=F_r^{[x]}(x)$ and $A(n)=F_n(n)$, with brackets counting iterations.

**Rows 1–24 have primitive recursive size bounds.** Row 25 has a very different behavior.

~~~text
Q = (λx.x x) (λt a.t (t a) t)    0100011010000001011100111010110
~~~

For $d=\lfloor(n^2-1)/2\rfloor$ and a fixed integer k, eventually
$$
F_d(n)\ \le\ s_Q(n)\ <\ F_{d+k}(n).
$$

It returns a numeral on even inputs and a one-binder answer on odd inputs on this tail. It beats [the 29-bit size champion](653-exchange.md) on both progressions, since $d>2n+2$ eventually. But $d+k<A(n)$ eventually, so it loses to [P](664-knots.md) on evens and [J](655-witnesses.md) on odds. The statement here concerns these 25 rows. It does not itself settle the earlier double-diagonal queue at 31 bits.

## Where the square comes from

Write $T t a=t(t a)t$, $X_0=M$, $X_{i+1}=T X_i$ and $N=n^2$. The operator $X_1$ acts by $X_1 b=b^{[N]}M$. Consequently
$$
Q M=T(T M)T=X_1(X_1 T)X_1=X_1 X_N X_1=(X_N^{[N]}M)X_1.
$$
Each level runs its predecessor twice, then supplies a copy of that predecessor. In [the 30-bit machine](664-knots.md) each level runs its predecessor only once. The second use here squares the length of the initial hierarchy.

A state $(j,b)$ represents b copies of $X_j$ in composition, for b a power of n, starting at one. A singleton represents $X_j$ itself since these are abstractions. At tag zero this is $C_{n^b}$. At any positive tag a fresh variable yields a neutral body. Indeed $X_1 z=z^{[N]} M$, and two neutral-producing applications followed by one further operand preserve neutrality. Each positive level on a neutral keeps at least n copies of that input. Readout exists by induction on levels, including each lower captured argument. Thus every state has at least b bits of output.

Write $f_i$ for the action of one $X_i$. Then
$$
f_0(j,b)=(j,nb),\qquad
f_{i+1}(j,b)=f_h^{[a]}(i,1)
\quad\text{where } (h,a)=f_i^{[2]}(j,b).
$$
A special case is $f_1(j,b)=f_j^{[Nb]}(0,1)$.

### The tag collapse

Independently of b the returned tag is

| Operator | Result tag |
|---|---|
| 0 | j |
| 1 | $j-1$ for positive even j, otherwise zero |
| Even $i\ge2$ | $i-1$ |
| Odd $i\ge3$ | zero |

Every action also returns count at least nb. Verify by induction on the pair of indices sorted largest first. For the zero operator the rule is direct. For a positive operator p the two calls of $f_{p-1}$ are on smaller pairs. The first retains at most the old maximum and is strictly below p if p is that maximum. If $p=1$ the final power applies $f_j$ from zero. For $j>1$ it stays strictly below j, using smaller pairs, and for $j=1$ it stays zero. If $p=2$, two tag-one actions give zero, so the final power simply multiplies the count at tag one. For even $p\ge4$ both preceding actions return tag zero again. For odd $p\ge3$ the intermediate h is $p-2$. Its power on $p-1$ gives zero immediately except at $p=3$, where two steps $2\to1\to0$ suffice. These power calls all use smaller pairs. The two preceding actions give $a\ge n^2 b$ and the final count is at least $n^a$. This proves both induction claims and well-foundedness.

Starting from $(0,1)$ the N applications of $f_N$ end at tag zero for odd n or $N-1$ for even n. Supplying $X_1$ therefore gives tag one or zero respectively, proving the shape assertion.

### Lower bound

For odd $i\ge3$ write $f_i(0,b)=(0,L_i(b))$. We have
$$L_{3+2j}(b)\ge F_{j+1}(b)$$
on the allowed counts. At 3 use $nb\ge2b$. At $i+2$, the two $f_{i+1}$ actions leave tag i and count $a\ge n^2 b$. Hence the last power acts by $f_i$ on $(i+1,1)$ once, then by $L_i$ another $a-1\ge2b$ times. Spend b iterations getting from a positive count to at least b, and b more to majorize the next row by monotonicity of the reference functions.

For odd N the second of the N actions already uses $L_N$ on a count at least n. For even N the first $f_N$ uses $L_{N-1}$ twice from one, with second argument at least n. The last operand $X_1$ retains the bound because applying a state of count b to it gives count at least $n^b$. This proves the claimed lower bound.

## Upper bound by sharing the first two actions

The [word lemma](665-words.md) alone gives an upper bound $F_{N+O(1)}(n)$. Indeed $X_{i+1}$ is the word for $X_i$ twice followed by an append of $X_i$, so height rises by one and the initial trees have primitive recursive size. To halve the coefficient we exploit the collapsed tags.

For arbitrary input $(j,b)$ let q be the count after **two** $f_1$ actions. The tag is now zero. Hence the output of $f_2$ is $(1,n^q)$. For every odd $i\ge3$ we will express the count of $f_i$ as $U_i(q)$ for a single function $U_i$. At 3, from $(1,n^q)$ run $f_2$ again and then supply $X_2$ by the rule for $f_3$. This is primitive recursive in n and q, since only fixed levels through 2 occur. More generally fixed levels cost primitive recursive arithmetic by the sorted-pair induction with a finite number of pairs.

Put $g(b)=n^{Nb}$, the count of $f_1(0,b)$. At odd i write
$$
L_i(b)=U_i(g(g(b))),\qquad
H_i(v)=L_i^{[Nv]}(1),\qquad
E_i(v)=n^{L_i(U_i(g(H_i(v))))}.
$$
Here $f_1(i,v)=(0,H_i(v))$ and $f_{i+1}(i,v)=(i,E_i(v))$. In fact $f_{i+1}$ on **any** input with two-step count q returns $(i,n^{L_i(U_i(q))})$. These formulas follow by two $f_i$ actions and a tag-zero power.

Precompute once, independently of q,
$$
w=E_i^{[N-1]}(n^{L_i(L_i(1))}),\qquad e_i=U_i(H_i(w)).
$$
The first number is the count after N applications of $f_{i+1}$ from $(0,1)$, giving $(i,w)$. So $f_1(i+1,1)=(i,w)$, its next $f_1$ gives $(0,H_i(w))$, and $f_i(i+1,1)=(0,e_i)$. Therefore the next pair of levels has exact formula
$$
U_{i+2}(q)=L_i^{[a-1]}(e_i),\qquad a=E_i(n^{L_i(U_i(q))}).
$$
The two variable-length loops, one inside $E_i$ and one outside it, run in sequence. Neither needs to recompute the expensive first copy $e_i$.

### Charging the loops

Let p majorize n, all stored constants and current inputs. Choose an absolute $r_0\ge3$ high enough to pay for $U_3$, g, initial syntax, $N$ and the elementary arithmetic on counts by one $F_{r_0}$ call each for sufficiently large p. For $i=3+2j$ set $r=r_0+j$. After storing constants through $e_{i-2}$, $U_i,L_i$ each fit in at most **ten** calls of $F_r$ on p, uniformly in i.

Here is the induction. Once $e_i$ is available too, the formula for $U_{i+2}$ or $L_{i+2}$ has two scans of $L_i$, interspersed with fixed-length sequences of elementary arithmetic and calls to $U_i,L_i$. Each fixed sequence costs at most one $F_{r+1}$ call on a common tail. Each scan needs at most two such calls once its count and initial bound are covered by p, since $p+F_{r+1}(p)\ge10p$ eventually. There are three fixed sequences and two scans, within ten calls. This pays for all intermediate sizes too.

To store $e_i$, each E or H costs a fixed number of $F_{r+1}$ calls, and N repetitions therefore cost a fixed number of $F_{r+2}$ calls once N itself is in the budget. This is incurred once per level pair. With the table complete, each of the N main actions starts at tag zero or $N-1$. The odd case uses $L_N$. In the even case use first $n^{L_{N-1}(L_{N-1}(1))}$ then $E_{N-1}$. The final operand uses a zero-tag power for odd N. For even N it uses $f_{N-1}$ first on $(1,1)$, whose two-step q is primitive recursive, then a counted loop of $L_{N-1}$. Printing a numeral or a composition of $X_1$ costs primitive recursive arithmetic in n and its count by straightforward copying and de Bruijn encoding. Altogether at most $C(N+1)$ calls of $F_{r_0+d+2}$ from n suffice, for a fixed C. Two calls of the next row absorb this polynomial number, and one more row gives the strict upper estimate.

## The other twenty-four rows

Write $I x=x$, $K x y=x$, $D x=x x$, $R x y=y x$, $T' x=x(K x)$. Every use of these names here is local. All claimed orbits are β identities. The estimates below only need primitive recursive ceilings. A positive numeral fixes I and constant functions. Feeding one numeral to another exponentiates their indices.

* **1, 23.** Repeatedly supply K to M, n times in 1 or N times in 23. The first operand gives the composition power of n copies of K. The second gives $K^{[n]}K$, from which each K operand drops a wrapper until reaching K again, followed by $K K$ and K alternately. In 1 the final fresh operand is reabstracted. In 23 the final M is supplied directly.
* **2, 10, 22.** Iterating $T'$ on I or M alternates the seed and its constant wrapper. The clocks are N in each case. The outer M in 2 fixes either resulting function, and the final I or M in the others only requires one application.
* **3, 17.** In 3 feed M repeatedly to K since $\lambda b.M b$ reduces to M. The first two operands give M and the rest exponentiate. In 17 supply M repeatedly to $K D$, giving D then $M M$, again followed by exponentiations.
* **4.** For $P_d b=K^{[d]}b$, the update $x\mapsto x(\lambda b c.x b)$ sends $P_d$ to $K^{[d]}P_{d+1}$. Each wrapped state loses one wrapper per update. Start at $P_0=I$.
* **5.** Let $Y_0=I$, $Y_{i+1}b=b Y_i b$. Then $Y_i I=I$ and $Y_i Y_j=Y_j$ for all i,j. At positive indices the product is $Y_{i-1} Y_{j-1} Y_{i-1} Y_j$, reducing by induction on the sum to $Y_{i-1} Y_j=Y_j$. At a zero index use the identity or the first law. Hence $x\mapsto x(\lambda b.b x b)$ advances exactly one level. The trees have linear size.
* **6, 8.** For $Y_0=M$ take $Y_{i+1}b=K(Y_i b)$ or $b Y_i b$. At final I these give $K^{[n]}I$ and I, respectively.
* **7, 20.** Put $Y_{i+1}b=b(b Y_i)$ from M or I. The final I in 7 returns the previous level. In 20 the final M yields the N-fold composition of the previous level. Every positive level takes a neutral to a neutral of twice its size plus the stored tree and a constant number of nodes. Iterating this bound from a fresh variable gives primitive recursive readout.
* **9, 21.** Apply the N-fold R tower on M or I to the opposite seed. In 9 this removes one R. In 21 it produces the n-fold composition of the tower one level lower, read by attaching its payload to a fresh head repeatedly.
* **11, 12, 19.** Use the [shell calculus](285-word-budget.md). In 11 the update is K composed with $X X$. In 12 it is $X(X\circ K\circ K)$. Both use only primitive recursive shell application and composition from M. In 19 the repeated squares from K alternate K and $K K$, then receive M.
* **13.** For $Y=R^{[s]}C_s$ the update $X\mapsto X R X$ sends $C_s$ to Y, then Y to $C_{s^s}$. Indeed $Y R=Y$ and $(R v)(R v)=v v$. Repeated exponentiation and constructing an explicit tower of that index are primitive recursive.
* **14, 15.** The update $X'b=X b U$ supplies N trailing M or I arguments in all. On a fresh b the head $M b$ becomes neutral after the first argument. Print the remaining list.
* **16.** From M the step $X K X$ yields $K^{[n]}M$, then loses two wrappers at a time until reaching M or $K M$. The latter is fixed.
* **18.** The first part builds $K^{[n]}M$. Two more operands peel two binders.
* **24.** With $V t a=a t a I$ the answer is $V V M=M V M I$. Each $Y_i=V^{[i]} M$ fixes I, by induction using $Y_{i+1} I=Y_i I I$.

Run **python3 -B short672.py** to check the BLC identities for rows 13 and 25 and the paired recurrences against the original one-step rule at levels through 61. The finite surrogate machines replace count multiplication by n with a cyclic transition on large representatives and replace $n^a$ by a transitions from one. The three surrogates passed on kbld.uk. This tests the algebra only. The asymptotic and normalization proofs are handwritten.
