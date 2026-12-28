# 351. Where the levels sit below Bachmann–Howard

The [61-bit function](347-levels.md) $D=\lambda m.m\,H\,m\,m\,m\,m$, $H=\lambda g a b y.y\,g\,g\,a\,b\,y$, gives lower bounds indexed by a succession of Veblen systems. Under full β-normalization without η we measure the index of the resulting Church numeral on positive Church inputs. Here we identify the **limit of the indices used in that proof**.

Take $\Omega=\omega_1$ and $A=\Omega^\Omega$. With the additive-principal collapse $\vartheta$ defined below,

$$
\boxed{L_i=\vartheta(A\cdot i)\quad(1\le i<\omega),\qquad
\Lambda=\sup_{i<\omega} L_i=\vartheta(A\cdot\omega).}
$$

In particular

$$
\varepsilon_0=L_0 < \mathrm{LV}=L_1 < L_{11}
< \Lambda < \mathrm{BH} < \psi_0(\Omega_\omega).
$$

LV is the large Veblen ordinal. BH is the Bachmann–Howard ordinal. We specify the Buchholz convention in the last section. The formula for positive i deliberately excludes zero, since $\vartheta(0)=1$.

The reason for the factor A is simple. A single finite list with arbitrary countable ordinal positions and countable entries can be addressed inside one block of length $\Omega^\Omega$. Changing the base takes us to the next block. Taking every finite number of such changes uses $\omega$ blocks. At the next tower $\Omega^{\Omega^\Omega}$ there is still a strict gap.

## Which collapse?

Use [Fernández-Duque and Weiermann, §3 and Lemma 3.3](https://arxiv.org/pdf/2203.07758#page=6). Write $B=\varepsilon_{\Omega+1}$ for the first epsilon number above $\Omega$. For $a<B$ put $k(0)=0$ and let $k(a)$ be the largest coefficient occurring recursively in the base-$\Omega$ normal form, descending into the exponents. In particular $k(a)=a$ on countable ordinals. Define $\vartheta(a)$ as the least countable additive principal $y=\omega^\xi$ such that

$$
 k(a)<y,\qquad
 b<a\ \land\ k(b)<y\ \Longrightarrow\ \vartheta(b)<y .
$$

At the endpoint use $\mathrm{BH}=\sup_n\vartheta(t_n)$ with $t_0=1$, $t_{n+1}=\Omega^{t_n}$. The comparison rule requires the coefficient condition. The collapse need not preserve arbitrary comparisons of addresses.

## Two ways of reading a vector

Recall [345](345-klammer.md). Start with $f_0(x)=\omega^x$. Write $V_i(P;b)$ for the value of the finite vector of positive positions P with final argument b over base $f_i$. Put $T_i(0)=1$, $T_i(t)=V_i(t:1;0)$ for $t>0$, and $f_{i+1}=T_i$. Then $L_i$ is the first fixed point of $f_i$. We use three facts proved there.

* Within a level, a lexicographically earlier vector has smaller value than y, the value of the later one, provided every entry of the earlier vector is below y. Compare the highest differing position first.
* Every positive-slot value at level i is fixed by $f_i$. For $i>0$ this makes it closed under all earlier levels on positions and entries below it. All positive-slot values are epsilon numbers.
* $L_{i+1}$ is the least positive ordinal closed under addition and all vectors through level i on positions and entries below it.

Write the address of a vector as

$$
 u=\Omega^{p_1}a_1+\cdots+\Omega^{p_m}a_m+b<A,
 \qquad \Omega>p_1>\cdots>p_m>0 .
$$

All entries are countable, and all $a_j$ are positive. Denote the vector's value by $W_i(u)=V_i((p_j:a_j)_j;b)$. The whole address at level i is $q=A\cdot i+u$. The coefficient bound $k(q)$ is the maximum of i, the positions, the entries and b. The unit coming from the exponent $\Omega$ when i is positive is already covered by i.

We need a little room when comparing an address to its value. Define $Ru$ by moving each $p:a$ to $(p+1):(a+1)$, inserting $1:(b+1)$ and using zero as the new tail. This preserves strict lexical order, including at a change of tail. In particular $W_i(R0)=L_i$.

## The two inequalities

We claim for every $q=A\cdot i+u<A\cdot\omega$ that

$$
 W_i(u)\ \le\ \vartheta(q)\ \le\ W_i(Ru).
$$

Induct on q, using both statements at smaller addresses. Only the block endpoints will need to be identified exactly.

**Lower inequality.** Put $y=\vartheta(q)$. If there are no positive positions at level zero, then $\vartheta(b)\ge\omega^b$. Indeed the countable arguments give a strictly increasing sequence of additive principals by the defining condition, so the b-th is at least the b-th principal. With no positive positions at level $i>0$ the value is $T_{i-1}(b)$. For positive b this is the vector $b:1$ in the preceding block with zero tail. All of its coefficients are below y, so the induction hypothesis and the defining condition bound it by y. For zero b the value is one.

Otherwise let p be the least positive position, a its entry, G the normal function determined by the common higher part, and $G_c=E_p^c(G)$ in the notation of 345. By definition $G_a$ enumerates the common fixed points of

$$
 d_r(G_c),\qquad r<p,\quad c<a,\qquad
 d_0(F)(z)=F(z),\quad d_r(F)(z)=E_r^z(F)(0)\ \ (r>0).
$$

For every $z<y$ the value $d_r(G_c)(z)$ comes from a strictly earlier address. Reduce the entry at p to c and use z at r, omitting zero entries. All coefficients are below y. Thus each value is below y by induction and the definition of $\vartheta$. Here y is a limit since $y>k(q)\ge1$. Continuity and inflation give $d_r(G_c)(y)=y$. Write $y=G_a(v)$. Every tail $t<b$ gives an earlier address with coefficients below y, hence $G_a(t)<y$. Consequently $v\ge b$ and $W_i(u)=G_a(b)\le y$.

**Upper inequality.** Put $Y=W_i(Ru)$. The positive slot at 1 makes Y an epsilon number. Also $Y\ge L_i>i$. Every original position and entry is strictly below Y because each has been increased by one. For positions use $T_i(p+1)\ge p+1$ and comparison with the single 1 at that position, and for entries use inflation of each diagonal. Thus $k(q)<Y$.

Consider $q'=A\cdot j+u'<q$ with $k(q')<Y$. All the positions and entries of $Ru'$ remain below Y since Y is a limit. For $j=i$, $Ru'$ precedes $Ru$, so $W_j(Ru')<Y$ by lexical comparison. For $j<i$ use closure under earlier levels. By induction $\vartheta(q')<Y$. This proves that Y is a candidate for the defining minimum.

## At block boundaries

At $q=A\cdot i$ with $i>0$, the upper inequality gives $\vartheta(q)\le L_i$. Conversely $y=\vartheta(q)$ is additively principal and closed under every vector of level $j<i$ with positions and entries below y. Indeed its address is earlier with coefficients below y, so apply the lower inequality there. The first-closure property gives $L_i\le y$.

At $A\cdot\omega$, $\Lambda$ is an additive principal above $\omega$. Every earlier q with $k(q)<\Lambda$ has $W_i(Ru)<\Lambda$ by closure, since the finite shifted data fit below some sufficiently large $L_j$ with $j>i$. The upper inequality makes $\Lambda$ a candidate. Conversely each $A\cdot i$ for positive finite i satisfies the coefficient test at $\vartheta(A\cdot\omega)$. This proves equality.

Finally $A\cdot\omega<t_3=\Omega^{\Omega^\Omega}$ and $k(A\cdot\omega)=\omega<\vartheta(t_3)$. For the latter, even address $\Omega$ has collapse at least $\varepsilon_0$ by the lower inequality and has coefficient one. Every tower from $t_1$ on has coefficient one, so their collapses strictly increase. Hence $\Lambda<\vartheta(t_3)<\mathrm{BH}$.

## Comparing with Buchholz's ordinal

Here the target is specifically $\psi_0(\Omega_\omega)$ in [Buchholz (1986), §1, clauses C1–C3 and Lemma 1.2](https://epub.ub.uni-muenchen.de/3841/). We give a one-sided comparison so no conversion formula between different authors' collapsing functions is required.

Take $\Omega_0=1$ and $\Omega_v=\aleph_v$ for $0<v\le\omega$. Thus $\Omega_1=\Omega$. Let $C_v(t)$ be the least set containing all ordinals below $\Omega_v$ and closed under addition and under $\psi_u(s)$ for $s\in C_v(t)$ with $s<t$ and $u\le\omega$. Put $\psi_v(t)=\min(\mathrm{Ord}\setminus C_v(t))$. Use the equivalent closure description in Buchholz's remark following the staged definition. The sets increase with t, and each least omitted ordinal is additive principal with $\Omega_v\le\psi_v(t)<\Omega_{v+1}$.

We need $C_0(t)\cap\Omega=\psi_0(t)$ as an initial segment. Induct on the construction of a countable member. A sum of two countable members with downward closure also has downward closure. A generated $\psi_0(s)$ has every smaller ordinal in $C_0(s)\subseteq C_0(t)$ by definition, and no $\psi_u$ for $u>0$ yields a countable ordinal.

**Generating large addresses.** We have $B<\Omega_2$ by cardinality, since B is the supremum of the finite towers above. For $s<B$,

$$
 \psi_1(s)=\omega^{\Omega+s},\qquad \psi_1(\Omega_2)=B .
$$

For the first equality induct on s. In $C_1(s)$ the countables are given, higher collapses with index at least two are at least $\Omega_2$, and the available index-one generators below $\Omega_2$ are bounded strictly by the displayed principal by induction. Addition preserves this strict bound. Conversely generate all ordinals below that principal in order. Each uncountable principal there has form $\omega^{\Omega+r}$ with $r<s$. Its argument r is smaller than the principal, since $\Omega+r\ge r$ and there is no epsilon number strictly between $\Omega$ and B. Hence r is available and the induction hypothesis supplies the principal. Finite sums suffice. At $s=\Omega_2$ the same construction covers all of B. Conversely every generated member below $\Omega_2$ stays below B by induction on its construction, using the first equality on the generated arguments of $\psi_1$.

Suppose $\lambda\le B$ and $y=\psi_0(\lambda)$ is a limit. Then

$$
 z<\lambda,\quad k(z)<y\quad\Longrightarrow\quad z\in C_0(\lambda).
$$

Induct on z. Countables follow from the initial segment property. In base-$\Omega$ normal form a monomial $\Omega^p a$ with $p>0$ splits by ordinary Cantor normal form of a into a finite sum of $\omega^{\Omega\cdot p+\gamma}$, where $\gamma\le a<y$. Each summand is $\psi_1(s)$ with $\Omega+s=\Omega\cdot p+\gamma$. Use $s=\Omega\cdot(p-1)+\gamma$ for finite p and $s=\Omega\cdot p+\gamma$ for infinite p. Then $s<z$, since the summand is uncountable and below B. Also $k(s)<y$. Indeed multiplying p on the left by $\Omega$ changes each exponent u to $1+u$, which changes only finite exponents and keeps coefficients below the limit y. The finite p case is immediate. Thus s is available by induction, so the summand is available too.

**Bounding the collapse.** For $a<B$ set $g(a)=\Omega^{a+1}$. This is strictly increasing with $a<g(a)<B$. We claim by induction on a that for every $\delta<B$,

$$
 k(a)<\psi_0(\delta)\quad\Longrightarrow\quad
 \vartheta(a)\le\psi_0(\delta+g(a)).
$$

Put $\lambda=\delta+g(a)$ and $y=\psi_0(\lambda)$. This is an additive principal limit above $k(a)$, since $\lambda>0$ allows generation of 1 and every finite ordinal. For $b<a$ with $k(b)<y$ choose $\delta'<\lambda$ in $C_0(\lambda)$ with $k(b)<\psi_0(\delta')$. To do so take a finite construction of $k(b)$ there. Use one plus the largest argument to any collapse in that construction, or 1 if none. This successor is still below the limit $\lambda$, belongs to the set, and the same construction works in $C_0(\delta')$. Apply the initial segment property.

Now $g(b)<g(a)$ and $k(g(b))\le\max(1,k(b)+1)<y$, so the preceding address lemma gives $g(b)\in C_0(\lambda)$. Also $\delta'+g(b)<\lambda$ since the final block $g(a)$ is additive principal. Hence $\psi_0(\delta'+g(b))$ belongs to $C_0(\lambda)$ and is countable, so is strictly below y. The induction hypothesis bounds $\vartheta(b)$ by that ordinal. This establishes every condition for y to be a candidate and proves the claim.

Apply it to $a=t_n$ and $\delta=\omega$, since $k(t_n)=1$. Taking suprema yields $\mathrm{BH}\le\psi_0(B)$. Finally $\Omega_2=\psi_2(0)$ and $B=\psi_1(\Omega_2)$ both belong to $C_0(\Omega_\omega)$. As $B<\Omega_\omega$, this set also contains $\psi_0(B)$, which is therefore strictly below $\psi_0(\Omega_\omega)$.

## What this tells us about the programs

The [87-bit term](350-audit.md) uses a particular finite level. Its displayed index is strictly between $L_{11}$ and $L_{12}$ by comparison and closure. The variable-input D reaches every fixed index below $\Lambda$ eventually, by [347](347-levels.md#every-fixed-row-below-the-limit). Neither statement bounds D from above. Equality of ordinal indices across two presentations also does not identify their fundamental sequences or values at small inputs.

The ordinal comparison here is a handwritten argument. The finite vector operations and the code extraction can be checked with the following commands. These checks do not decide the transfinite assertions.

~~~sh
python3 -m unittest test_hydra_klammer.Arithmetic test_hydra_87
python3 verify_87.py
~~~
