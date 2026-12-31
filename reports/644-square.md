# 644. A gap between powers forces a return every three calls

~~~text
37.13772261  0001011000011010000001100101101110110
             λm.m (λx.x x) (λa b.b (b m a))
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration and $[a]_p=\lambda x.a^{[p]}x$. Use full normal-order β reduction including under binders without η, scoring only a literal numeral up to renaming. Keep the highest index through the cutoff, starting at $-1$.

Fix **even $n\ge10$**, put $G a b=b(b M a)$, $W_i=G^{[i]} G$, $U=W_1$ and $w=n^{n+1}$. The source squares G n times. We study calls inside the second square $U U$.

[639b](639b-return.md) proves $W_2^{[3]}M$ numerical. The next three calls start at a different numeral. Could the second countdown end too close to the bottom? It would have to nearly cancel **twice** a power of n with a sum dominated by **one** power of n. The gap between powers rules this out.

| Orbit from M | Result |
|---|---|
| $W_2^{[k]}M$ | Always normalizes. Numerical exactly when $3\mid k$. |
| $W_3^{[k]}M$ | Always normalizes. |
| $W_i^{[k]}M$, every $i\ge3$, when $6\mid n$ | Always normalizes. Numerical exactly when $2\mid k$. |
| $W_4^{[2]}M$ | Exact divergence criterion by testing numerical returns one call early in the third orbit. |

[The next note](644b-boundary.md) proves that the fourth tower returns a numeral on its second call for all these inputs, but forces divergence of the whole source on its fourth call for inputs two modulo six.

## A count that increases even during a height drop

Use the [ordinary towers](635-square.md) based on any numeral whose index is a positive power of n. Bare $X_i=G a$ has parent a one level lower, $P_i=[X_i]_p$ is its power, and a pure tower has no powers inside the base of its outer power. Write N for such a numeral. Write $Q_i=[W_i]_p$ for powers on the other side. Equal class letters need not have equal counts.

Every stored long count and every numerical index is a **positive power of n**. The elementary rules for storing these expressions are multiplication of counts, $C_a C_b=C_{b^a}$, $[C_b]_a=C_{b^a}$ and $G a C_s=[a]_{s n^s}$, with the bare operator separate. A term with a given number of copies can be evaluated by iterating the bare action. The decreasing number of calls remaining is a loop counter, never itself stored as a new composition count. In particular a subtraction in a height formula need not preserve powers of n.

Ordinary products terminate by [170](170-blocks.md). Use the [power table, pair estimate and jump rules](635-square.md#the-power-table). Whenever $U P_i$ starts at $i\ge2$ its **new count exceeds the old count p**.

* At $i\ge3$ the first three copies of $X_i$ in the jump proof reach N. Of the remaining $p-3$ copies the first $p-4$ take that numeral to $C_t$ with $t\ge n+p-4$ by the pair estimate. The last gives the parent power with count $t n^t$, possibly multiplied by an existing count. The height drops by one.
* At height two, write $P_2 M=C_z$. Two copies leave height $z-3$. The $p-2$ countdown steps each increase the count by at least three. In particular the final count is **at least $p+3$**. The new height $z-p-1$ is odd and $z>p$, hence $z\ge n p$. The new power is pure.

For any even $v\ge w$, the result $U^{[v]}M$ is $P_t$ of odd height $t\ge3$. At the second step the bare tower has height $2w-1$, followed at step three by a power at height $2w-2$. Each subsequent step flips parity and never falls below two.

For odd $t\ge3$ we have $P_t U=P_{t-1}$ on its parent, **also with strictly increasing count**. The [calculation in 635](635-square.md#where-the-source-uses-the-jump) extends down to three. Indeed $X_t U=U(G^{[w]}a)$ has powered height $w+t-2$ by the tall bare rule, the second copy drops one, the third gives N and the remaining odd number gives the parent power. The same final-count estimate as for $U P_t$ applies.

## The gap

Take **any** power $v$ of n with $v\ge w$. We claim that

$$ W_2[U]_v=U^{[v]}((U^{[v]}M)U) $$

returns a pure power at even height $h\ge8$. The two stacks perform $2v$ calls in total. Between them, applying the first answer to U drops the height once more. With no jumps the final height would be $2w-2v\le0$, so at least one jump occurs. Purity follows from the first jump onward. All the updates after step two flip parity, so h is even.

Let the jumps in order have incoming counts $q_j$ and indices $z_j$ as above. Write J for their number. Relative to dropping one level, the extra height from a jump is $z_j-q_j-2$. Thus

$$ h=2w-2v+\sum_{j=1}^J(z_j-q_j-2). $$

The decisive observation is **$q_{j+1}\ge z_j$**. Immediately after jump j the count is at least $q_j+3$. Before the next jump the height drops $z_j-q_j-3$ times to two. Every drop increases the count by at least one, including the step between stacks if crossed. This proves the observation. In particular $z_{j+1}\ge n z_j$.

* If $v=w$, even one extra height is at least $(n-1)n-2$.
* Otherwise $v\ge n w$. If $z_J\le v$ the geometric sum gives $h\le 2w-2v+vn/(n-1)<0$, impossible.
* Therefore in this second case $z_J\ge n v$. The last jump alone adds at least $(n-1)v-2$, giving $h\ge 2w+(n-3)v-2$.

This proves the claim without estimating the number of jumps.

## The two periods

For every N, $W_2 N=[U]_v$ with $v=s n^s\ge w$ when $N=C_s$. By the gap, the second call gives a pure power at even height at least eight. The [return rule of 639b](639b-return.md#an-entire-class-has-the-same-next-answer) gives N on the third call. This last numeral has index at least w. Indeed the return proof ends with at least two paired copies of a bare $X_i$ on a numeral, and the first pair on $C_s$ already gives index at least $s n^s$ by the pair estimate. Thus we may restart. Every intermediate positive power has just one leading binder with variable head after normalization. This proves the numerical period three of $Z(k)=W_2^{[k]}M$.

Now suppose $6\mid n$. We claim, for every $i\ge3$ and every power $p\ge w$ of n,

$$ W_i[W_{i-1}]_p=N\quad\text{of index at least }w. $$

Since $W_i C_s=[W_{i-1}]_{s n^s}$, this gives the claimed alternating orbit. At three, $Z(p)=C_t$ with $t\ge w$, since $3\mid p$. Hence

$$ W_3[W_2]_p=W_2^{[p]}[W_2]_t,\qquad
 W_2[W_2]_t=W_2^{[t]}[U]_b,\qquad C_b=Z(t). $$

Here $3\mid t$ as well, so $b\ge w$. The total $t+p-1$ copies of $W_2$ start at $[U]_b$ and number two modulo three. The gap applies even though b need not be of the special shape $s n^s$. The answer is N of index at least w.

For the induction step put $C_t=W_i^{[p]} M$ and $C_b=W_i^{[t]} M$. Both indices are at least w since the orbit alternates and both counts are positive even. Then

$$ W_{i+1}[W_i]_p=W_i^{[p]}[W_i]_t,\qquad W_i[W_i]_t=W_i^{[t]}[W_{i-1}]_b . $$

Now the $t+p-1$ copies are odd and start one step before a numeral. This proves the induction at all heights.

## The third tower also terminates off the progression

For general even n, [635](635-square.md#every-finite-iteration-of-the-second-tower-on-m) gives a closed state set for $W_2$ consisting of N, ordinary powers and $Q_1$. We show $W_3$ preserves this set enlarged by $Q_2$.

On $Q_2=[W_2]_p$ it gives $W_2^{[p]}(Z(p)W_2)$. If $Z(p)$ is an ordinary power, its product with $W_2$ is ordinary. Indeed $X_i W_2=W_2(U^{[w]}a)$, and the long U iteration on ordinary a gives an ordinary power as detailed below. If $Z(p)=Q_1$, use $U W_2=W_2(U^{[w]} G)$, also ordinary. The remaining U copies are harmless. Finally $Z(p)=C_t$ implies $3\mid p$, hence $3\mid n$. The preceding calculation applies even if $p<w$, because $t\ge w$ and only the count b at the start of the final iteration needs the gap.

On N the result is $Q_2$. On $Q_1$ it uses $(U^{[p]}M) W_2$, already ordinary. On an ordinary power it iterates $X_i$ on a power of $W_2$, whose first step is $W_2^{[p]}(Z(p)a)$ with a ordinary. This last result is numerical, ordinary powered or $Q_1$. Another $X_i$ on $Q_1$ returns an ordinary power. This proves closure. In particular only the numerical state gives $Q_2$.

## The exact obstruction at four

Write $V(k)=W_3^{[k]} M$. The term $W_4^{[2]}M$ has **no full normal form if and only if** one of the following holds.

1. $V(w-1)$ is numerical.
2. $V(w)=C_t$ and $V(t-1)$ is numerical.

Either condition proves failure of the original source. Both are impossible on multiples of six by the alternating orbit.

Indeed $W_4^{[2]}M=W_3^{[w]}(V(w) W_3)$. If $V(w)=Q_2$, the innermost $W_2 W_3$ exposes $W_2 U=U W_{w+1}$, the first collision in this test. If $V(w)=C_t$, the next call is

$$ W_3 [W_3]_t = W_3^{[t]}(V(t) W_2). $$

Here $V(t)=Q_2$ exposes $W_2 W_2$, hence $U U$, the second collision. Both collisions expose $W_4^{[2]}M$ again by the [descent of 621](621-strip.md#how-to-get-trapped). Nonerasure precludes a full normal form.

For the converse, ordinary powers or $Q_1$ acting on $W_3$ give ordinary data by the safe rows below. On $W_2$ the same holds, and a numeral acting on $W_2$ gives $Q_2$. The remaining third-tower calls therefore finish by the preceding closure. The tests on V are decisions in principle, with no realistic claim that evaluating the actual orbit lengths is affordable.

## How far does the product method go?

A [finite dependency check](../square644.py) extends this dichotomy through $W_5$. Keep exact data and counts. Stop if a collision below is exposed. For $2\le i\le5$ and $1\le k\le w$, the procedure on $W_i^{[k]}M$ either produces a normalizable datum or exposes an infinite reduction. This is a proof of termination of a decision procedure for the internal calls, without a classification of their outputs across n.

Let $D_0$ contain N and ordinary powers. Add $Q_1,\ldots,Q_d$ to get $D_d$. Each $W_i$ and its powers have normal forms in isolation, by opening on a fresh variable. Each $W_i$ with $i>0$ leaves that variable as the head with normalizing children, and further copies preserve a neutral head. The following two identities drive the table.

$$
 W_i W_j=W_j(W_{j-1}^{[w]}W_{i-1}),\qquad
 W_i Q_j=W_j^{[p]}\big((W_j^{[p]} M)W_{i-1}\big).
$$

### Ordinary and bottom rows

A long U iteration on ordinary data or G gives an ordinary power. For N or a power use 635. For bare $X_i=G a$, $U X_i=X_i(a^{[w]}G)$. If a is numerical the inner result is $[G]_v$ for large v and $X_i[G]_v=G^{[v]}(Y_v a)$ with $Y_v=G^{[v]} M$, a tall ordinary tower. Otherwise a single bare $X_j=G b$ on G gives $G(Y_1 b)$, ordinary, and all later operations are ordinary. From G itself use $U G=G(Y_1 G)$ and $Y_1 G=G(Y_1 M)$. In each case ten copies suffice to pass the preliminary bare terms and reach a power.

For $j\ge2$ suppose $W_j$ is established on ordinary data and $D_{j-1}$, giving $D_{j-1}$ or a collision. Then an ordinary $X_i$ sends $Q_j$ to $D_{j-1}$ or a collision. Indeed the formula for $W_i Q_j$ replaces $W_{i-1}$ by its ordinary parent a. The inner result on M acting on a stays in $D_{j-1}$ by the earlier rows. At $j=1$ the inner result is an ordinary power and the outer U stack gives an ordinary power. Thus an ordinary power on $Q_j$ drains at least one rank per copy until ordinary.

Likewise $X_i W_j=W_j(W_{j-1}^{[w]} a)$ gives $D_{j-1}$ or a collision, including the tall bare rule at one. Thus an ordinary power on $W_j$ drains to ordinary data for $j\le4$. Conversely $W_d$ for $d\ge2$ on an ordinary power iterates its bare letter on $Q_{d-1}$, reaching ordinary data. On a bare $X_i$, use $X_i(a^{[w]}W_{d-1})$. A numerical a gives $Q_{d-1}$ inside and a positive-height a gives ordinary data by the preceding drain. This proves the ordinary row at d from earlier rows.

For the special U row on $Q_j$ through $j=3$, the inner $W_j^{[p]} M$ acts on G. Ordinary powers on G give ordinary data. Powers of $W_1,W_2$ on G use $U G$ above and $W_2 G=G(Y_1 U)$, ordinary since $Y_1 U=U Y_w$. If the inner result is a numeral we instead get $[G]_v$, with

$$ W_j [G]_v=G^{[v]}(Y_v W_{j-1}). $$

At $j=2$ use $Y_v U=U(G^{[w]}Y_{v-1})$. At three use $Y_v W_2=W_2(U^{[w]}Y_{v-1})$. Both are ordinary. Thus $U Q_j$ returns at most $D_{j-1}$ or stops, and long U iteration from $D_3$ drains to ordinary data.

### Bare collisions and the finite induction

In this table an integer b means $D_b$ or a collision in a subsidiary call. A cross means an immediate route to a collision.

| Left on right | $W_1$ | $W_2$ | $W_3$ | $W_4$ |
|---|---:|---:|---:|---:|
| $W_1$ | × | 0 | 2 | 3 |
| $W_2$ | × | × | × | × |
| $W_3$ | × | 0 | × | 3 |

* Equal heights expose $U U$ by descending both indices. Each $W_h U$ gives $U W_{w+h-1}$. For $h\le3$ this exposes $W_{w+h-4}^{[w]} M$ by 621, hence every starting call $W_i^{[k]}M$ under consideration. The other crosses in row two expose $W_{j-1} U$ by the bare identity. Thus every cross encountered inside a starting call regenerates the starting call after positive work.
* The entry $U W_2$ was proved above. For $U W_3,U W_4$ use the bare identity with $W_2 G$ and $W_3 G=G(Y_1 W_2)$ respectively. Both are ordinary. The inner repeated calls then use lower rows. For $W_3 W_2$ the inner U stack starts with the safe $U W_2$, so the outer $W_2$ sees an ordinary power. For $W_3 W_4$ the inner $W_3$ stack starts with this last safe entry, then uses $D_2$.

For $d=2,\ldots,5$, first establish the row $W_d Q_j$ for $j<d$ and then, through four, the column $W_i Q_d$ for $2\le i\le d$. The output bound is $D_{\max(i,j)-1}$. Indeed $W_j^{[p]} M$ gives an ordinary power, possibly N if $j>1$, or $Q_h$ with $h<j$. On $W_{i-1}$ these give respectively ordinary data, $Q_{i-1}$, or a call to the bare table followed by $p'-1$ copies of $W_h$, where $p'$ is the count of $Q_h$. Every remaining iteration uses already available rows and columns. The checker verifies these dependencies for all sixteen cells, with the bare and U rules as handwritten lemmas. It does not merely test sample counts.

At six the same argument would need $U W_5$ and potentially $U Q_4$. In the latter calculation a numerical inner answer exposes $G^{[v]}(Y_v W_3)$, and the present argument does not force the base to be ordinary. This is where the proof stops.

~~~sh
python3 -B square644.py
python3 -B -m unittest -v test_square644
~~~

The [tests](../test_square644.py) check the source, the β identity for power products, the gap calculation, the two periods and failure on missing dependencies. The inductions are handwritten. For the whole source, [644b](644b-boundary.md) proves failure of full normalization at inputs two modulo six from 14 onward, complementing the [odd multiples of three](621-strip.md). The other four progressions and the unrestricted score remain open.
