# 644b. The fourth call crosses the boundary

~~~text
37.13772261  0001011000011010000001100101101110110
             λm.m (λx.x x) (λa b.b (b m a))
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost and use full normal-order β including under binders without η. Only a literal Church numeral up to renaming earns an index. The running maximum starts at $-1$.

**Theorem.** For $n\equiv2\pmod6$ with $n\ge10$, the program has no full normal form. Inside its second square a pair of calls to the fourth tower gives a numeral. The next pair uses that numeral to send the same computation past a moving boundary and into a divergent call.

For the other even inputs at least ten, **every** $W_i^{[k]}M$ with $i\ge3$ is numerical precisely at even k and always normalizes. This does not settle the whole source there.

## Ingredients from the previous note

Assume throughout that n is even, at least ten and **not** divisible by three. We extend [644](644-square.md), whose argument on multiples of six already gives the second statement there. Use

$$
 G a b=b(b M a),\quad W_i=G^{[i]} G,\quad U=W_1,\quad
 w=n^{n+1},\quad Z(k)=W_2^{[k]}M,\quad V(k)=W_3^{[k]}M.
$$

Brackets mean iteration. Write $[a]_p=\lambda x.a^{[p]}x$, $Q_i=[W_i]_p$, $Y_i=G^{[i]}M$. Ordinary towers have a numeral N at zero, a bare $X_i=G a$ above a parent a of height $i-1$, or a power $P_i=[X_i]_p$ at positive height. A pure tower has only bare levels below its top power or bare letter. Indices and stored long counts are positive powers of n, with the original M kept fixed inside G. Repeated class letters allow different counts.

Every **new numerical answer** has index one modulo three. Indeed each terminal numerical operation gives $b^a$ with b a power of n and a even. We retain the special initial index n separately. For $s$ a numerical index put $v(s)=s n^s$. Then $v(s)\equiv s\pmod3$.

By 644, a $W_2$ orbit from $C_s$ goes through $[U]_{v(s)}$, a pure power at even height at least eight, and a new numeral. In fact **every triple increases the index by at least three**. The second height in the gap proof is at least $(n-1)n-2$ if $s=n$ and at least $2w+(n-3)v(s)-2$ otherwise. Both exceed $s+3$. The third call ends with at least two copies of a bare tower of that height on a numeral, so the [pair estimate](635-square.md#a-pair-lemma-for-arbitrary-towers) suffices. Thus if $3\mid k$, $Z(k)=C_s$ with $s\ge n+k$.

## Two useful uniform estimates

**High powers.** Every $P_i$ at $i\ge7$ goes to a numeral under $W_2$, even with a powered parent. Its index is at least i. To prove this let $P_i M=C_r$, so $r\ge i$, and put $U^{[r]}M=P_t$ at odd $t\ge3$. Then

$$ W_2 P_i=X_i^{[p-1]}\big(U^{[r]}(P_t a)\big),\qquad X_i=G a. $$

If a is bare the first $X_t$ gives height $i-2$ or $i-4$ by [635](635-square.md#the-jump). If a is powered, the first $X_t$ gives height $i-2$ for even i and N for odd i by the power table.

* For even i the second copy gives N. The remaining even count preserves N. Thus the outer U stack from N gives an odd power. The first remaining $X_i$ gives N.
* For odd i with a bare the first height is odd and at least three. The second copy drops one and the third gives N by the two-step rule in 635. With a powered we already have N after one. In either case $P_t a=P_{t-1}$. The outer U stack therefore ends at an even height, with count greater than r by the growth argument of 644. Even at height two this pays the threshold for $X_i$, so it gives N.

In both cases $p-2$ further copies on N preserve N and prove the index bound.

**Long U stacks.** Consider b a power of n with $b\ge w$. For the run $U^{[b]}M$ we get odd height $t\ge w+1$, and if $b>w$ then **$t\ge(n-2)b-1$ on a pure tower**. More generally $U^{[b]}a$ gives height at least seven when a is any pure ordinary datum of height $d<b-5$. The same high conclusion holds for $U^{[b-1]}N$.

Here is the estimate. Number the calls through $m=b$ or $b-1$. If there is a jump, let e be the step of the last one and q its incoming count. In the starts below the countdown begins with a power at height at least two within the first five calls, with count at least n. Every drop or jump increases the count, so $q>e$. Write z for the index at the jump, with $z\ge n q$ by 644. The final height is

$$ z-q-1-(m-e)>0 . $$

Thus $z>b$ even for $m=b-1$. Both are powers of n, so $z\ge n b$. The final height is at least $(n-2)b-1$ and the tower is pure.

For completeness consider every start without a jump.

* On N, possibly after up to two preliminary steps, the second step from N starts the bare tower at height $2v(s)-1$. With l calls from N the final height is $2v(s)+1-l$. Positivity for $b-2\le l\le b$ requires $v(s)\ge b$ by the gap between powers. This gives height at least $b+1$. In particular on M with $b>w$ a jump was necessary.
* On $X_1=G C_s$, the first step is $X_1(C_s^{[w]}G)=X_1[G]_v=G^{[v]}(Y_v C_s)$ with $v=s^w$. This has height $2v-1$. Again $2v-b>0$ requires $v\ge b$.
* On a bare $X_d=G a$ at $d\ge2$ the first step gives $X_d(a^{[w]}G)$ of height at most $d-1$, either N or a power. Indeed $a=G c$ and $a G=G(Y_1 c)$. For positive c one has $Y_1 c=c N$ by the [bare calculation](635-square.md#where-the-source-uses-the-jump), giving height $d-2$ for $a G$. For numerical c this has height one. Further ordinary calls stay below d by [170](170-blocks.md). At height one a power goes to N under U, reducing to the first case. Otherwise a countdown from at most $d-1$ cannot stay above one that long without jumping.

Only the bare and numerical starts are needed below. For a powered start simply drop from d if $d\ge2$, and use $U P_1=N$ otherwise.

## The third tower on a numeral

We need $U W_2=W_2(U^{[w]}G)=N$. Indeed $U G=G(G(Y_1 M))$ is a pure $X_2$. With $X_2=G X_1$, $U X_2=X_2(X_1^{[w]}G)$ gives $P_1$, since $X_1 G$ is another bare level one and the next call gives N. Thus $U^{[3]}G=N$. The remaining $w-3$ calls yield an even height at least $w+4$ without a jump. Apply the high-power estimate.

For $C_s$ with $s\equiv1\pmod3$, put $v=v(s)$. By 644,

$$ W_3^{[2]} C_s=W_2^{[v]}(Z(v) W_2),\qquad Z(v)=[U]_b $$

where $b\ge w$ comes from $Z(v-1)$. Now $U^{[b]} W_2=U^{[b-1]}N$ is high. The first $W_2$ gives N. The remaining $v-1$ copies return a numeral of index at least $n+v-1$, hence larger than s and at least w. This proves an alternating orbit from every such numeral.

This also gives the all-height statement when $n\equiv1\pmod3$. For every power $p\ge w$ of n the same calculation with p replacing v gives $W_3[W_2]_p=N$ of index at least w. Apply the [height induction in 644](644-square.md#the-two-periods) from three onward.

## The exceptional start when n is two modulo three

Henceforth $n\equiv2\pmod3$. We give the exact sequence of shapes on the third orbit. For some even $i>4w$ it is

$$
 M,\quad Q_2,\quad Q_1,\quad P_i,\ P_{i-1},\ldots,P_1,\ N,\ Q_2,\ N,\ Q_2,\ldots
$$

All powers in the countdown are pure.

**A large ordinary power on the second tower.** For any pure $P_j$ with $j>2w$ we have $P_j W_2=P_{j-1}$ on its parent. The first copy gives $X_j W_2=W_2(U^{[w]}X_{j-1})$. The inner stack drops one height per step from a tall bare start, leaving height $j-1-w$. Thus the first copy gives N. The remaining odd count gives the parent power.

Now $Z(w)$ is a pure power much taller than $2w$. Indeed $w\equiv2\pmod3$, so the last two steps start at $Z(w-2)$ of index at least $n+w-2>n$. Use the gap estimate in 644. Consequently $Z(w)W_2$ is still high and

$$ V(2)=W_2^{[w]}(Z(w)W_2)=[U]_b . $$

The first call gives N, the next $w-2$ copies give a new numeral, and its index exceeds n. Thus $b>w$. Next

$$ V(3)=U^{[b]}((U^{[b]} M)W_2). $$

The inner tower has pure odd height $t\ge(n-2)b-1>2w$. Acting on $W_2$ drops one and the b calls drop b more. Thus $i=t-1-b\ge(n-3)b-2>4w$, even as claimed.

**Countdown.** For any pure $P_j=[X_j]_p$, write $X_j=G a$, $P_j M=C_r$. Then $r\equiv1\pmod3$ and $r\ge j$. We have

$$ W_3 P_j=X_j^{[p-1]}\big(W_2^{[r]}(Z(r)a)\big). $$

Here $Z(r)=[U]_b$ with $b=v(s)$ from $Z(r-1)=C_s$, so $s\ge n+r-1$ and $b>j+5$. The long-stack estimate makes $U^{[b]}a$ high. The first $W_2$ gives N, and $r-1$ copies preserve numericality. The final $p-1$ copies of $X_j$ give the parent power or N at level one. We reach N at step $i+3$ and alternate thereafter by the preceding numerical rule.

## Crossing the boundary

Since $V(w)$ is at height $h=i+3-w$, write it $[X_h]_p$ with pure $X_h=G a$, $a=X_{h-1}$. First we show that **$V(w)W_3$ is numerical**.

We have $X_h W_3=W_3(W_2^{[w]} a)$. For any pure $X_d=G X_{d-1}$ at $d\ge12$,

$$ W_2 X_d=X_d(X_{d-1}^{[w]}U)=X_d P_{d-2}=P_{d-3}. $$

The middle step is the [power-on-U rule of 635](635-square.md#where-the-source-uses-the-jump), then use equal parity. Thus the second call in $W_2^{[w]}a$ gives a numeral with index at least $h-4$. The $w-2$ remaining calls are triples. Therefore $X_h W_3=[W_2]_v$ with $v=v(s)$ for some $s\ge h-4$, $s\equiv1\pmod3$.

The second copy gives $X_h[W_2]_v=W_2^{[v]}(Z(v)a)$. Here $v>h+5$ and $v\equiv1\pmod3$. As in the countdown, the first $W_2$ sees a high power and returns N, and $v-1$ further calls preserve N. The last $p-2$ copies of $X_h$ give a numeral of index at least h by the pair estimate.

Finally

$$ W_4^{[2]}M=W_3^{[w]}(V(w)W_3)=C_u,\qquad u\ge h. $$

Indeed this is the alternating orbit from a newly computed numeral, and every pair increases its index. The third call gives $[W_3]_q$ with $q=v(u)>i+3$ since $h=i+3-w$ and $i>4w$. The fourth gives

$$ W_4^{[4]}M=W_3^{[q]}(V(q)W_3). $$

The boundary was at odd step $i+3$. Now q is even and past that point, so $V(q)=Q_2$. The product $Q_2 W_3$ exposes $W_2 W_3$, which exposes $W_2 U=U W_{w+1}$. By [621](621-strip.md#how-to-get-trapped) this exposes $W_{w-2}^{[w]}M$, hence $W_4^{[4]}M$ again. Every return spends contractions. All binders occur and [nonerasure](224-relay.md#why-an-eager-execution-can-refute-full-normalization) excludes a full normal form. The actual second square $U U$ also exposes $W_4^{[4]}M$ by the same descent. This proves the theorem.

## Replay and scope

~~~sh
python3 -B boundary644b.py
python3 -B -m unittest -v test_boundary644b test_square644
~~~

The [recognizer](../boundary644b.py) combines this progression with the [odd multiples of three](621-strip.md). It can report the shape of the third orbit before the uncertainty about i matters. An answer using a supplied value of i is conditional on that value. The [checks](../test_boundary644b.py) cover the two sides of the boundary, stack inequalities and power-table entries. They do not execute astronomical orbits. The inductions are handwritten. This result excludes full normalization on a second infinite progression. Weak-head behavior, the unrestricted score and the whole source on the other four residue classes remain open.
