# 647. The second square stays inside a narrow band

~~~text
37.13772261  0001011000011010000001100101101110110
             λm.m (λx.x x) (λa b.b (b m a))
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost and use full normal-order β including under binders without η. Only a literal numeral up to renaming scores its index. The running maximum starts at $-1$.

**Theorem.** For even $n\ge10$ the whole source is now decided.

| n modulo 6 | Full result |
|---:|---|
| 0, 4 | A Church numeral. Already the third square is numerical. |
| 2 | No normal form by [644b](644b-boundary.md). |

Write $w=n^{n+1}$ and $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md#which-fast-growing-hierarchy). On the two numerical progressions the index m eventually satisfies, for a fixed positive integer c,

$$ F_{\omega+w-3}(n)\le m<F_{\omega+c w}(n)<L^{[2]}(n). $$

In particular the even inputs give a record above L but [lose to Cascade](628b-depth.md). No conclusion on the remaining odd inputs follows from this comparison.

## The route through the square

Fix either numerical progression and set $r=n\bmod3$, zero or one. Define $G a b=b(b M a)$, $W_i=G^{[i]} G$, $U=W_1$, $Q_i=[W_i]_p$ where $[a]_p=\lambda z.a^{[p]}z$. N is a numeral with index a positive power of n. A class symbol may represent different counts on different occurrences. All stored counts are positive powers of n by [644](644-square.md). In particular all long counts are even and congruent to r modulo three. We use $Q_i$ with $p\ge w$. For $v(s)=s n^s$,

$$
 W_i C_s=[W_{i-1}]_{v(s)},\qquad
 W_i W_j=W_j(W_{j-1}^{[w]} W_{i-1}),\qquad
 W_i Q_j=W_j^{[p]}\big((W_j^{[p]}M)W_{i-1}\big).
$$

All three are β identities for positive i,j, by expanding the argument in $(G a)b=b((b M)a)$. A multiplication of waiting counts flattens under the waiting binder.

The two core rules we will prove are

$$
\begin{aligned}
 W_i Q_j&=\begin{cases}
 Q_{j-1}& i\equiv j\pmod2,\\
 N& i\not\equiv j\pmod2
 \end{cases}
 &&(i\ge4,\ j\ge3,\ -4\le i-j\le5),\\
 W_k W_{k+1}&=Q_{k-2} &&(k\ge5\text{ odd}).
\end{aligned}
$$

There is no need to evaluate the entire product table. Indeed $W_2 U=U W_{w+1}$ would launch another enormous calculation. We only need a band ten differences wide.

**Finish assuming these rules.** The source squares G exactly n times. Its second square is

$$ U U=U W_w=W_w(W_{w-1}^{[w]}G). $$

Write $j=w-1$, odd. Put $Y_i=G^{[i]}M$. The [alternating orbits](644b-boundary.md#the-third-tower-on-a-numeral) and [644](644-square.md#the-two-periods) give $W_a^{[p]} M=N$ for $a\ge3$ and even p. Thus

$$ W_j G=G(Y_1 W_{j-1})=G\big(W_{j-1}(W_{j-2}^{[w]} M)\big)=G Q_{j-2}=J. $$

Write $Q_{j-2}=[W_{j-2}]_c$. The next call gives

$$ W_j J=J\big(W_{j-2}^{[cw]} W_{j-1}\big). $$

The first of these cw copies gives $Q_{j-4}$ by adjacency. The second gives $Q_{j-5}$ by the band, the third N. The remaining odd number gives $Q_{j-3}$. Now

$$ J Q_{j-3}=W_{j-3}^{[p]}\big((W_{j-3}^{[p]}M) Q_{j-2}\big)
 =W_{j-3}^{[p]} Q_{j-2}=Q_{j-4}. $$

The first call in the last expression gives N, leaving an odd count. Thus the third and fourth calls of $W_j$ from G give $Q_{j-5}$ and N by differences four and five. The remaining even count preserves numericality.

We have proved **$U U=W_w N=Q_{w-1}$**. The next square is $W_j^{[q]} Q_j$, using the actual count q. Its first two calls give $Q_{j-1},N$ and the remaining even count preserves N. All later squares just send index s to $s^s$.

## Ordinary data and the two clocks

An ordinary datum at height zero is N. At positive height d it is either bare $X_d=G a$ with ordinary parent a one level lower, or $P_d=[X_d]_p$. A pure tower has no powered parents. Use [the ordinary power rules](635-square.md#the-power-table). At heights at least three, $X_d P_e$ gives N on opposite parity and $P_{e-1}$ on equal parity. At height two on the right, the same opposite-parity answer holds when the count exceeds d. Pairs of $X_d$ on N preserve N and increase the index. One copy gives the parent power at $d-1$. A power of a parent which was already powered means the flattened product.

Use E and O for high ordinary powers of even and odd height. In the fixed calculations below, high starts can be taken above 50, with the exact losses indicated, and the return $W_2 P_d=N$ only requires $d\ge7$. In particular no asymptotic threshold is needed inside a descent.

We recall three facts, including the quantitative margins used below.

1. For $p\ge w$, the orbit $W_2^{[p]}M$ gives N of index greater than p if $r=0$, or $[U]_b$ with $b>p$ if $r=1$. Indeed the [period is three](644-square.md#the-two-periods) and each triple increases the index by at least three as in [644b](644b-boundary.md#ingredients-from-the-previous-note). At $r=1$ the previous answer has index at least $n+p-1$. Also $W_2 Q_1=E$ on a pure tower by [the gap](644-square.md#the-gap). Its height is at least $(n-1)n-2$ even at $p=w$.
2. For $a\ge3$, $W_a[W_{a-1}]_p$ is N of index greater than p when $p\ge w$. At three, for $r=1$ use $W_2^{[p]}(U^{[b]}W_2)$ from [644b](644b-boundary.md#the-third-tower-on-a-numeral). The first copy gives N, so the final index is at least $n+p-1$. For $r=0$ use the $p+t-1$ copies from $[U]_b$ in [644](644-square.md#the-two-periods), with $t>p$. Two copies reach N, and triples add at least three. These estimates start an induction. Once the claim holds at a, every pair of $W_a$ increases any numerical index s beyond $v(s)$. Hence $W_a^{[p]}M=C_t$ with $t>p$ for $p\ge w$. To lift the result one level put $C_b=W_a^{[t]}M$. Then $W_{a+1}[W_a]_p=W_a^{[p+t-1]}[W_{a-1}]_b$. Its first call already gives index above $b>t>p$, and the remaining pairs increase it.
3. For $p>w$ a power of n we have $U^{[p]}M=P_t$ on a pure tower with odd $t\ge(n-2)p-1$. Also $U^{[p]}N$ has odd height at least p, allowing equality $p=w$ here. These are the [single-stack bounds](644b-boundary.md#two-useful-uniform-estimates). They use only the gap between powers of n and [644](644-square.md), so also hold at $r=0$. Likewise $W_2 P_d=N$ of index at least d for $d\ge7$, including powered parents. In particular $U W_2=N$ by [644b](644b-boundary.md#the-third-tower-on-a-numeral) on both progressions.

In the rest of the proof we compute ordinary power products by keeping the parent when the answer comes from a final bare call on N. The important reduction for a power $P_d=[X_d]_p$, $X_d=G a$, $P_d M=C_s$, is

$$ W_i P_d=X_d^{[p-1]}\big(W_{i-1}^{[s]}((W_{i-1}^{[s]} M)a)\big). \tag{1}$$

Here $s>2d$ and $s>w$. For positive parent height, $X_d^{[2]}M=a^{[w]}[a]_u$ with $C_u=a^{[w]}M$. Twice using the [pair estimate](635-square.md#a-pair-lemma-for-arbitrary-towers) gives $u\ge n+w+d-1$ and index at least $u+w+d-1$. Further pairs increase it. At height one, $X_1 M$ has index at least $n^w$. If $i\ge4$, or $i=3$ and $r=0$, the innermost application to a therefore gives $P_{d-1}$ when $d\ge2$.

### Fixed ordinary rows

Here is the table for high d. An arrow down means the power of the parent, at $d-1$.

| i | $r=0$, d even | $r=0$, d odd | $r=1$, d even | $r=1$, d odd |
|---|---|---|---|---|
| 2 | N | N | N | N |
| 3 | ↓ | N | ↓ | ↓ |
| 4, 6 | N | ↓ | N | ↓ |
| 5, 7 | ↓ | N | ↓ | N |

Only rows through five are needed at $r=1$.

At $r=1$, $W_3$ decrements **every** $P_d$, with N at one. Use the [countdown of 644b](644b-boundary.md#the-exceptional-start-when-n-is-two-modulo-three). Its proof uses that $s\equiv1\bmod3$, also true here. It extends to nonpure towers. Indeed $W_2^{[s]} M=[U]_b$ with $b>s+5$ by the triple estimate. The long U stack on a is high even when a has powered parents. For bare $G c$ at height $e\ge2$, the proof there starts with $c^{[w]}G$. Flatten c if powered. Its first bare call $(G u)G=G(Y_1 u)$ is ordinary, of height at most $e-1$ since $Y_1 u=N$ for powered u, for bare u it gives $u N$, and for numerical u it is numerical. The rest stays below e. From a powered start simply use the ordinary countdown. These are all the cases of the single-stack proof. Consequently $X_d Q_2=N$ whenever the count of $Q_2$ is a power $s\ge w$ with $s\ge d$, by the same calculation with this s in place of the computed one.

At $r=0$, $W_2^{[s]} P_{d-1}=E$ after a first N and a remainder two modulo three. Hence (1) gives N for odd d. For even d, $X_d$ sends E to O then N, leaving an odd count for the parent power. This proves row three.

At four and above, when i and d have opposite parity, the $s$ copies on $P_{d-1}$ in (1) end at N. Indeed the preceding row first drops and then gives N, followed by pairs. For $i=4,r=1$ the countdown takes $d-1$ steps, even in this case and covered by $s\ge d$. The last $p-1$ copies then give the parent power.

On equal parity the preceding row reaches N after an odd count, so the s calls give $Q_{i-2}$. Its count exceeds d. For the long countdown at $i=4,r=1$, this follows from $s>2d$ and growth by at least two per remaining pair after $d-1$ calls. At four, $X_d Q_2$ is N for $r=1$ and E for $r=0$. Either way the $p-2$ further copies give N since d is even. For $i\ge5$ one $X_d Q_{i-2}$ gives N by the already proved opposite-parity calculation on $P_{d-1}$ at row $i-2$, using the count of $Q_{i-2}$ in place of s. This proves the table. The height losses in this induction before reaching row two are at most two per row.

### A few bare arguments

For bare towers above $2w+50$ with at least four bare levels at the top, $P_d W_2=P_{d-1}$. Indeed $X_d W_2=W_2(U^{[w]}X_{d-1})=N$ by the tall bare drop and countdown. Also for $d\ge12$ with the top three levels bare,

$$ W_2 X_d=X_d(X_{d-1}^{[w]}U)=P_{d-3} $$

by [635](635-square.md#where-the-source-uses-the-jump). This last formula still holds when the parent is itself a power of such a tall bare letter, by multiplying its count into w.

For odd t from $U^{[p]}M$ with $p>w$, let $B_j=P_t W_j$. We will also use ordinary towers with the same high range at $r=1$. These towers have at least ten initial bare constructors, with the lower levels allowed to contain powers. The large margin $t>2w+100$ pays for all the fixed losses below.

* At $r=0$, $X_t W_3=W_3(W_2^{[w]}X_{t-1})$. The inner stack gives N at its second step, then $Q_1$ of count above w. For any such count b, $W_3[U]_b=U^{[b]}((U^{[b]} M)W_2)=E$. Indeed acting on $W_2$ drops one and the b steps drop b more from height at least $(n-2)b-1$. Thus $X_t W_3=E$. Since t is odd the following $X_t$ gives N, and $B_3=N$.
* At $r=1$, $W_2^{[w]} X_{d-1}$ instead ends at E, since $w-2$ is two modulo three. Hence $X_d W_3=O$ for either parity of large d. Thus $P_d W_3=N$ for even d and $P_{d-1}$ for odd d.
* On either progression $W_3 X_d=X_d(X_{d-1}^{[w]}W_2)=P_{d-3}$ in this large range. At $r=0$, $W_3^{[w]} X_{t-1}$ therefore reaches N at the second step, then alternates to N. Thus $X_t W_4=Q_3$. The next $X_t$ gives N by $W_3$ on $P_{t-1}$ for an even count at $r=0$. Hence $B_4=N$.
* At $r=1$, $W_3^{[w]} X_{t-1}$ ends at height $t-w-3$, even and high. Hence $X_t W_4=N$ and $B_4=P_{t-1}$.

We now give the two short calculations that supply the bottom edge of the band. In each, a use of the entry $W_5 Q_3=Q_2$ is justified **as soon as** $W_4 Q_2$ is known. Indeed $W_3 Q_4=W_4^{[p]} Q_2$ gives N at $r=0$ since $W_4 Q_2=E$ and $W_4 E=N$. At $r=1$ it gives $Q_3$ since $W_4 Q_2=N$. Thus $W_5 Q_3=W_3^{[p]}Q_4$ gives $Q_2$ in either case. For the second case the first three steps give $Q_3,Q_2,N$ using $W_3 Q_3=Q_2$ and $W_3 Q_2=N$.

## Bottom edge on multiples of six

For $p>w$ the formula $W_j[U]_p=U^{[p]}((U^{[p]}M)W_{j-1})$ uses precisely $B_{j-1}$. Thus the answers for $j=3,4,5$ are E, O, O. The E case was proved above, and the O cases use a long U stack on N.

We compute $W_2 Q_j=W_j^{[p]} Q_1$ for $j\ge3$. The count of $Q_1$ here exceeds w by the quantitative orbit bound. The first call gives the respective E, O, O above. At three and four the next two calls drop one and reach N, so the answers are $Q_2,Q_3$. At five the second call already gives N, leaving N. Also $W_2 Q_2=Q_1$ by the period-three rule of 644. This proves $W_4 Q_2=E$ by following $W_2^{[p]}Q_3$ through $Q_2,Q_1,E,N$ with two steps modulo three left.

That suffices for the one additional row. For $B_5$, the first call is $X_t W_5=W_5(W_4^{[w]} X_{t-1})$. In the inner stack $W_4 X_{t-1}=X_{t-1}N=P_{t-2}$ by $B_3=N$ on the odd level $t-2$. Then $W_4$ drops once and reaches N, leaving $Q_3$. Hence $X_t W_5=W_5 Q_3=Q_2$ as justified above. The next $X_t$ gives E by the $W_2$ period on $P_{t-1}$. Another gives N. Thus $B_5=P_{t-1}$ by odd remainder. Consequently $W_6[U]_p=E$ for $p>w$, and $W_2 Q_6=N$.

All together, for $j=1,\ldots,6$, $W_2 Q_j$ gives

$$ E,\quad Q_1,\quad Q_2,\quad Q_3,\quad N,\quad N. $$

Since $W_i Q_2=W_2^{[p]} Q_{i-1}$ on this progression, the bottom edge follows.

| i | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|
| $W_i Q_2$ for $r=0$ | N | E | $Q_1$ | E | E |

## Bottom edge at four modulo six

Here $W_i Q_2=W_2^{[p]}(U^{[b]} W_{i-1})$ with $b>p\ge w$. For $i=3$ we already know N. For each of $i=4,5,6,7$ we show the inner result is a high ordinary power, so the first $W_2$ reaches N. Since $p\equiv1\bmod3$ this gives **N throughout the bottom edge**.

We use two stack estimates for powers a and b at least w.

* If $s\ge n a$ is a power of n, then $U^{[b-e]} P_{s-a-1}$ is high for $0\le e\le4$. If there is a jump at step l, take the last one, with incoming count q and index z. The count growth gives $q\ge n+l-1$. The positive final height $z-q-1-(b-e-l)$ implies $z>b$, hence $z\ge n b$. This gives height at least $(n-2)b-1$. Without a jump $s-a-1-b+e>0$ forces $s>b$, since $a\ge w$. Then $a,b\le s/n$ and the height is again large.
* For $a>w$, $U^{[b-1]}(W_3 [U]_a)$ is high. The expression $W_3[U]_a$ runs a U steps from M, acts on $W_2$ and runs a more. The middle action on $P_t$ gives $P_{t-1}$ and **increases** its count. The first $X_t$ on $W_2$ gives N and the remaining copies end in a call on a numeral of index at least the previous count minus two by the pair estimate. Count growth thus holds across the extra drop. There was a jump already in the first a calls. Taking the last jump across the whole run of $2a+b$ steps including the extra drop gives $q>l$ and $z>2a+b$ by the same calculation. Hence $z\ge n\max(a,b)$, proving the bound.

For $i=4$ we need $U W_3=W_3(W_2^{[w]}G)$. The first $W_2 G=G(Y_1 U)=G(U Y_w)$ is a bare tower at height w with a powered parent. The second gives $P_{w-3}$ by the powered-parent extension above. The third gives N. Hence $W_2^{[w]}G=[U]_a$ with $a>w$. Apply the second estimate. This proves $W_4 Q_2=N$ and makes $W_5 Q_3=Q_2$ available.

For $i=5$ use $W_3 G=G(Y_1 W_2)=G(W_2(U^{[w]}M))=X_1$. Here $U^{[w]}M$ has height $w+1$. Then $W_3 X_1=X_1[W_2]_{s^w}=N$ for $X_1=G C_s$ by the $X_d Q_2$ rule. Thus $W_3^{[w]}G=N$ and $U W_4=W_4 N=Q_3$.

**The $Q_3$ exit.** For $Q_3=[W_3]_a$ put $C_s=W_3^{[a]}M$, so $s>a$ and $s\ge n a$. We get

$$ U Q_3=W_3^{[a]}[G]_s,\qquad W_3[G]_s=G^{[s]}(Y_s W_2). $$

The base is N by the large ordinary argument calculation. On that bare tower of height s, $W_3$ gives $P_{s-3}$ and the remaining $a-2$ copies give $P_{s-a-1}$. Thus $U^{[b]}W_4$ is high by the first estimate with $e=2$. This also proves $U^{[b]} Q_3$ high with $e=1$.

For $i=6$, $W_4 G=G(Y_1 W_3)=G(W_3(W_2^{[w]}M))=G P_d$ with d even above $2w+100$, on a pure tower by the $W_3[U]_a$ calculation for $a>w$. The next $W_4$ gives $P_d$ again in shape. Indeed $P_d^{[w]} W_3=N$ by the even bare-argument calculation, so $(G P_d)N$ is another power on that base. Then $W_4 P_d=N$, leaving an odd number of calls. Thus $U W_5=W_5 Q_3=Q_2$. We have $U Q_2=W_2^{[a]}(U^{[c]}G)=N$ for $a\ge w$ and $c>a$ from $W_2^{[a]} M$. Indeed $U^{[3]}G=N$ and the remaining $c-3$ steps give high height. The single-stack proof works with three preliminary calls, since the first powered countdown begins at step six with count at least ten, and $2v(s)+1-(c-3)>0$ forces $v(s)\ge c$ without a jump. Finally $U^{[b-2]}N$ is high by the same estimate, as required.

For $i=7$, $W_5 G=G(Y_1 W_4)=G(W_4 N)=G Q_3$. The next call is

$$ W_5(G Q_3)=(G Q_3)(W_3^{[aw]} W_4) $$

where a is the count in this $Q_3$. Here $W_3 W_4=W_4(W_3^{[w]}W_2)=W_4 Q_2=N$, since $W_3 W_2=W_2(U^{[w]} W_2)=N$ by the high bound on $U^{[w-1]}N$ and the first call $U W_2=N$. Consequently $W_3^{[aw]}W_4=Q_2$. The product $(G Q_3) Q_2$ is $W_2^{[p]}(U^{[c]}Q_3)$ for $c>p$ from $W_2^{[p]} M$. This gives N by the $Q_3$ exit. Hence $W_5^{[w]}G=N$ and $U W_6=W_6 N=Q_5$.

It remains to pass from $Q_5$ to $Q_3$. For $j=5,4$ take $Q_j=[W_j]_a$ and $W_j^{[a]}M=C_s$ with $s\ge n a$. Then $U Q_j=W_j^{[a]}[G]_s$ starts at $G^{[s]}(Y_s W_{j-1})$ after one call.

* For five, $Y_s W_4=W_4(W_3^{[w]}Y_{s-1})$. The inner gives height $s-w-3$, odd. The result is a power at the preceding even height. Thus the new bare tower has even height $d=2s-w-4$. Its next $W_5$ gives $P_{d-3}$, since $P_{d-1}W_4=P_{d-2}$ by the odd $B_4$ rule. The next gives N, leaving an odd count, hence $Q_4$.
* For four, $Y_s W_3=W_3(W_2^{[w]}Y_{s-1})$. The inner gives E, so the result is O. The bare tower now has odd height d. Since $P_{d-1}W_3=N$ at even height $d-1$, its $W_4$ call gives $P_{d-1}$. The next gives N, leaving $Q_3$.

Each new bare tower has s bare outer constructors, more than enough for the few top-level rules. The first stack estimate with $e=4$ now finishes $U^{[b]}W_6$. This completes the bottom edge.

## Closing the band

Add $i=3$ to the band. At $r=0$ it follows the same parity rule, and at $r=1$ all five entries are $Q_{j-1}$ for $3\le j\le7$. Induct by increasing $i+j$. The first step in $W_i Q_j=W_j^{[p]}Q_{i-1}$ is always on a smaller sum.

* For $i=3$, use the bottom edge. At $r=1$ one step gives N. At $r=0$ the first N takes one, two, three, two, three steps respectively for $j=3,\ldots,7$. At five the path from $Q_2$ is $Q_1,O,N$. At seven it is $E,O,N$. Odd first return leaves $Q_{j-1}$, even leaves N.
* For $j=3$ and $i\ge4$, the start $Q_{i-1}$ has index at most seven. At $r=1$ it takes $i-2$ steps to N by the preceding rule and the bottom edge. At $r=0$ it takes one step when i is odd and two when i is even.
* For $i,j\ge4$ with the same parity the first call gives N. Otherwise it gives $Q_{i-2}$. The second gives N if $i\ge5$. Its difference $j-i+2$ lies inside the band since the original difference is odd. At four, j is five or seven. The first call is followed by an odd number of calls to the first N from $Q_2$, already calculated above.

This proves all entries. The restriction on the differences is essential to this proof. No $W_2 Q_2$ call on the progression $r=1$ was used.

For adjacency let $A_k=W_k W_{k+1}$ at odd k and $A_k=W_{k+1} W_k$ at even k. For $k\ge2$ let i be the largest odd number at most k. A single formula covers both directions.

$$ A_k=W_{i+1}(W_i^{[w-1]}A_{k-1}). $$

Here $A_1=N$ and $A_2=N$ since $U^{[w-1]}N$ is high. $A_3,A_4$ both equal $W_4 Q_2$ in shape. Indeed at $r=0$ the E from $A_3$ takes two calls of $W_3$ to reach N. For all $k\ge5$ we get **$A_k=Q_{i-2}$**. It suffices that the inner run reaches N after zero, two or four steps. The remaining odd count then gives $Q_{i-1}$, and the final call uses difference two.

At five the input is N or E and $W_5$ takes E through O to N. At later steps the input is $Q_y$ with $y=i-2$ or $i-4$. The band gives $Q_{y-1}$ then N unless $y=3$. In this case i is five or seven, and the second call uses the bottom edge. Either it returns N or two more calls suffice as above. This establishes adjacency and completes the normalization argument.

## Why these are very large even among numerical answers

Here the fast-growing functions use $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$, $F_\omega(x)=F_x(x)$ and $L(x)=F_{\omega+x}(x)$.

**Lower bound.** For any pure tower over a numeral of index at least n, two calls of $X_d$ on $C_s$ give index at least $F_{d+1}(s)$ for even $s\ge n$. At zero use the numerical base of index b, giving $s^{b^2}\ge 2s$. For $X_d=G a$ put $v=v(s)$ and $C_z=a^{[v]}M$. Then

$$ X_d^{[2]} C_s=a^{[v]}[a]_z. $$

The first pair on the right gives a numeral of index at least $z\ge v$ by the pair lemma. There are at least s pairs left. Apply induction to each. For a powered parent, write $a=[b]_k$ and replace $v$ and $z$ in the last expression by $kv$ and $kz$ on b. The same proof applies to the bare parent letter, so the estimate also holds for nonpure towers.

Now restrict s to the numerical indices in the proof, positive powers of n. For $W_2^{[3]}C_s$ the return starts its final pairs at height $d\ge s+3$. The first pair gives index at least d by the pair lemma, the next gives at least $F_{d+1}(d)>F_\omega(s)$. There are at least two such pairs. Thus a triple exceeds $F_\omega$.

A pair of $W_3$ on $C_s$ includes at least $2s$ such triples starting on a numeral. Indeed at $r=1$ it includes $(v(s)-1)/3$ triples. At $r=0$ the formula in 644 gives $(v(s)+t-3)/3$ triples after the first two copies on $[U]_b$, with $t>v(s)$. The first s triples get past s, the next s reach $F_{\omega+1}(s)$. For every higher pair the lift in the quantitative orbit argument gives at least s pairs of the preceding level after a numerical answer already exceeding s. Thus $W_j^{[2]} C_s$ gives index at least $F_{\omega+j-2}(s)$ for $j\ge3$. The third square ends with $q-2$ copies of $W_{w-1}$ on a numeral with $q\ge w$. This proves the claimed lower bound.

**Upper bound.** Use the [counted-loop estimate](294-words.md#paying-for-the-operations) with unary counts and expanded data trees. A stage is a fixed number of elementary operations and counted loops over earlier routines. Given an increasing bound $F_{\omega+c}$ on earlier routines and current size x, x calls cost at most $F_{\omega+c+1}(x)$. A computed count first becomes part of the size. Fixed nesting and preparation thus cost a fixed number of successor rows, uniformly in the level. We give the stage order explicitly since the distinction between ordinary and W heights matters.

1. For ordinary products of maximum height d, use [170](170-blocks.md#first-handle-the-top-operator-then-the-top-argument). At each height first evaluate the top bare operator on lower inputs, using only smaller heights. On a top operand y, the products $y M$, $(y M)a$ and $y((y M)a)$ now use the top-on-lower stage or earlier operations. Powers repeat these calls. As in [609](609-arguments.md#the-cost-of-a-finite-table-of-product-rules), the number of stages through d is polynomial in d, using only finite rows. Since d is at most the size x, two $F_\omega$ calls dominate this bound. This routine accepts arbitrarily large newly built ordinary towers.
2. Add the U stacks on ordinary inputs, the second orbit and the third numerical pair by a fixed number of stages. For example $X_i[G]_v=G^{[v]}(Y_v a)$ constructs an ordinary tower of a counted length. $U P_i$ uses this once and then ordinary products. The other U starts and the calls of $W_2$ on ordinary data use only the ordinary evaluator and these counted stacks. For each further W level up to w add the numerical pair and the action on the preceding $Q$ by the lift. The two inner numerical runs, first return and remaining pairs use only the preceding level. This costs $O(w)$ stages.
3. All exceptional products at the bottom of the band cost a fixed further number of stages. In (1) a power at row i uses a counted scan at row $i-1$ and ordinary operations. In that scan keep actual states, using the old numerical pairs after reaching N. For the unbounded countdown of $W_3$ the loop repeats its already constructed single action on powers. The bare rules consume preceding rows as displayed. The only preliminary band entry needed here is $W_5 Q_3$, constructed from $W_4 Q_2$ before use. The special stacks at $r=1$ go through $Q_3$ first, then $Q_2$ as needed, and finally $Q_4,Q_5$ by the two successive exits. Their long descents all use ordinary stacks or already constructed rows.
4. For each band entry, evaluate the numerical run, then use at most eight smaller-sum products or bottom rules to reach N. The pairs thereafter are already available. For adjacency use one earlier entry, band products and numerical pairs. Neither step treats a repeated **shape** as a repeated number. Keep the actual exponents all the way through. There are at most ten cells per row through level w. Even allowing a stage group per cell, this takes $O(w)$ stages. The final products and at most n remaining numerical operations fit the same budget.

With a fixed integer b this gives $F_{\omega+b w}(x)$ for an elementary initial size x in n, allowing for w and the table layout. Eventually $x<F_\omega(n)$. Thus even two calls to $F_{\omega+b w}$ from n dominate the bound. Taking $c=b+1$ gives the strict upper bound $F_{\omega+c w}(n)$. Since $c w<L(n)$ eventually, monotonicity in both the finite tail index and the argument gives $F_{\omega+c w}(n)<L(L(n))$. In particular the least k with $m<F_{\omega+k}(n)$ grows on the order of $n^{n+1}$ on these progressions.

## Replay

~~~sh
python3 -B even647.py
python3 -B -m unittest -v test_even647 test_square644 test_boundary644b
~~~

The [checker](../even647.py) unfolds 370 band cells and 40 adjacency steps, refuses a same-sum or out-of-band call and checks the end of the argument at actual symbolic heights. It uses the handwritten bottom rules. The [tests](../test_even647.py) include β identities, the exceptional branches and the necessity of tracking the count residue. The infinite inductions and growth bounds are handwritten. This is a result on full β normalization and literal numerical output, with no assertion about weak-head divergence on the failing progression.
