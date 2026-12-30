# 608. Two ways to regenerate a gap, and a delayed reset among the 37-bit contenders

[The recognizer](../demand608.py) covers **29 programs** in the [37-bit comparison queue](../results/round606/open37.csv). Twenty lacked even a computable ceiling. All 29 eventually lose to Clock. One delayed total program scores on infinitely many odd inputs as well as even ones. It beats B at infinitely many cutoffs but loses eventually to the [two-step program P](596-pairs.md).

Use full normal-order β reduction including under binders, without η. Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost and score k only for a literal $C_k$. Keep the maximum through cutoff N starting at $-1$. Brackets denote iteration. When applied to no argument $A^{[r]}$ denotes the abstraction waiting for one. Write $a[b]_r$ for r successive operands b, $K a b=a$, $R a b=b a$, $\Delta a=a a$, $Z=K M$, $I a=a$, $q=n^n$, $Q=M M=C_q$. In source terms Z, $K a$ and $R a$ abbreviate direct lambda abstractions. Ranks are zero-based. We need only $n\ge16$ throughout. This leaves an unknown constant from the finite prefix.

Use $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md). Every rank here is **eventually below L** except 13762637 and 13774136 (below a fixed iterate of L) and 15746927 (below P). All bounds compare at the same cutoff N. A second surprise is that [13248630](#a-hidden-ackermann-diagonal) hides a genuine Ackermann diagonal in its self-application. The earlier order is in [606](606-census.md).

Two standard facts make subcalculations useful.

* In a term with **no unused binders**, existence of a single infinite subreduction refutes full normalization by the [nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization). We write $u\leadsto v$ when finitely many forward β steps from u expose v anywhere inside a reduct. Use this rule only in nonerasing syntax, possibly after eliminating some erasers.
* A strict demand following a head contraction reduces any putative finite weak-head cost, even with arbitrary forward β simplifications in between. See [the head-step lemma](115-spine.md). This second method works in erasing syntax too.

## A swap with two different bases

Write $\bar a=\lambda b c.a\,c\,b$. Five entries start from M and iterate a swap.

| Rank | Body under the input binder |
|---:|---|
| 12039636 | $M(M(\lambda a.a\,\bar a) M)$ |
| 17285833 | $M(M(\lambda a.a\,\bar a)) M$ |
| 17785375 | $M(\lambda a.a\,\bar a) M M$ |
| 17240161 | $M(\lambda a.a(a\,\bar a)) M$ |
| 17253333 | $M(\lambda a.a\,a\,\bar a) M$ |

All five fail to normalize fully on the tail. The recognizer allows a pure tree of M as independent seed, any product of pure trees as clock and pure trees applied on either side of the resulting term. A pure tree uses only M and application. At positive n its value is a numeral by $C_a C_b=C_{b^a}$, so every index is at least n and the source remains nonerasing. In this section take n as the **seed** index after this substitution.

The first three programs use the [fourth-iterate obstruction](291-swap.md) as a subterm. The last two have an earlier obstruction. Let $s z=\lambda y.y^{[n]}z=\bar M z$.

**17240161.** In fact take $a\mapsto a^{[r]}\bar a$ for any fixed $r\ge2$. The first two states are $A=s^{[n^r]}$ and $B=s^{[rn^r]}\bar A=s D$, with $D=s^{[rn^r-1]}\bar A$. Write $H=\bar B$. Then $B H=H^{[n]} D$ and $H z y=y^{[n]}D\,z$. Thus the third iterate contains

$$ B(B H)=(B H)^{[n]}D\leadsto (B H)D\leadsto D D. $$

The [word proof](291-swap.md#creating-the-first-gap) applies unaltered with $h=n^r-1$ in the rule $(\bar A z)y=z^{[n]}(s^{[h]}y)$. For clarity, stripping a pair of s letters on opposite sides reduces the diagonal to $U_1 U_1$ for $U_i=s^{[i]}\bar A$. With letter $r'=\bar A$, the words $P_0=r'$, $P_{k+1}=P_k^n s^h$ have all prefix weights nonnegative for weights $h,-1$. Their totals satisfy $w_0=h$, $w_{k+1}=n w_k-h>0$. The one-letter diagonal exposes $(P_n^n\bar A)\bar A$. All but the last letter can be stripped as in that proof, reaching $U_1 U_{1+nw_n}$. Any positive gap regenerates gap $nh$ by the same two letter rules. No equality between h and the diagonal height is needed.

**17253333.** The step is now $a\mapsto a\,a\,\bar a$. Put $p=n^n$, $h=p-1$. The first two states are

$$ A=s^{[p]},\qquad B=A\,A\,\bar A=\bar A^{[n]}(s^{[h]}A). $$

The third contains $B B$. The trick is to keep **two** bases, $U_i=s^{[i]}A$ and $V_i=s^{[i]}B$. For every $k\ge0$,

$$ B V_k\leadsto U_h V_{k+nh} $$

by peeling n copies of $\bar A$ using the preceding letter rule. When both indices are positive, $U_i V_j\leadsto V_j U_{i-1}\leadsto U_{i-1} V_{j-1}$. Reach $U_1 V_{d+1}$ with $d=k+nh-h>0$. Now

$$ U_1 V_{d+1}= V_{d+1}^{[n]} A \leadsto V_{d+1} V_{d+np}, $$

because $V_{d+1} A=A^{[n]} V_d=V_{d+np}$. A **mixed** pair has turned into two words on the **same** base B. Swap and shorten until reaching $V_1 V_j$ with $j\ge1$. If the right index reaches one first, $V_i V_1\leadsto V_1 V_{i-1}$ for $i>1$. Finally

$$ V_1 V_j\leadsto V_j B=B^{[n]} V_{j-1}\leadsto B V_{j-1}. $$

We are back at a call of the original kind. Every return spends actual steps. Starting with $B B=B V_0$ gives an infinite reduction. This argument works for every $n,p\ge2$ in the algebra, with no prefix-weight arithmetic.

## A delayed reset pays for the next step in advance

**15746927** uses the [fixed argument A of note 297](297-fixed.md), $A a b=b\,a\,M$, and starts from Z. Explicitly its body is $M(\lambda a.a A)Z$. One step removes the wrapper. There remain $n-1$ applications of $x\mapsto x A$ from M. The old theorem normalizes each of them. At zero the result is Z, at one M. At positive n the hits are precisely

$$ n\equiv4\pmod6\quad\text{or}\quad n\equiv1\pmod4. $$

The even branch spends three steps per reset and the odd branch spends four. In particular at cutoffs $6j+4,6j+5$ this beats B eventually by the [margin lemma](479-rounds.md), because the even hit alone gives $2j+1$ resets from the input, hence L-depth $2j$ versus B's $2j-1$.

Why can the extra odd branch never catch P? Write $H_i=A^{[i]} M$, $G_i=A^{[i]} A$ and $h_i(t)$ for the index of $H_i C_t$. A block from $C_p$ reaches $G_p M$ after three steps. At odd input this is $H_k$ and a fourth step gives $H_k M$. Charge a numeral its own index and a positive $H_k$ the potential

$$ w(H_k)=\max(k,n,h_k(n)). $$

The potential includes **the result of the entire fourth step**. For $x\ge n$ and value v of potential at most x,

$$ w(G_i v)\le F_{\omega+i}(x)\qquad(i\ge1). $$

For $G_1 C_t=H_t$ and $G_1 H_k=H_k M M$ this follows from $h_t(n)\le F_{t+3}(n)$ and exponentiation. Indeed two calls of $F_\omega$ cover the first estimate at $t\le x$, and one more covers exponentiation. For $G_{i+1} C_t=G_i^{[t]}M$ use the successor rule directly. For $G_{i+1} H_k=G_i H_{k-1} M M$, the smaller H has no larger potential by the increasing ladder in note 297. The two M arguments cost at most two further calls of $F_{\omega+i}$ because the result is numerical or an H with its next step already charged. These three calls fit inside one successor. Thus **each full reset costs at most $L(p)$, on either parity**. Its index is again at least n. The running maximum is eventually at most $L^{[\lfloor N/3\rfloor]}(N)$, below [P](596-pairs.md) and D.

### Two related self-applications

**13762637** returns $U U U$ and **13774136** returns $\Delta^{[n]}U$, with $U=M A$. Put $V_i=A^{[i]}U$. We have

$$U U=V_n,\quad V_n U=V_{2n-1}M,\quad V_i V_i=V_{i-1} V_{i-1}M M\quad(i>0).$$

For the diagonal use $V_i V_i=V_i V_{i-1}M=V_{i-1}V_{i-1} M M$. Thus the second square gives $V_n[M]_{2n}$. All these products normalize. Indeed U adds n layers to M or an H, $V_1 C_t=H_{tn}$, $V_{i+1} C_t=V_i^{[t]}M$ and $V_i H_k=V_{i-1} H_{k-1} M M$ for positive i,k. The same potential proof gives $w(V_i v)\le F_{\omega+i+1}(x)$ for $w(v)\le x$ and positive i. Only M or an H can reach the base U, which increases the H index to at most $2x$, and $h_{2x}(n)$ fits under two calls of $F_\omega$ at x. Applying M once to any resulting H gives a numeral. The first source therefore costs at most $L^{[2]}(n)$ eventually. For the second, the remaining M arguments and self-powers take primitive recursive work in the current size and n, giving at most $L^{[3]}(n)$ eventually. Both records lose to B.

## Four square machines

Here each body is $M\,\Delta\,F$. More generally allow a product of pure trees as the count of squarings. The following calculations use fresh notation for each F.

**13772109.** $F a b c=c M a$. Set $V_i=F^{[i]}F$, $U_a b=b M a$. The first two squares give $K U_F$ and $U_F$. Also $U_a U_a=Q a a=a^{[q]}a$, so the third gives $V_q$. Since $V_i=K U_{V_{i-1}}$ at positive i, squaring $V_q$ gives $U_{V_{q-1}}$. Squaring $U_{V_i}$ for $i>0$ gives $U_{V_{i-1}}$ since $V_i$ is constant. At the bottom $U_F$ starts the same cycle again. Each answer has the wrong number of binders or a nonnumerical variable head.

**13772494.** $F a b=b M(a b)$. Put $U=F F$, $X=F M$, $Y=F U$. The second square gives $U U=Q X Y$. In $X Y=Y M(M Y)$, the first part $Y M=Q(Q X)$ is a positive power of X. Thus we expose $X(Y^{[n]})$. For every $r\ge1$,

$$X(Y^{[r]})=(Y^{[r]}M)(Y^{[nr]})\leadsto X(Y^{[nr]}).$$

To justify the last arrow, start at $Y M=X^{[q^2]}$. Consider towers built from positive powers of X by replacing V with a positive power of $F V$. Each tower sends positive numerals to positive numerals by induction. Then $Y V=V M(U V)$ and $U V=V M(F V)$ give another such tower. Thus $Y^{[r]}M$ belongs to the class. A tower applied to z exposes $X z$ by descending through the second occurrence of z in $(F V)z=z M(V z)$. The return is nonerasing, proving failure of full normalization at every square from the second. The same proof settles **13760995**, whose body is $F F F=X U=(U M)(M U)$. This exposes $X(U^{[n]})$. Since $U M=X^{[q]}$ and $U V$ again preserves towers, $X(U^{[r]})\leadsto X(U^{[nr]})$ closes the nonerasing loop here too.

**13772648.** $F a b=b(b M)a$. Put $U=F F$, $Y_i=F^{[i]}M$. Then $U M=F^{[w]}$ for $w=q^n$, so

$$ U U=U (U M) F=Y_{2w} F F. $$

For $i>0$ we have $Y_i F=F(F M)Y_{i-1}=Y_2 Y_{i-1}$. These Y levels and their positive powers are [marked blocks](170-blocks.md) because $b(b M)Y_{i-1}$ has mark one. A finer calculation controls the last F. Let N denote numerals of index at least n and of the input parity, and allow long powers with exponents in the same class. Applying a single Y to N at positive height j gives a long power of $Y_{j-1}$, since $Y_j N=N(N M)Y_{j-1}$. At height zero read powers of M as numerical.

**Claim.** Odd levels send N back to N in two steps, and take their immediate predecessor to N in one step. At even positive height j, any positive number of steps from N gives a long power of $Y_{j-1}$.

The base at one follows by numerical application. Suppose j is even. A second or later step acts on a long power B of $Y_{j-1}$, yielding $B(B M)Y_{j-1}$. The first two factors give a numeral by the odd induction (twice the exponent), as needed. Suppose j is odd above one. The second step from N, or one step on the predecessor, has the form $B(B M)Y_{j-1}$ for B a long power of $Y_{j-1}$ or that single level. Thus we get $Y_{j-2}^{[p]}Y_{j-1}$ by the even induction. The inner call $Y_{j-2}Y_{j-1}$ gives $(Y_{j-1}^{[2]}M)Y_{j-3}=Y_{j-2}^{[t]}Y_{j-3}$. Now $p+t-1$ is odd, so the odd induction at $j-2$ gives a numeral. The exponents in these reductions retain the input parity since new stored counts come from numeral applications.

Therefore $Y_2 Y_{2w-1}=(Y_{2w-1}^{[2]}M)Y_1$ is a long power of $Y_1$. Its first call on F gives $Y_2 M$, itself a power of $Y_1$. The second gives a numeral by the formula $Y_1 B=B(B M)M$ and further calls preserve numericality. All subsequent squares are numerical. The maximum initial height is $2w$. The budget below applies.

**13772760.** $F a b=b M a b$. Let $Y_i=F^{[i]}M$ and $V_i=F^{[i]}F$. We have

$$ V_1 V_1=V_1 M F V_1=Y_q F V_1. $$

Positive Y levels preserve numerals and take a positive power of any $Y_j$ to a positive power of the same $Y_j$. This follows by the [right-argument lemma](116-right.md) or by induction in $Y_i b=b M Y_{i-1} b$. In addition $Y_i(F^{[p]})=Y_p Y_{i-1}(F^{[p]})$ is a power of F. Indeed $Y_p Y_{i-1}$ is a power of $Y_{i-1}$ when $i>1$, so induction applies. At one use the numerical case $Y_p M$. Hence the second square gives a positive $V_j$.

Every $V_i$ sends a single $Y_j$ (including M) to a single positive Y level for $i>0$. Use $V_i Y_j=Y_j M V_{i-1} Y_j$, iterating the preceding operator, with F adding one layer at the base. Now $Y_k V_i=V_i M Y_{k-1} V_i$ gives a power of $V_i$ when $i,k>0$, by induction on k as for F. Finally $V_i V_j=V_j M V_{i-1} V_j$ gives a positive V level for $i,j>0$. Here $V_j M V_{i-1}$ is a power of $V_{i-1}$, so induct on i, starting with powers of F. Thus every later square remains a single positive V level, with one initial binder and a variable head.

## Three self-applications from the beginning of the queue

**13248630.** Write $T a b=a(b a)$, $F a=a M(T a)$. The body is $F F$. Take data starting with positive numerals and placing $(T a)^{[p]}$ one level above any datum a, with arbitrary positive count p. Every application of two data gives data, and every datum sends numerals to numerals. For closure, on operands strictly below the top height the formula $a(b a)$ uses only lower products. For an operand at the top, $b a$ uses a lower argument and therefore also gives a lower result. Powers apply the same rule repeatedly.

For the numerical claim prove simultaneously that each datum d has numerical diagonal. Suppose a has both properties. Then $(T a)a=a(a a)$ and $(T a)(T a)=a((T a)a)$ are numerical. On $C_t$, $(T a)C_t=a(a^{[t]})$. For numerical a this is numerical. Otherwise a is a power of $T b$ and its first action on $a^{[t]}$ is $b(a^{[t]} b)$. The first call of $T b$ on b gives $b(b b)$ numerical and subsequent ones preserve that class. This proves preservation. A power of $T a$ has numerical diagonal by the same calculation, since $(T a)((T a)^{[r]})=a((T a)^{[r]}a)$.

Thus F increments data height by one since $a M$ is numerical. Put $U=M F$, $W_i=F^{[i]}M$. We get
$$ F F=(T M)^{[q]}(T F),\qquad (T M)(T F)=M(F U)=M(W_n(T U)). $$
For $i>0$, $W_i U$ gives data because its first call uses $W_{i-1}(U W_{i-1})$. Thus $W_n(T U)$ also gives data, since its first call uses $W_{n-1}(U(W_{n-1} U))$. The rest is ordinary data application.

### A hidden Ackermann diagonal

In fact the outputs of **13248630** are numerical on the tail, and the record satisfies

$$ F_\omega(N)<R_{13248630}(N)<F_\omega^{[2]}(N) $$

eventually. Restrict base indices to at least n. Every positive-height datum sends **every** datum to a numeral. For $(T a)b=a(b a)$ we already handled b numerical. For positive-height b use induction on the sum of heights. The product $b a$ is numerical, and a preserves numerals. Further copies preserve the conclusion. Thus $W_n(T U)$ is numerical after just the first action of $T W_{n-1}$, since $U(W_{n-1} U)$ is data and $n-1>0$. All remaining actions and the final M and $T M$ calls preserve numericality.

Every datum is nondecreasing in the weaker sense of returning at least t on $C_t$, $t\ge n$. For a numeral this is exponentiation. If $a=C_v$, $(T a)C_t$ has index $(v^t)^v\ge2t$. If $a=(T b)^{[r]}$, then

$$ (T a)C_t=a(a^{[t]}),\qquad (T b)(a^{[t]})=b(a^{[t]} b). $$

The innermost $a b$ is numerical of index at least n. Thus before even completing the first of r actions we have already applied a another $t-1$ times to a numeral. Inductively each application of a at least doubles, and b and the remaining $T b$ calls do not decrease the index. This proves doubling for the new positive level, since $2^{t-1}n\ge2t$.

Now $W_i$ on indices at least n majorizes $F_i$ for every $i\ge1$. At one use doubling. If $a=W_i$, the first action of $T a$ on $C_t$ gives an index $u\ge F_i^{[t-1]}(n)\ge2t+1$. The second gives at least $F_i^{[u-1]}(n)\ge F_i^{[t]}(t)$ by spending t initial doublings. There are always at least n copies in $W_{i+1}$. Thus the remaining copies after the first numerical result of $W_n(T U)$ already exceed $F_n(n)$ strictly.

For the upper side, F on data adds exactly one height and applying two data never raises the maximum height. In the displayed derivation the two extra U calls each add n. All heights are below $4n+5$. The number of top-level data applications, counting the q final repeats and expanding the U calls, is at most $q+10n+20$. By the budget below each application fits under $F_{c(4n+6)^2}$ for fixed c at a running size at least n. A fixed number of extra successors covers that entire primitive recursive operation count. The resulting row index is eventually below $F_\omega(n)$, proving the upper bound also for earlier hits by monotonicity of the majorant.

### Other self-applications

**13250789.** $F a=M a M(R a)$. Again return $F F$. Use [appender data](287-append.md) consisting of positive numerals and nonempty lists $[u_1,\ldots,u_k]=\lambda b.b\,u_1\cdots u_k$ over earlier data. They are closed under application, so F preserves them. Write $W=F^{[n]}M$. Then $F F=W(R F)$. If W is numerical the result appends copies of F and misses. If W is a list we obtain $u_1 F\,u_2\cdots u_k$. A list $u_1$ supplies data directly to F. A numerical $u_1$ gives a power of F, again acting on data if there is another argument. Left unapplied, the power has a single leading binder before a variable head, as seen by expanding $F z=z^{[n]}M(R z)$ on fresh z.

**13258205.** Let $F a=M(a M(K a))$, $X_j=F^{[j]}$. The body is $X_n X_n$. For positive numerals N the orbit visits
$$N\to K N\to K^2 N\to M N.$$
These are F updates. For $n\equiv1,2\bmod3$, $X_n M$ is therefore $K N$ or $K^2 N$ for some N. Thus $F X_n$ gives $M N$ or $K N$ respectively. The remaining $n-1$ moves are primitive recursive in n.

For $3\mid n$ use the [three-cycle argument](224-relay.md#a-three-cycle-with-an-exact-domain). For any positive multiple j of three, $X_j M$ is numerical, so $F X_j=K X_j$. Since $F(K^2 X_j)=X_{nj}$ the next return is
$$ F^{[2]} X_j=M(X_j(K^2 X_j))=M(F^{[j-1]}X_{nj}). $$
When given any operand this forces the new second iterate with an operand. Indeed positive M demands the repeated operation with an argument, and every $(F z)u$ demands $z M$. Thus finite head cost would strictly decrease indefinitely. This rules out a numeral for $X_n X_n$ since one operand always exposes a lambda on a numeral.

### Paying for finite calculations

In the marked and appender data arguments, store all counters in unary. At maximum height d ordinary product uses at most a quadratic number of induction stages in d. Each stage adds a bounded number of counted loops over earlier products, with elementary overhead. For the marked rule see the [two inductions](170-blocks.md), and for lists the [scan argument](600-wide.md#saturating-a-recursive-call). For the tower in 13248630 there are two batches per height, first the lower operands and then the top operands. A fixed number of successor rows pays for each stage. Indeed a loop with count and inputs bounded by x over a majorant g costs at most $g^{[x]}(x)$. With x covering d, $F_\omega(x)$ eventually exceeds the quadratic row index, hence $F_\omega^{[2]}(x)$ covers an application. A fixed number of extra loops pays for the repeated calls of F and U above, the successive squares in 13772648 and any numerical readout, giving $F_{\omega+c}$ for fixed c, eventually below L. For 13772648 one can read out with M probes as in note 170. For 13248630 one M probe gives a numeral. At every such probe a hypothetical positive numerical hit k becomes $n^k\ge k$. All pure input clocks have primitive recursive indices.

## Five probes

Start from $X_0=M$. The first four programs give $X_n Z$.

* **15839225**, $X_{i+1}b=X_i(b b) X_i$. The answer reduces to $X_{n-1} M X_{n-1}$, since $Z Z=M$. The eraser has disappeared. Now [the left order](299-neighbours.md#the-outside-orders) gives a nonerasing loop inside $X_{n-1} M$ from $n\ge4$.
* **15839236**, $X_{i+1}b=X_i b b X_i$. Here $X_1 Z=M Z Z M=M$. Inductively $X_{i+1}Z=M Z X_i=M$.
* **15839270**, $X_{i+1}b=X_i(b X_i)b$. This is a [right-rank constructor](51-depth.md#changing-one-application-changes-the-induction). Hence $X_i M$ is numerical. So $X_{i+1}Z=X_i M Z=Z$.
* **15839306**, $X_{i+1}=X_i T$ for $T b c=c(K b)$. The second state is $T^{[n]}T$, of the form $R v$. Each further step takes $R v$ to $R(K^2 v)$. The last operand Z yields M.

**16287438** gives $X_n I$ for $X_{i+1}b=b X_i\Delta$. We obtain $X_{n-1}\Delta=X_{n-2} X_{n-2}\Delta$. Expanding the diagonal appends two duplicators per level, forcing the weak-head loop $\Delta\Delta$ as in [595](595-iterate.md#why-the-tree-stops-at-two). This still holds with an independent pure numerical seed and a product of pure clocks.

## Other calls and three short strip transfers

**13761271** gives $H H H$ with $H a b=a M b b$. For $X_i=H^{[i]}H$, we have $H H H=Q H H H=X_q H=X_{q-1} M H H$. Now $X_i M$ is numerical at positive i, starting at $H M M M$ and appending two M's each step. The result is another positive $X_j$, which has one leading binder and a variable head since $X_j b=X_{j-1} M b b$ and $j\ge2$.

**14238212** gives $H H(H M)$ with $H a=M(R a)$. Write $X_i=H^{[i]}H$. Since $H a b=b[a]_n$ the answer starts as $(H M)[H]_n$. The first H produces $H[M]_n=(H M)[M]_{n-1}$, a numeral after the first M has entered the appender. The next two copies of H give $X_p$ for positive p. A fourth forces $X_p H$.
At one $X_1 H=H[H]_n$ reproduces $X_1 H$ as a prefix. At $p>1$ we get $X_p H=H[X_{p-1}]_n$, which contains $X_p X_{p-1}$. This contains $X_{p-1} X_{p-1}$ by the same appender law. Each positive diagonal contains the preceding one, with $X_1 X_1=X_1[H]_n$ exposing $X_1 H$. This infinite subreduction is nonerasing.

**14539255** iterates $a\mapsto a Z a$ from $K R$. Use the class consisting of R, $K R$ and nonempty appenders of members. It is closed under application. Indeed, R builds a singleton, $K R$ returns R, and an appender supplies its children to the operand. The last scan terminates by induction on the sum of expanded sizes because no variable in these expressions is used twice. More explicitly give R weight two, $K R$ weight three and an appender weight one plus its children's sum. Each application returns weight at most the sum, so every child call has a smaller pair sum.

For an appender $a=[u_1,\ldots,u_k]$, the update gives $M u_2\cdots u_k a$. A positive power of $K R$ stays constant. A power of an appender repeats its list, and a power of R adds singleton wrappers when given the next operand. This leaves a member of the class. The only possible unapplied power is $M a$ when $k=1$, again an appender. From $K R$ we get a singleton. From R we leave the class via $R Z$, then the appender of n copies of Z. On an appender a of h copies of Z the update gives $M[Z]_{h-1}a$, thus M if h is even and an appender of $nh$ copies of Z otherwise. M itself is fixed. These classes contain no numeral except M.

**15245527** supplies n operands K to M, then M and $\Delta$. From the second step $K^{[n]} K$ the next $n-2$ moves peel wrappers. The last two operands leave K, a miss.

Finally use $T a b=b M a$ and $W_i=T^{[i]} T$. The [strip theorem](303-odd.md#7-exact-answers-and-larger-families) and [pair lemma](512-strip.md#a-pair-lemma-for-both-parities) give the following three variants and the outer power.

* **11750851** returns $M(\Delta^{[n]}T)$. The inner operator diverges before weak head. Iterating it under a fresh lambda cannot yield a numeral.
* **14161895** squares T a total of $n^2$ times. The third square already diverges before weak head.
* **14158502** iterates $a\mapsto a(a a)$ from T. The first step gives $W_2$. The next forces the divergent diagonal $W_2 W_2$ through a strict appender. Later steps demand their operator.
* **15746953** supplies n copies of T to Z. The first gives M and three more suffice to force the strip loop.

## Checks and boundaries

Run **python3 -B demand608.py** to compare syntax against the original 37-bit ranks and [queue](../results/round606/open37.csv). Run **python3 -B -m unittest test_demand608** for controls on generalized syntax, small reductions and gap arithmetic. Only the families recognized by the function **family** admit substitutions in this checker. The other rules require exact syntax. The growth proofs and arbitrary-height inductions are handwritten. This analysis uses no timeout as a verdict, gives no exact first common cutoff and has no Lean verification.
