# 628. Cascade beats Clock at 37 bits

**Follow-up.** [The exact depth](628b-depth.md) places the record strictly between consecutive iterates of $F_{\omega^2+\omega+1}$ and orders three longer relatives.

~~~text
37.17237920   0001011000011000000101100110110111010
              λm.m (λx.x (λb c.c (c b) x)) m
~~~

Give the program $M=C_s=\lambda f x.f^{[s]}x$ at no cost. Brackets mean iteration and $[f]_r=\lambda x.f^{[r]}x$. Use full normal-order β reduction including under binders without η, scoring only a literal numeral up to renaming. The record through cutoff N is the largest index earned on inputs from zero through N, starting at $-1$.

**Theorem.** From $s\ge8$, odd inputs have no full normal form. All even inputs normalize, scoring exactly at multiples of four. With $T=F_{\omega^2+\omega}$ in [our convention](167-landmarks.md), one four-step round on an even seed s returns a new even numeral of index

$$ b(s)\ \ge\ T^{[\lfloor s^2/4\rfloor]}(s). $$

In particular the record eventually beats [Clock](490-raised.md) at the same cutoff. Clock has about $s^s/3$ calls of T. Here the number of calls in the **second** round already exceeds that entire budget. No claim of optimality is intended.

## The small recurrence that does the work

Put $D_x b c=c(c b)x$. One update replaces x by $x D_x$. Write

$$ A=D_M,\quad U=[A]_s,\quad B=D_U,\quad E_i=A^{[i]}B,\quad E=E_s,\quad C=D_E. $$

The first two states from M are U and E. The third is

$$ E C=C(C E_{s-1}) M=(C E_{s-1})^{[s^2]}E.$$

In particular the third state contains $E E_{s-1}$ inside a reduct. Here are the three identities used throughout, for $S_i(x)=A^{[i]}x$, $N_t=C_t$, $P_p=[A]_p$ and positive i.

$$
\begin{aligned}
S_i(x)N_t &= S_{i-1}(x)^{[t^2]} M,&
(B x)N_t &=x^{[t^2]}U,\\
S_i(x) P_p &= S_{2p+i-1}(x)M,&
(B x)P_p &= S_{2p+2s-1}(x)M,\\
E_i E_j &= E_j(E_j E_{i-1})M.&
\end{aligned}
$$

In the second line $P_p(P_p x)=S_{2p}(x)$. The last identity peels a diagonal to its first pair $E_1 B$. The source of all the extra growth is this first pair:

$$ E_1 B=B(B B) M=(B B)^{[s^2]}U. $$

## Odd seeds

Take $W_j=B^{[j]}M$ with $W_0=M$. Write $x\leadsto y$ if a reduct of x contains y. Every binder occurs, so an infinite β reduction anywhere in a term excludes full normalization by [nonerasure](224-relay.md#why-an-eager-execution-can-refute-full-normalization). The identity for $E_i E_j$ gives

$$E E_{s-1}\leadsto E_{s-1} E_{s-1}\leadsto E_{s-1} E_{s-2}\leadsto\cdots\leadsto E_1 B.$$

The first $B B$ on U gives $E_{4s-1} M$. Repeatedly descending $S_i(x) M$ reaches $E_1 M=W_{s^2}$. To get a call on this tower we keep **one more copy** at level two. In $E_2 M=E_1^{[s^2]}M$ the second copy gives $E_1 W_{s^2}=W_{s^2}(W_{s^2} B)M$, containing $W_{s^2}B=W_{s^2+1}U=S_{4s-1}(W_{s^2})M$.

Thus we reach $W_{s^2}M$. For $j\ge3$,

$$ W_j M=W_{j-1}^{[s^2]}U\leadsto W_{j-1}U=S_{4s-1}(W_{j-2})M.$$

Descend from the odd height $s^2$ to 3, obtaining $S_{4s-1}(W_1)M$. At the bottom $W_1$ interchanges numerals N and powers P. Indeed $W_1 N_t=M^{[t^2]}U$ is a power and $W_1 P_p=S_{2p+2s-1}(M)M$ a numeral, since every $S_i(M)$ preserves numerals by the first line above.

Therefore $S_1(W_1)M=W_1^{[s^2]}M$ is a power $P_p$ with $p\ge s$. The second copy inside $S_2(W_1)M$ gives

$$ S_1(W_1)P_p=S_{2p}(W_1)M\leadsto S_2(W_1)M.$$

Every return spends a contraction. This excludes a full normal form already at step three. Further updates contain the previous state. We need no assertion about weak heads.

## Even seeds. Two towers based on M

For the rest of the proof let s be even. A numerical index t and a power count p are positive powers of s, hence at least s. This invariant follows from $C_a C_b=C_{b^a}$, multiplication of power counts, and $M P_p=P_{sp}$. We check the few other count constructions explicitly. A subscript on N or P can change at every occurrence. Keep the **weight** t for $N_t$ and p for $P_p$.

Put $Y_i=S_i(M)$ and $V_i=S_i(U)$. Use Y and V alone for levels of index at least s. Their weights are their indices. In the following tables a claim of preservation means that the output weight is at least the input weight. Set $r=s^2$.

### Ordinary heights

Each $Y_i N_t$ gives N of weight at least $\max(i,t^2)$. At zero the new index is $t^s$. At each next height the preceding map runs $t^2$ times on s. In particular $Y_i P_p=Y_{2p+i-1} M$ for $i>0$ preserves weight. At level zero $M P_p$ is another power.

For V the first three facts are

$$ V_1 N_t=Y_{s t^2},\qquad V_1 Y_h=Y_h(Y_h U)M,\qquad V_i P_p=V_{2p+i-1}M\quad(i>0).$$

The middle result is numerical of weight at least h when $h>0$. Thus $V_2 N_t=V_1^{[t^2]}M$ is numerical, the calls alternating Y and N. Each pair at least squares the index. It follows that for $i\ge2$ the call $V_i N_t$ is numerical of weight at least $\max(i,t^2)$, by the same height argument. Therefore $V_i P_p$ is numerical of weight at least $\max(i,p)$ even at $i=1$.

### The W tower

Every $W_j$ for $j>0$ interchanges N and P. Write its laws as

$$ W_j N_t=P_{p_j(t)},\qquad W_j P_p=N_{d_j(p)}.$$

Both output weights dominate the input. At one $p_1(t)=s^{t^2+1}$ and $d_1(p)$ is the index of $Y_{2p+2s-1}M$. At each new j use

$$W_{j+1} N_t=W_j^{[t^2]}U,\qquad W_{j+1} P_p=S_{2p+2s-1}(W_j)M.$$

The first calculation uses an even number of swaps. For the second, every $S_i(W_j)$ at $i>0$ preserves numerals since the first positive level does an even number of swaps on M. The quantitative bounds below justify the weight assertion including when we start again at M or U.

### How many ordinals does W buy?

Let $Jg(x)=g^{[x]}(x)$ and $P^*_k=F_{\omega\cdot k}$, $Q=F_{\omega^2}$. Then $P^*_{k+1}(x)=(J^{[x]}P^*_k)(x)$, $Q(x)=P^*_x(x)$, $T(x)=(J^{[x]}Q)(x)$. All rows here increase in x and in their finite indices. Use lower bounds only on the allowed arguments, which stay in the numerical or power classes on every iteration. The comparison functions themselves are increasing on all integers above s.

Two elementary observations justify the diagonal estimates. If a positive map g on one of our index classes satisfies $g(t)\ge t^2$ and $g(t)\ge f(t)$ for an increasing comparison function f, then iterating g at least $t^2/2$ times from s reaches at least $Jf(t)$ and at least $t^2$. The first $t^2/2-t$ steps suffice to reach t. Also if $g_{i+1}(t)=g_i^{[t^2]}(s)$ and $g_0$ dominates f and squaring, then $g_i$ dominates $J^{[i]}f$. At input s, $g_{2t}(s)$ dominates $J^{[t]}f(t)$: each of the last t levels, evaluated at s, has at least two iterations of the preceding level, and the first raises the starting argument by at least one. More explicitly
$$ g_{i+1}(s)\ge g_i(g_i(s)),\qquad g_i(s)\ge s+i .$$
Already $g_{t+1}(s)\ge g_t(g_t(s))\ge (J^{[t]}f)(t)$.

Both $p_j,d_j$ for $j\ge1$ dominate squaring. For the ordinal estimates we need a **one-level offset** between the two kinds of call.

$$ d_j(t)\ge P^*_j(t),\qquad p_j(t)\ge P^*_{j-1}(t).$$

The first level follows from its formulas. In particular $d_1$ already dominates $P^*_1$ by the Y ladder starting at $g_0(t)=t^s\ge P^*_0(t)$. For the induction put $h_i(t)$ equal to the numerical index of $S_i(W_j)N_t$ at positive i. Then

$$
\begin{aligned}
h_1(t)&=(d_j\circ p_j)^{[t^2/2]}(s),&
h_{i+1}(t)&=h_i^{[t^2]}(s),\\
d_{j+1}(p)&=h_{2p+2s-1}(s),&
p_{j+1}(t)&=(p_j\circ d_j)^{[t^2/2]}(s).
\end{aligned}
$$

Both compositions in these formulas dominate $P^*_j$ and squaring because each pair includes $d_j$ and neither step decreases weight. Our iteration estimate carries those bounds to $h_1$ and $p_{j+1}$, and the height estimate gives $d_{j+1}(p)\ge (J^{[p]}P^*_j)(p)=P^*_{j+1}(p)$. This closes the induction. In particular for $j\ge t^2$ both $d_j(s)$ and $p_j(s)$ are at least $Q(t)$, by taking a diagonal from the preceding row at s. We give the precise argument for this last change of input next.

In fact $P^*_{t+1}(s)\ge P^*_t(P^*_t(s))\ge P^*_t(t)$ since $P^*_i(s)\ge s+i$. Here $t^2-1\ge t+1$. The same observation shows $p_j(s),d_j(s)\ge j$ at every j.

## A third tower, this time based on U

Write $Z_j=B^{[j]}U$. We need the following laws for $j\ge2$:

| | $Z_j N_t$ | $Z_j P_p$ |
|---|---|---|
| $3\nmid s$ | N | N |
| $3\mid s$ | P | N |

Each answer has weight at least j and at least the input weight. In the N column it is at least $t^2$. The proof will in fact give a surplus of one over j.

At level one we have a three-cycle. Specifically

$$ Z_1 N_t=V_{s t^2},\qquad Z_1 V_i=V_i(V_i U)U=P,\qquad
 Z_1 P_p=V_{2p+2s-1} M=N.$$

Here and below V in such a cycle has index at least s. The second answer has weight at least i, and the third at least p, by the V bounds. For $Z_2 N_t=Z_1^{[t^2]}U$, the square count is one modulo three when $3\nmid s$ and zero otherwise. This gives the table. The first call from U reaches N, each subsequent triple at least doubles the weight, and the final incomplete triple preserves it. This exceeds $t^2$ for $t\ge8$.

For $Z_2 P_p=S_{2p+2s-1}(Z_1) M$ we need two levels. $S_1(Z_1)N_t=Z_1^{[t^2]}M$ is V in the first case and N in the second, again of weight at least $t^2$. If the result is V then

$$ S_1(Z_1)V_i=V_i(V_i Z_1)M,\qquad
V_i Z_1=Z_1(Z_1 V_{i-1}) M=N.$$

Here $i\ge s^3$ so $i-1\ge s$. This returns a numeral of weight at least $i-1$, which is enough since the previous call on $N_t$ produced V of index at least $s t^2$. Thus $S_2(Z_1)$ preserves numerals and at least squares their indices. Every higher level does the same. In particular $Z_2 P_p$ is N with weight at least p.

Now let $j\ge2$. The two recurrences are

$$Z_{j+1} N_t=Z_j^{[t^2]} U,\qquad Z_{j+1}P_p=S_{2p+2s-1}(Z_j)M.$$

The first call on U yields N. Thereafter we either stay numerical or alternate, giving the asserted classes. From the second call onward at least every other step squares. The second recurrence uses an even number of calls on M at its first positive level, giving N, and every higher level stays numerical. For explicit weights, in the first recurrence the first call reaches at least j, and at least $\lfloor(t^2-1)/2\rfloor$ further steps square. In the second the first positive level on any $N_t$ reaches at least $j+1$ and $t^2$ using $t^2$ calls. Each further height preserves these inequalities and adds at least one to the minimum weight. This proves the claimed lower bounds.

## The E ladder

An E level on a numeral performs $t^2$ previous calls from M. The first level has a three-cycle on N, W and Y. Here W stands for $W_j$ at $j\ge s$, and Y for $Y_h$ at $h\ge s$.

$$
\begin{aligned}
E_1 N_t&=W_{t^2},\\
E_1 W_j&=W_j(W_j B) M=Y_{p_j(d_{j+1}(s))},\\
E_1 Y_h&=Y_h(Y_h B) M=N .
\end{aligned}
$$

Indeed $W_j B=W_{j+1}U$. Also $Y_h B=(B Y_{h-1})^{[s^2]}U$ is numerical. The first $B Y_{h-1}$ on U gives $Y_{4s+h-2} M$, and on $N_t$ it iterates $Y_{h-1}$ from U, again reaching a numeral. The W formula works even for $j=1$ with $W_1$ as argument of $E_1$. Each triple from $N_t$ reaches at least $Q(t)$ by the W bound.

If $3\mid s$, $E_2 N_t$ is numerical after $t^2/3$ triples. Otherwise $E_2 N_t$ is a W level of index at least $t^2$ by the same reasoning. In the latter case we need a second call. For $j\ge s$,

$$ E_2 W_j=W_j(W_j E_1)M,\qquad W_j E_1=E_1(E_1 W_{j-1})U=P.$$

The second equality uses the Y output of $E_1 W_{j-1}$ followed by the Y column above. Thus $E_2 W_j=N$ of weight at least $P^*_j(s)$, because the actual argument p to $d_j$ is at least s. In particular $E_2^{[2]}N_t$ is numerical with weight at least $Q(t)$ in both cases. In the divisible case the $t^2/3$ triples from s already suffice to reach t and run one more Q.

It follows that $E_i N_t=N_{e_i(t)}$ for $i\ge3$ with

$$ e_3(t)\ge Q(t),\qquad e_{i+1}(t)=e_i^{[t^2]}(s). $$

The base uses $t^2/2$ pairs from s. Thus $e_i(t)\ge (J^{[i-3]}Q)(t)$ and $e_i(t)\ge t^2$. In particular

$$ E_i P_p=E_{2p+i-1} M\quad(i\ge1) $$

is numerical, of index at least $T(p)$ by the same diagonal estimate as for W. The height $2p+i-1$ is at least $p+4$.

## Multiplying the T budget inside one round

Write $D=B B$. Then $D P_p=E_{2p+2s-1} M$ is numerical, of index **at least $T(p)$**. From a numeral we return to another power after either two or three calls:

$$ D N_t=Z_{t^2},\qquad D Z_j=Z_j(Z_j B)U,\qquad Z_j B=Z_{j+1} U=N.$$

Here $j=t^2$ and the inner numeral has weight at least j. When $3\nmid s$ the next call $Z_j N$ gives N and the final U yields P. When $3\mid s$ the same call gives P and the final U yields $V_p$. Each conversion preserves weight, since $N_t U=P_{st}$ and $P_p U=V_p$.

In the latter case

$$ D V_i=V_i(V_i B) U=P,\qquad V_i B=(B V_{i-1})^{[s^2]}U=N . $$

Indeed $B V_{i-1}$ takes U to $V_{4s+i-2} M$ and takes $N_t$ to $V_{i-1}^{[t^2]}U$, both numerical for the indices used. Thus $V_i(V_i B)$ has weight at least i, giving the required P.

So D from U follows a cycle of length three or four, paying for a T step in the very first call of each cycle and preserving weight in the others. Therefore $E_1 B=D^{[s^2]}U$ gives N if $3\nmid s$ and P if $3\mid s$, with weight at least $T^{[\lfloor s^2/4\rfloor]}(s)$.

### No loss on the way out

Starting with $E_1 B$, compute $E_1 E_1,E_2 E_1,E_2 E_2,E_3 E_2,\ldots,E_s E_{s-1}$ in order. Each step takes the current result x to $E_j x M$ for some $j\ge1$. At levels one and two, $E_j x$ for x numerical or a power gives N or W. Both preserve weight in these cases, and supplying M produces N or P with no loss. From level three the output is always numerical. Put $v$ for the index of $E_s E_{s-1}$.

Finally for a fixed parameter x put $H_x z=z(z E_{s-1})x$. We have

$$ E D_x=H_x^{[s^2]} x,\qquad H_E E=E(E E_{s-1})E=[E]_{e_s(v)}.$$

For $l\ge1$, the call $[E]_l E_{s-1}$ gives a numeral by the initial pair followed by $l-1$ applications of $e_s$. Then $[E]_l([E]_l E_{s-1})$ has numerical index at least l and at least v by the growth bound on $e_s$. Thus $H_E$ preserves powers of E without loss, and so does $H_x$ for x a positive power of E. This determines the third and fourth updates:

$$ X_3=E C=[E]_l,\qquad X_4=[E]_l D_{X_3}=E^{[l-1]}([E]_k) $$

with $k,l\ge v$ since $E D_{X_3}=H_{X_3}^{[s^2]}X_3$. The next E on $[E]_k$ gives $[E]_k([E]_k E_{s-1}) M$, a numeral of index at least v. All remaining calls stay numerical and increase the index. This proves the claimed lower bound for $b(s)$.

There are no intermediate hits. U has normal form with two initial binders and head the second variable with operands. E has one binder with variable head, as do all its positive powers. Normalization of these expressions follows directly on a fresh variable. Each further application of $A$ to a normalizing seed puts it under a variable head, and $B$ has the normalizing parameter U. Repeated E calls on a neutral term leave a neutral term with normalizing children. Therefore every even seed normalizes through the entire update, including its nonnumerical states. The new index is again even and at least s. Reapply the same proof at that seed.

## Comparing the records at the same cutoff

Take a sufficiently large cutoff N and $s=4\lfloor N/4\rfloor$. This input has at least two complete rounds. By the first round, $b(s)>N^N$ since even $T(s)$ eventually exceeds $(s+3)^{s+3}$. Thus $\lfloor b(s)^2/4\rfloor>N^N$ and the second round gives

$$ R_{17237920}(N)\ \ge b(b(s))\ > T^{[N^N]}(N)\ > R_{\rm Clock}(N) . $$

The last step uses [490](490-raised.md), which gives the upper depth $u^u/3$ for Clock with $u=6\lfloor N/6\rfloor$. This is an eventual strict comparison. It gives no first crossover and no upper window of matching precision.

We can also keep all the later rounds. Set $G=JT=F_{\omega^2+\omega+1}$, so $G(x)=T^{[x]}(x)$. For every even $t\ge8$, the inequality $t^2/4>t$ gives $b(t)>G(t)$. At $s=4\lfloor N/4\rfloor$ the first round clears N. There are exactly $\lfloor N/4\rfloor-1$ further rounds, each starting from a larger even seed. Thus eventually

$$ R_{\rm Cascade}(N)>G^{[\lfloor N/4\rfloor-1]}(N). $$

This beats every fixed number of G steps at the same input. [The upper bound](628b-depth.md) shows that the full next diagonal $G^{[N]}(N)$ still wins.

## Scope and reproducibility

The family rule in [updates628.py](../updates628.py) allows a seed supplied by any application tree of the input and an update count equal to the product of any nonempty list of such trees, via nested numeral iteration. Each tree has index at least the input on the tail, preserves parity, and at inputs divisible by four has index divisible by four. Thus all these programs fail at every sufficiently large odd input and beat Clock by using the same successful input dates as above. The primary program has exact score dates on the tail as stated. For the family we only need inclusion of these dates.

Every recognized program has a computable record ceiling. Indeed for any input at least eight, both the seed and the count have the input's parity. On odd inputs the third update prevents normalization. On even inputs every intermediate state normalizes, so the exact tail score is obtained by running normal order on even inputs and skipping odd inputs. Take the maximum of these scores and a constant for the finite prefix below eight. For each fixed program that constant exists, even though this argument does not extract it uniformly. This gives a computable record for each family member and a uniform computable eventual ceiling because the increasing tail records eventually exceed every fixed prefix.

Run **python3 -B updates628.py** and **python3 -B -m unittest test_updates628**. These check source syntax, open β identities, the periodic arithmetic in the tables and the number of copies available for the lower estimates. The inductions and asymptotic comparison are handwritten.
