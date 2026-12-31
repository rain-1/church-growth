# 646. Two exceptional offsets and the second orbit

~~~text
37.17237989  0001011000011000000101100110111011010
             λm.m (λx.x (λb c.c (c x) b)) m
~~~

Give the source $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Use full normal-order β including under binders without η. Only a literal Church numeral up to renaming contributes its index to the running maximum. We study **odd inputs $n\ge 11$**. The first calculation works already for odd $n\ge3$.

**Result.** In an infinite multiplication table for the [third update](632-mixed.md#descent-from-the-actual-source), all but two diagonals in the interior give numerals. Their distances from the main diagonal are themselves enormous numbers computed by the program. The spacing of powers of n prevents the program from hitting either diagonal in two different tests. This gives alternating seeds on **two successive bases**. In between, the second operator repeatedly counts down to a numeral, with increasingly long times between hits. [The next note](646b-loss.md) uses the diagonals to extend the unconditional descent theorem.

## The exact multiplication table

Write $[x]_p=\lambda z.x^{[p]}z$ with brackets for iteration. Put

$$
D_x b c=c(c x)b,\quad A=D_M,\quad U=M A=[A]_n,\quad B=D_U,\quad
W_j=B^{[j]}M,\quad Q(y)=y(y M),\quad R(y)=y(y U).
$$

Thus $(A a)y=Q(y)a$, $W_{j+1}y=R(y)W_j$. We use N for numerals of index a positive power of n, and a superscript $+$ for waiting powers whose counts are positive powers of n. This restriction is preserved. Indeed $C_a C_t=C_{t^a}$, $[C_t]_a=C_{t^a}$, powers flatten by multiplication, $(A a) C_t=[a]_{n^{t^2}}$ and $W_{j+1} C_t=A^{[nt^2]} W_j$. Heights and the number of copies remaining in a loop need not be stored counts. Equal class letters allow different counts.

Put $Y_j=A^{[j]}M$, $H_i=Y_{2i+1}$ and $E_i=Y_{2i}$. In products with a right $E_i$ we also allow its powers. $E_0$ as an output means N. By the [pair lemma](632-mixed.md#the-pair-lemma-that-makes-the-search-work), $H_i$ alternates from N to $E_i^+$ and back. $H_0$ preserves N. For $l>0$, $Q(E_l)$ and $Q(E_l^+)$ are powers of $H_{l-1}$. In particular

$$
H_k E_l=H_{l-1}^{[p]} E_k,\qquad
[H_{l-1}]_p=Q(\text{right operand}).
$$

The $E_k$ on the right of this formula is **bare**. For a bare $E_1$ the count is exactly

$$
b=f^{[2r]}(n),\qquad f(t)=n^{\,n^{t^2}},\qquad r=n^{n^2}.
$$

Indeed $Y_1 C_t=C_{f(t)}$, $E_1 M=[H_0]_r$, and the second call gives $[H_0]_b$. Each additional call on $[H_0]_v$ replaces v by $f^{[2v]}(n)$. Thus on a powered $E_1$ the count is greater than $b+2$.

**Table.** For $k\ge1,\ l\ge2$ the answer is

| Difference | $H_k E_l$ or $H_k E_l^+$ |
|---|---|
| $k-l=b$ | $E_{l-1}^+$ |
| $k-l=-b-1$ | $E_{l-1}^+$ |
| Every other difference | N |

At $k=0$ the output is $E_{l-1}^+$ for $l>0$. At $l=1$ the height index of the answer is $\max(0,k-p)$ by that countdown. The count p here is the **actual** one for the right operand.

### Proof

In any alternating orbit, if the first N is reached at an odd step in an odd power the final answer is N. At an even step the final answer is a parent power. We will use the first three steps only, except for $H_0$.

1. For $-b\le k-l<b$ and positive indices, the answer is N. At one use the countdown. Above one the first step changes $(k,l)$ to $(l-1,k)$ in the same strip with smaller sum. The remaining even count preserves N. This is the [strip of 641](641-survivor.md#a-strip-that-extends-to-arbitrary-heights) using the exact b.
2. $H_1 E_{b+2}$ gives $E_{b+1}^+$. In the power of $H_{b+1}$ the first call on bare $E_1$ gives $E_1^+$, the second on that power gives N. Hence $H_{b+2} E_2$ gives $E_1^+$, since the first $H_1$ gives $E_{b+1}^+$ and the second gives N by the strip.
3. $H_1 E_{b+3}$ gives N. The first three $H_{b+2}$ calls from bare $E_1$ give $E_2^+, E_1^+, N$ by the countdown, step 2 and the longer countdown budget on a power. Applying the first-step change backwards twice repeatedly now proves N on both differences $b+1,-b-2$ throughout $k\ge1,l\ge2$. The alternating sequence starts at $(1,b+3)$, then $(b+3,2)$, then $(2,b+4)$.
4. For $l\ge3$, suppose $H_{b+l-1} E_{l-1}=E_{l-2}^+$. Then $H_{l-1} E_{b+l}$ gives $E_{b+l-1}^+$. The first call of $H_{b+l-1}$ gives the assumed result, the next gives N on difference $b+1$. When $l=3$ this latter call is on powered $E_1$ with left index $b+2$, covered by the longer countdown. Now $H_{b+l} E_l$ gives $E_{l-1}^+$, since the second $H_{l-1}$ call uses the strip at difference $-b$. This proves both exceptional diagonals by induction from step 2.
5. For $j\ge b+3$ we have $H_1 E_j=N$. In the power of $H_{j-1}$ the first three answers are $E_{j-1-b}^+, E_{j-2-b}^+, N$. Use steps 4 and 3, with the powered $E_1$ boundary as in step 3. Propagating these numerical answers backwards by the first-step change covers all wider gaps. This completes the table.

## The first new seed

Use $L_i=A^{[i]} W_1$. We claim that $L_3$ sends $L_2$ and every $L_2^+$ to N. We need some control over the heights generated by $L_2$.

**Weight.** Extend the [additive estimate of 641](641-survivor.md#why-the-powers-are-long-enough) to the products of [637](637-descent.md#keep-the-exceptions-out-of-the-product-results). Give $C_t$ weight $t-1$, $[A]_q$ weight q, each A or B constructor with a parent one plus that parent's weight, and a power of p copies of a positive tower an extra $p-1$. Each completed product has weight at least the sum of its operands' weights. The arithmetic rules above and $[A]_q a=A^{[q]}a$ satisfy this directly. In the two recursive rules the extra M or U pays at least one for the constructor. A powered operator repeatedly adds the bare weight. This is induction on the completed product computation, expanding shortcuts by their defining calls.

For any $H_i$, and also for $V_{2i}=A^{[2i]}U$ at $1\le i<n$, a numerical pair on $C_t$ increases t at least to $g(t)=n^{t^2}$ by the weight of the first power. In fact each pair gives at least $f(f(t))$.

* At $H_0$ this is equality. For $H_i$ at $i>0$ the first answer is $[E_i]_{g(t)}$, so the next call applies a power of $H_{i-1}$ to $E_i$. The first step reaches N by the strip. Its count p is the exponent in $Q([E_i]_{g(t)})$. In $2g(t)$ calls of $E_i$ from M the first power has count r and each next count at least doubles, since it is the index after twice the preceding count of $H_{i-1}$ calls from M. In particular $p\ge2g(t)$.
* The even V proof uses the [same pair and product rules](637-descent.md#a-bounded-multiplication-table-with-an-unbounded-proof) with $V_{2i-1}$ for $E_i$ and $V_{2i-2}$ for $H_{i-1}$ when $i>1$. At $i=1$, $V_1$ alternates between powers of A and $H_{n-1}^+$. The count of the latter after $2g(t)$ calls is at least $2g(t)$. Indeed from $[A]_q$ the next count is the index of $Q(Y_{2q-1})$, at least $2q$ by weight. From $[H_{n-1}]_a$ the next A count is n times the index of $Q([H_{n-1}]_a)$, at least $2a$. The first $H_{n-1}$ on $V_1$ gives N.
* In each case at least $g(t)-1$ further pairs from a numeral remain. Their weaker g bound suffices since $g(t)-1\ge t+4$, $g^{[t]}(n)\ge t$ and $g^{[2]}(u)\ge f(u)$.

The same stronger bound holds for **a pair of $W_1$**. First $W_1 C_t=Y_h$, $h=nt^2$. By [641](641-survivor.md#applying-the-strip), $Y_h U=Y_{h-3}^+$, so $R(Y_h)$ applies $Y_{h-4}$ to $Y_{h-1}$ an odd number p of times. The first step gives N by the strip. Here $p\ge 2(h-4)$ by the weight of $Y_{h-4}^{[2r]} M$ in the second call of $Y_{h-3}$ on the M orbit. Later calls increase this count. Thus there are at least $t+4$ further pairs. Applying the resulting numeral to M only increases the index.

Now $L_1$ takes N to $W_1^+$ and preserves that class by $Q(W_1^+)=N$. The second $L_1$ call from M gives a power of count at least b, by the pair bound on $W_1^{[2r]}M$. Each later count increases. Also $R(L_1)=W_1^+$ by [641](641-survivor.md#both-warnings-have-real-witnesses). Consequently

$$
L_2 L_1^+=W_1^{[p]} L_1=W_1^{[p-1+q]}M=Y_{2J+1},
\qquad p\ge b,\qquad 2J+1=nt^2 .
$$

Here $[W_1]_q=R(L_1)$. The exponent is odd, and $t\ge b$ by weight before the last $W_1$. Conversely $L_2 Y_{2J+1}=L_1^+$ by the odd pair law. Hence $Q(L_2)$ and $Q(L_2^+)$ always have this form. **Every J is greater than $4b+10$, and distinct J values differ by more than $2b+2$**, since $2J+1$ is a power of n.

Write $Q(L_2)=H_G$. Then $L_3$ on either right input gives

$$ H_J L_2=H_G E_J=N . $$

This is exactly where the two exceptional offsets matter. We used the spacing of J and G, without equating counts. By [propagation](632-mixed.md#the-pair-lemma-that-makes-the-search-work) every odd L level from three alternates on N and powers of its parent.

## How long is a lap of the second orbit?

Put $F_k=L_{2k+3}$ and $S_k=L_{2k+2}$. For $k,l\ge0$ with $|k-l|\le2$, $F_k S_l=N$, allowing powers on the right. To see the lower boundary, $F_k S_0=H_J S_k$. For $k\le2$ this reduces by first calls to $H_{J-k} S_0=H_G E_{J-k}=N$, using the table and spacing. Indeed $H_i S_k$ for $k>0$ uses a power of $F_{k-1}$ on $E_i$, whose first step uses a power of $H_{i-1}$ on $S_{k-1}$. At positive l the same first-step change as in the table applies to $(k,l)$ for F and S. Differences $-2,1$ are exchanged and so are $2,-3$. The terminal left index at $l=0$ is at most two.

For $h=nt^2=2k+3$ we have $F_k U=Y_{2n}S_k=F_{k-1}^{[p]}Y_{2n-1}=S_{k-1}^+$, since the first answer is a parent power, then N, and p is odd. Hence $R(F_k)=F_{k-2}^{[q]} S_k=N$ by the preceding calculation. Starting at $C_t$, the $W_2$ orbit is therefore

$$
C_t,\quad L_h,\quad [W_1]_p,\quad E_{(a-1)/2}^+,\quad
E_{(a-3)/2}^+,\ldots,E_1^+,\quad N .
$$

Indeed $R(W_1^+)=Y_a$ with a a power of n and $a\ge n^3$ by the [orbit from U](641-survivor.md#both-warnings-have-real-witnesses). Step n gives $V_1^+$, step $n+1$ a bare $Y_q$ with odd $q\ge n^2$, then N and alternating bare towers and numerals. At step $2p$ we have a bare tower. Now $Y_a W_1=Q(W_1)Y_{a-1}=E_{(a-1)/2}^+$. On $E_l^+$, $R(E_l^+)=H_{l-1}^+$, whose first copy on $W_1$ gives $E_{l-1}^+$, the second N. This proves the countdown. The intervening positive towers or powers have one leading binder with variable head after normalization. The exact numerical return time is **$(a+5)/2$**.

Let $a_1,a_2,\ldots$ be the heights from consecutive laps. By weight the next starting index exceeds $a_i$ after the countdown. The next $L_h$ already has $h>a_i$. The following power $[W_1]_p$ satisfies $p>a_i$ by weight. In the orbit from U the penultimate numeral before step $2p$ has index at least $2p-1$ by weight. Hence $a_{i+1}>a_i$, so $a_{i+1}\ge n a_i$.

## The second new seed

For any positive power p of n, $W_2^{[2p]} M$ is **inside a countdown**. Let i be the first index with $a_i>p$. Then $a_i\ge np$ and $\sum_{j<i} a_j\le np/(n-1)$. All previous laps together take fewer than $2p-2$ steps, since $5(i-1)\le5\sum_{j<i}a_j/n^3$. The answer is $E_{l(p)}^+$ where

$$
2l(p)=\sum_{j\le i}(a_j+5)-4p,\qquad
(1-4/n)a_i \le 2l(p) < 1.2 a_i.
$$

In particular $l(p)\ge4$. For any two such counts the difference of the l values avoids both exceptional offsets, in either order. Within a lap it is twice a difference of powers. In absolute value this is even, and divisible by n, excluding both b and $b+1$. Across laps, twice the absolute difference lies strictly between $0.5a_{\rm larger}$ and $1.2a_{\rm larger}$ for $n\ge11$. This excludes $2b$ and $2b+2$, since b is a power of n.

Put $T_i=A^{[i]}W_2$. We have $Q(W_2)=W_1^+$ by the second step of the orbit. Hence $T_1$ takes N to $W_2^+$, and

$$ T_1 [W_2]_p=E_{l(p)}^+ W_2=H_{l(p)-1}^+ . $$

The first $E_l$ on $W_2$ gives $W_1^+ H_{l-1}=N$ by [641](641-survivor.md#what-the-first-operator-computes) and odd count, since $2l-1\ge7$. Subsequent copies give and preserve $H_{l-1}^+$. On this class $T_1$ gives $W_2^+$ again. Thus $Q(T_1)$ and $Q(T_1^+)$ are of the indicated H form. Acting on either $T_1$ or $T_1^+$, **$T_2$ returns N**. Indeed it applies $H_{l(p)-1}^+$ to $T_1$, with first call $H_{l(r)-1}^+ E_{l(p)-1}$. The table and separation give N on the first inner step. Each remaining even count preserves N.

This is the even alternating seed asked for in [641](641-survivor.md#two-ways-to-discharge-the-tests-after-a-single-step). It applies at **every height over $W_2$**, without a magnitude restriction on the generated bare answer.

## Reproduction and limits

~~~sh
python3 -B offsets646.py
python3 -B -m unittest test_offsets646
~~~

[Code](../offsets646.py) · [Tests](../test_offsets646.py) · [Descent consequence](646b-loss.md)

The tests use small odd parameters in the abstract multiplication laws and independently check the spacing arithmetic. The proofs above are handwritten. This describes internal applications, without determining a third-update numerical return or the comparison against Cascade.
