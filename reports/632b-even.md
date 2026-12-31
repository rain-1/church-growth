# 632b. Paying for the next operator with two levels per call

~~~text
37.17237989  0001011000011000000101100110111011010
             λm.m (λx.x (λb c.c (c x) b)) m
~~~

Use full normal-order β reduction including under binders without η. Only a literal Church numeral up to renaming earns an index. We study one family of subterms of the third update, with **even** input $M=C_n$, $n\ge2$. As in [632](632-mixed.md), put

$$
D_x b c=c(c x)b,\quad A=D_M,\quad U=[A]_n,\quad B=D_U,\quad
W_j=B^{[j]}M,\quad Q(y)=y(y M),\quad R(y)=y(y U).
$$

Brackets on the exponent mean iteration, and $[f]_r=\lambda z.f^{[r]}z$.

**Theorem.** Every $W_j^{[d]} M$ normalizes, for $1\le j\le4$ and every finite d. More generally we give a sufficient condition for advancing through arbitrarily many levels. The important quantity is the **shape** of $Q(W_j)$, even when its size is inaccessible.

## One obligation per level

Call a datum ordinary at level k if it is one of the following.

* A numeral N with even index at least n.
* $W_i$ for $1\le i\le k$, or $A^{[h]} W_i$ with $h\ge1$ and $0\le i\le k$.
* A waiting power of one of these operators, with even count at least n. A superscript $+$ means any such power.

Write $\mathcal D_k$ for this set. The bases $W_i$ are fixed. In particular $W_0=M$. Unlike the larger alphabet of 632, these sets omit $P=[A]_q$ and the entire family $V_i=A^{[i]}U$. Every ordinary datum normalizes in isolation. Expanding A or B applied to a normalizable parent leaves a variable at the head. This remains true when the tower acts repeatedly on a fresh variable. All arithmetic on counts below preserves the strengthened lower bound n.

Suppose we know, for $1\le i\le k$,

$$ R(W_i)\ \longrightarrow_\beta^*\ \text{a member of }\mathcal D_{i-1}. \tag{1}$$

Then $\mathcal D_k$ is closed under application up to β reduction. Moreover **$W_{k+1}$ maps $\mathcal D_k$ into itself**, without needing (1) at $k+1$.

Here is the proof. Order the bare heights as

$$N < Y_1 < Y_2 < \cdots < W_1 < A W_1 < A^{[2]} W_1 < \cdots < W_2 < \cdots,\qquad Y_i=A^{[i]}M.$$

A power has its base height. Induct on the highest height, requiring a strict drop from the maximum in any product whose left factor is nonnumerical. Numerals use ordinary arithmetic. At a positive A level use $(A a)y=Q(y)a$, and at a B level use $W_i y=R(y)W_{i-1}$. On $C_t$ use the direct rules

$$ (A a) C_t=[a]_{n^{t^2}},\qquad W_i C_t=A^{[nt^2]} W_{i-1}. $$

For a new highest operator on lower inputs, both calls in Q are lower. For R the input y is nonnumerical and below a W level. If y is $A b$ its first call on U gives $Y_{2n}b$, still below that W level. Further copies are ordinary products. If y is a W level or its power, start with the first two copies on U by (1), then use ordinary products. These arguments also prove that R on every positive datum of $\mathcal D_k$ returns to $\mathcal D_k$.

To handle a top-height input y, first finish the top operator on lower arguments as above. Now $Q(y)$ is obtained by top calls from M. In a B row the top is at least $W_1$, so for an A tower at the top, $Y_{2n}b$ uses lower operands. For a W at the top start from (1). In each case the final parent is lower too. Remaining copies in a power therefore work on lower data. This proves closure. The same calculation for $W_{k+1}$ only needs R on old data, and its numerical rule also stays in the old set.

## When a power automatically discharges the obligation

Fix $k\ge1$ satisfying (1) through k. Suppose $Q(W_k)$ reduces to N or to a waiting power of a positive-height operator in $\mathcal D_k$. **Then (1) holds at $k+1$.** Below, positive refers to height, so numerals are excluded.

To see why, put $V_j=A^{[j]}U$ and let $O_j$ mean $V_j$ or $V_j^+$ for odd $j\ge1$. The [pair lemma](632-mixed.md#the-pair-lemma-that-makes-the-search-work) gives

| Argument | Q | R |
|---|---|---|
| $O_1$ | $Y_{2n-1}^+$ | P |
| $O_j$ for odd $j\ge3$ | $V_{j-1}^+$ | $V_{j-1}^+$ |

For the R column, $V_1$ alternates from U between $Y_{2n-1}^+$ and P. For $j\ge3$, $V_j U=Y_{2n} V_{j-1}=Y_{2n-1}^+$ since $Q(V_{j-1})$ is numerical. The next call gives $V_{j-1}^+$, fixed as a class by the same Q formula on $V_{j-1}^+$. The argument uses an even number of copies for both bare and powered inputs.

**Descent lemma.** Any positive ordinary operator acting on $O_j$ gives either ordinary data or some $O_b$ with $b\le j-2$. In particular n copies suffice to absorb $O_{2n-1}$.

Prove this simultaneously with an auxiliary claim for each even $E\ge2$. All $V_e$ with positive even $e\le E$ send ordinary data and all $O_d$ for odd $d<E$ to ordinary data or some $O_b$ with $b<E$. Prove the two claims successively at each E, using the previous square of cases through $E-2$.

1. For the descent claim at $j<E$, use the Q or R column according to the operator. At one the Q column is ordinary, and P in the R column acts on exactly $W_{i-1}$, building an ordinary tower. Above one the auxiliary claim through $j-1$ applies to all the copies of $V_{j-1}$ on the ordinary parent. A powered left operator repeats the descent until it has ordinary data or exhausts its copies.
2. On ordinary y, $V_e y=Q(y)V_{e-1}$. The first factor is ordinary. A numeral makes a power of $V_{e-1}$, and a positive operator uses step 1.
3. On $O_1$ the first factor is a power of $Y_{2n-1}$ and step 1 applies again. On $O_d$ for $d\ge3$ the call becomes $V_{d-1}^{[p]} V_{e-1}$. If $e<E$, every call is covered by the smaller square. If $e=E$, expand the first call once more. It gives $V_{E-2}^{[q]} V_{d-2}$, entirely in the smaller square. All remaining copies of $V_{d-1}$ now work there too.

This proves both claims including the initial square $E=2$, where only $O_1$ occurs. In particular the bound on the height after a power does not depend on assuming that its exponent is larger than some unmeasured countdown.

Now
$$W_{k+1} U=V_{2n} W_k=Q(W_k)V_{2n-1}.$$
If the first factor is a waiting power, at least n positive calls are available. The descent lemma gives ordinary data, so a second $W_{k+1}$ stays ordinary. If the first factor is numerical, the result is $V_{2n-1}^+$. Applying $W_{k+1}$ gives $V_{2n-2}^{[p]} W_k$. Its first copy gives $V_{2n-3}^+$ by the same numerical hypothesis. The next gives N. Indeed the propagation proof of the V pair lemma shows that every even V alternates between arbitrary N and powers of its own parent. The remaining even count therefore preserves N. This proves (1).

## Starting the induction

First $W_1 U=V_{2n} M=V_{2n-1}^+$. Thus $R(W_1)=V_{2n-2}^{[p]}M$ is numerical. This starts (1).

Next $W_1 M=Y_{n^3}$. For even i at least two,

$$ Y_i U=Y_{2n}Y_{i-1}=Y_{2n-1}^+,\qquad R(Y_i)=Y_{i-1}^+. $$

Both equalities use the odd Y pair law. Hence $W_1 Y_i=Y_{i-1}^{[p]}M$ is numerical since p is even. This proves $Q(W_1)$ numerical and therefore (1) through two. Closure at two proves the theorem for $W_3$.

## The bare case buys one more level

What if $Q(W_2)$ is neither numerical nor a power? Put $L_i=A^{[i]}W_1$. Then

$$Q(W_2)= W_2 L_{n^3} = R(L_{n^3}) W_1 .$$

This last expression is an ordinary product **already at level one**. Every product there returns N, a waiting power, or a bare $Y_h$ of positive even height. Indeed in the closure induction the only direct rule creating a bare answer is $W_1 C_t=Y_{nt^2}$. The other direct rules give numerals or powers, and every remaining return is the answer to another ordinary product. In particular even the exceptional calculation of R is used only as an operand of the final product.

The numerical and powered cases are settled above. In the bare case,

$$ W_3 U=Y_h V_{2n-1}=V_{2n-2}^{[p]} Y_{h-1}. $$

The odd Y law gives $Q(Y_{h-1})$ numerical. So the first copy gives $V_{2n-3}^+$, the second gives N, and every further pair preserves N. Thus $W_3 U$ is numerical, and $W_3$ on that numeral stays in $\mathcal D_2$. This proves (1) through three, hence closure of $\mathcal D_3$ and all the asserted iterates of $W_4$.

**Open step.** For $Q(W_3)$ the same argument allows one additional bare answer, $L_h$ of even height $h\ge n^3$. It would suffice to show that $V_{2n-2}^{[p]} L_{h-1}$ returns to ordinary data in the needed cases. A bare operator could provide just one descent when n were needed. The result gives no decision for the entire 37-bit program or its growth relative to Cascade.

~~~sh
python3 -B mixed632.py
python3 -B -m unittest test_mixed632
~~~

The [tests](../test_mixed632.py) check open β identities and the two-level decrease used in the auxiliary induction. The unbounded proof above is handwritten.
