# 313. The fourth copy does something different

> **Sharper two-copy result.** [Note 314](314-cut.md) narrows the interval to $G_j(2n-1)<p_{j+1}(n)<G_j(2n)$ for $j\ge3$, $n\ge16$ and $G_j=F_{\omega^j\cdot2}$.

Take the [47-bit program](312-double.md) and keep adding copies of g. Does the coefficient keep increasing? There is a change of behaviour at the fourth copy.

Use $M=C_n=\lambda f x.f^{[n]}x$, full β-normalization without η and literal numeral indices. Fix a positive integer c. Define

$$
H_c\,g\,a\,y = y\,\underbrace{g\,\ldots\,g}_{c}\,a\,y,\qquad
P_c=\lambda m.m\,H_c\,m\,m\,m.
$$

Put $X_{0,c}=M$, $X_{i+1,c}=H_c X_{i,c}$ and $p_{i,c}(n)=\operatorname{index}(X_{i,c} M M)$. The program takes $i=n$. Use the [same hierarchy](167-landmarks.md) as before. In each row below fix $j=n-1$ in the reference function for the **whole** calculation, including both calls of a twice-iterated function. Put $L=F_{\omega^j}$, $G=F_{\omega^j\cdot2}$, $K=F_{\omega^j\cdot3}$.

| Copies | Bits | Body of $H_c$ | Strict lower and upper bounds at $n\ge\max(16,c)$ |
|---:|---:|---|---|
| 1 | 41 | $y\,g\,a\,y$ | $L(n),\ L^{[2]}(n)$ |
| 2 | 47 | $y\,g\,g\,a\,y$ | $G(n),\ G(2n+1)$ |
| 3 | 53 | $y\,g\,g\,g\,a\,y$ | $K(n),\ K(3n+1)$ |
| 4 | 59 | $y\,g\,g\,g\,g\,a\,y$ | $K^{[2]}(n),\ K^{[2]}(3n+1)$ |
| $c\ge3$ | $35+6c$ | c copies | $K^{[c-2]}(n),\ K^{[c-2]}(3n+1)$ |

The first two lines are [note 167](167-landmarks.md) and [note 312](312-double.md). The last line holds uniformly for $p_{j+1,c}(n)$ with **any** $j\ge2$ and $K=F_{\omega^j\cdot3}$. Thus a fourth copy buys a second call of K. It does not get to $F_{\omega^j\cdot4}$.

## An extra recursive call

Use [the word algorithm](311-words.md) for $c\ge2$, writing $A_c$ for the count. At a positive leading letter i, put $l=i-1$. Recall that the first two calls replace $V X_{l,c} X_{l,c}$ by the all-l word of length $b+1$. Before the last two calls perform the following replacement $c-2$ times,

$$
b\longleftarrow A_c(l^{b+1},l).
$$

This is exactly one more application to the same letter. All the remaining equations are unchanged.

For $c\ge3$ replace the interior weight of a positive t by $\omega^{t-1}\cdot3$. The four old decreases still hold. The new child has two endpoints of weight $\omega^l$ each, and a finite number of interior l's. If $l>0$ these interior letters together cost less than $\omega^l$. If $l=0$ they cost zero and the extra flag costs one. In either case the removed $\omega^l\cdot3$ covers everything and the old endpoints ensure strictness. This proves termination and the word action. The index at zero for $P_c$ is zero because $C_0$ erases the update. At one the entire positive word calculation gives one. All $P_c$ are strict.

The same order proof as in [note 312](312-double.md) works with the new calls. In parallel comparisons each additional pair of calls receives ordered lengths. We also have $A_c(u,v)\ge A_2(u,v)$ on identical input words. Induct on the rank for c. Compare the old calls with the two-copy computation using the inductive bounds and monotonicity on the smaller side. The inserted calls cannot lower b since $A_c(l^{b+1},l)\ge n^b\ge b$ for $n\ge2$. The zero iterations pair just as before. We only need this comparison from two upwards.

## A scalar iteration on the length of a word

Write $T_t$ for the word $j^{t+1}$ and define $B_c(t)=A_c(T_t,j)$. With two copies of $X_{j,c}$ after M the result is $T_n$. Each additional copy changes $T_t$ to $T_{B_c(t)}$. Thus, writing $\mu_c(W)$ for the index of $W M M$,

$$
p_{j+1,c}(n)=\mu_c\big(T_{B_c^{[c-2]}(n)}\big).
$$

The distinction between the outer count $c-2$ and the inner definition of $B_c$ matters. To price this formula we prove that for $t\ge n$,

$$
K(\max(n,t-1))+1<B_c(t),\qquad
\max\{3B_c(t)+1,\ \mu_c(T_{B_c(t)})\}<K(3t+1).
$$

The lower bound leaves a spare unit to absorb the shift on the next step. Since $\mu_c(T_b)>b$ by the word length bound, these inequalities imply the table by iteration.

## Upper bound

The calculation in [note 311](311-words.md) still gives $F_{8\cdot\rho+6}(x)$ at size bound $x\ge\max(n,c,16)$. The rank multiplicities are now at most $6x+3$, giving at most $48x+30$ after pricing. The $c+2$ calls in a positive branch fit within the same allowance of $1+3D(x)$ calls of $D=F_{8\cdot\rho}$ after including the concatenations. All internal length bounds only increase.

For $B_c(t)$ the rank is $\omega^j\cdot2+\omega^{j-1}\cdot(3t)$, since both endpoints are j. Write $\theta$ for this rank plus six, the priced index since $j\ge2$. Put $D=F_\theta$ and $b=B_c(t)$. Then $b\le D(t+1)$. The two readout calls for $\mu_c(T_b)$ have ranks strictly below $\omega^j\cdot2$. For the first the endpoints are j and 0, and for the second both are zero. At each new size z the multiplicities of the next priced index are below $D(z)$, so two D calls cover that result. A further D call covers concatenating a word of the resulting length. Two more suffice for the final powers. Hence fewer than $3t+1$ calls of D starting at $3t+1$ cover both $3b+1$ and the readout, with strict slack.

Finally $\theta+1=\omega^j\cdot2+\omega^{j-1}\cdot(3t)+7$ has multiplicities below $3t+1$. It is smaller than the branch $\omega^j\cdot2+\omega^{j-1}\cdot(3t+1)$ taken by K there. The local polynomial comparison of note 311 proves the claimed upper bound.

## Lower bound by changing the measurement

It suffices to prove the shifted lower bound for $B_2$. Here all operators, word actions and measurements are those for **two copies**. Drop the subscript c. Recall $T_r=X_j^{[r]}X_j$, and $\nu(U)+1$ is the length of $U M M$, so $\mu(U)=n^{n^{\nu(U)}}$.

First observe that for $r\ge n+1$,

$$
\mu(T_r)>G(r-1).
$$

Indeed by note 312, $\nu(T_r M)>b_r(n)$ where $b_r=D_{j-1}^{[r]}L$. We have $b_{r-1}(n)>r-1$, so $b_r(n)\ge b_{r-1}(b_{r-1}(n))>b_{r-1}(r-1)=G(r-1)$. The index $\mu(T_r)=n^{\nu(T_r M)}$ is even larger.

Now measure a pure word $T_r$ by **$n+r$**, and test operators B ending in j. Such a B takes $T_r$ to $T_{r+A_2(B,T_r)}$, another pure word, and increases the measure. Write $v=n+r$. Since $\nu(T_r)\ge v$, both estimates (1) and (2) in note 312 provide at least as many iterations as this new measure requires. Order between pure words is just order of lengths. Consequently if B realizes a bound f in this measurement, $X_i B$ realizes $D_{i-1}f$ for every $i\ge1$. The last letter of $X_i B$ is still j. A uniform additive margin m in the strict bound carries through this transfer. In the iteration proof keep the margin on the final call and use ordinary monotonicity on all preceding calls.

The seed now takes **two** transformations. Let $Y=X_{j-1}X_j$. By (1), $Y T_r$ dominates $T_s$ for $s=r+\mu(T_r)$. Thus $s-1\ge v$ and $s>2$ because $\mu(T_r)\ge n^{n^v}$. A second call of Y gives measure at least

$$
n+s+\mu(T_s)>n+2+G(v).
$$

Since $X_{j-1}Y$ dominates two calls of Y, $X_{j-1}^{[2]}X_j$ realizes G with margin $n+2$. In (2) for $X_j X_j T_r$ keep two transformations for this seed and v further ones, possible since $2^v\ge v+2$. Those v applications of $D_{j-2}$ give $D_{j-1}G$ at v with the same margin. Thus $T_1$ realizes $D_{j-1}G$ in the new measurement. Transferring another $t-1$ times and evaluating on $T_0=X_j$ gives

$$
n+B_2(t)>(D_{j-1}^{[t]}G)(n)+n+2.
$$

For $t=n$ the expression in parentheses at n is exactly $K(n)$. For $t>n$ put $b=D_{j-1}^{[t-1]}G$. The estimates we need are

$$
B_2(n)>K(n)+1,\qquad B_2(t)>K(t-1)+1\quad(t>n).
$$

For the second inequality use $(D_{j-1}b)(n)\ge b(b(n))>b(t-1)=K(t-1)$ because $b(n)>t-1$. Starting from n the first bound supplies a spare unit. Every later use preserves it, since $t-1$ is at least the previous comparison value. This proves the required iterated lower bound.

## What the family tells us

Every further fixed copy eventually wins at a common height. Indeed $K(n)>3n+1$, so the next lower estimate exceeds the preceding upper estimate. Yet for $c\ge3$ the displayed upper bound is below $K^{[c-1]}(n)$, itself below $F_{\omega^j\cdot3+1}(n)$ when $n\ge c$. One more level in the original single-copy family already beats that successor. In particular **every fixed c loses to the matching $F_{\omega^\omega}(n)$ diagonal** at $j=n-1$.

[omega47.py](../omega47.py) compares arbitrary products of input trees as clocks. Compare heights first, then copies, then the ordinary single-copy seed if applicable. These are eventual running-record comparisons since all the separating bounds increase with n. At zero a clock product preserving $H_c$ gives $H_c C_0 C_0 C_0$, an application of $c+3$ zeros. This is I exactly for odd c. A clock product erasing the update always succeeds. The strict comparison declines programs failing that boundary. The conclusion about every fixed c concerns the original height $n$. As with one or two copies, raising the clock to $n^2$ beats the matching diagonal.

~~~sh
python3 word47.py --audit
python3 omega47.py
python3 -m unittest test_word47
~~~

There are 72,240 additional rank checks for the longer words, including 15,120 instances of the new recursive call. The tests also check the zero and one reductions for copy counts two through twelve, several clock shapes and the strict comparisons. The inequalities are mathematical proofs. These statements concern the displayed three-argument update. Increasing the number of binders or changing the order of application is a different question.
