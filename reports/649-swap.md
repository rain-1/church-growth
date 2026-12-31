# 649. Two countdowns in the argument swap

~~~text
37.17237989  0001011000011000000101100110111011010
             λm.m (λx.x (λb c.c (c x) b)) m
~~~

Supply the Church input $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Brackets mean iteration and $[f]_r=\lambda x.f^{[r]}x$. Use full normal-order β reduction including under binders without η, scoring only a literal Church numeral up to renaming. As in [632](632-mixed.md#descent-from-the-actual-source) write

$$
D_x b c=c(c x)b,\qquad A=D_M,\quad U=M A,\quad B=D_U,\quad W_k=B^{[k]}M,\quad W=W_1 .
$$

Write $Q(x)=x(x M)$ and $R(x)=x(x U)$. Thus $(A a)x=Q(x)a$ and $W_{k+1}x=R(x)W_k$. Put $Y_i=A^{[i]} M$, $V_i=A^{[i]} U$, $L_i=A^{[i]} W$. Fix **even $n\ge4$**. Use N for numerals of even index at least n and $X^+$ for a power of X with even count at least n. All class equations allow new representatives.

## What the second operator does

Starting from **any** $C_t$ in N, put $h=nt^2$. The exact sequence of classes after successive calls of $W_2$ is

$$
L_h,\quad L_{h-2}^+,\ L_{h-4}^+,\ldots,L_2^+,\qquad
Y_{2\beta-1}^+,\ Y_{2\beta-3}^+,\ldots,Y_1^+,\qquad
W^+,\ W^+,\ldots
$$

Here $\beta$ is an **odd** number determined by the actual counts. We prove $\beta>2n^{n^2}$ but have no short expression for it. After the first step this orbit never visits a numeral. Yet for every $p\ge1$,

$$ Q(W_2^{[p]} C_t)\in N . $$

The second claim uses the whole shape of each waiting power. In particular $Q(L_2)$ is a bare tower, whereas $Q(L_2^+)$ is numerical. We also obtain a two-colour rule for interacting towers of arbitrary heights and use it to locate both probes $W_3 U$ and $R(W_3)$.

These are results on subcalculations of the [third update](632-mixed.md#descent-from-the-actual-source). Normalization of the entire program, and the comparison with Cascade, remain open.

## A long count decides products with large gaps

In this section write $E_b$ for $Y_{2b}$ or its power when $b>0$, and $E_0=N$. Put $J_a=Y_{2a+1}$ for $a\ge0$. The [pair lemma](632-mixed.md#the-pair-lemma-that-makes-the-search-work) says $Q(E_b)=J_{b-1}^+$ for $b>0$, and $J_a$ alternates from N through a power of its parent back to N. At $a=0$ both classes are numerical. Hence

$$ J_a E_0\in E_a,\qquad J_a E_b=J_{b-1}^{[p]}Y_{2a}\quad(b>0), $$

where p is the actual count in $Q(E_b)$. All answers are $E_c$, and

$$ c\bmod 2=(a\bmod2)(1-(b\bmod2)). $$

Indeed each call in this iteration has the same form. Induct on the terminating pure multiplication of [632](632-mixed.md#why-a-closed-table-suffices-for-termination). For odd b every call produces even index. For even b every call flips the index parity, and the number of calls is even. This gives the rule, including cases with very unequal heights.

There is an exact refinement. For $b>0$ put $d=\max(a,b)$. If $p\ge2d$ then $c\in\{0,b-1\}$. In particular **for even $b\ge a$ with $b>0$, the result is N when a is even, and $E_{b-1}$ when a is odd**.

We adapt the [weight argument of 642](642-even.md#why-a-long-left-block-controls-arbitrary-gaps). On pure Y data use [641's weight](641-survivor.md#why-the-powers-are-long-enough), $w(C_t)=t-1$, each A level adds one and a power of count q adds $q-1$. Products have at least the sum of input weights by the numerical rules and $(A a)y=y(y M)a$. Consequently

$$
 p-1=w(Q(E_b))-w(J_{b-1})\ \ge\ 2w(E_b)+n-1-w(J_{b-1})\ \ge\ 2b .
$$

This already licenses the displayed special case.

For the refinement induct on d. The first call of $J_{b-1}$ drops the height below $2d$ by pure multiplication. All subsequent results $E_c$ still have $c<d$. After $\lceil d/2\rceil$ calls the current weight is at least $n-1+2d$, since each call adds at least n. Thus at every subsequent step with $c>0$ the count in $Q(E_c)$ is at least $2d$ by the same weight inequality. Apply the induction hypothesis at $\max(b-1,c)<d$. The new index is zero or $c-1$. At least d calls were available after the initial segment, so the orbit reaches N and then alternates. The argument includes $d=1$, where the first call already gives N. This proves the refinement. A small fixed count may fail badly. For instance in the formal recurrence four calls of $J_1$ from $E_{12}$ stop at $E_8$.

## Four calls of the second L level

We use [641's W table](641-survivor.md#what-the-first-operator-computes). In particular $W C_t=Y_{nt^2}$, a bare $E_b$ with b even. Also $W E_b=N$ for $b>0$. Thus $W$ returns to a numeral every two calls from N. We have $Q(W)=Q(W^+)=N$, and $R(W)=R(W^+)=N$ by [632b](632b-even.md#starting-the-induction) and the two-step return. It follows that $L_1$ on N or $W^+$ gives $W^+$, so $Q(L_1)$ and $Q(L_1^+)$ are $W^+$. Also $L_1 U=Y_{2n} W=Y_{2n-1}^+$, giving $R(L_1)=W^+$.

The following cycle holds for **all** representatives, with the second transition also valid for bare $L_1$.

| Input to $L_2$ | Answer |
|---|---|
| N | $L_1^+$ |
| $L_1^+$ | Bare $E_b$ with b positive even |
| $E_b$, b positive even | $E_c$ with c odd |
| $E_b$, b odd | N |

The first step is the numerical rule $(A a)C_t=[a]_{n^{t^2}}$. In the second step $L_2 L_1^{(+)}=W^{[p]}L_1$. Here $W L_1=R(L_1)M=N$, leaving an odd number of calls.

For the last two rows $L_2 E_b=J_{b-1}^{[p]}L_1$. The first call is $W^{[q]}Y_{2b-2}$. At $b=1$ it gives N, preserved by $J_0$. Otherwise it gives a bare $E_f$ with f even and $f\ge b-1$. Indeed the first W on $Y_{2b-2}$ gives a numeral of index at least $2b-2$. This follows from $W Y_{2b-2}=J_{b-2}^{[s]}M$ by [641](641-survivor.md#applying-the-strip) and the weight estimate. Thereafter each pair of W calls from a numeral increases its index by the same estimate, and the last call on $C_t$ gives $f=nt^2/2$.

There are now $p-1$ further calls of $J_{b-1}$. When b is even these flip parity an odd number of times, giving odd index. When b is odd the very first gives N by the long-count refinement, followed by an even number of calls preserving N.

All numerical returns in this cycle have index divisible by four. In the pure Y calculation the only direct ways to produce a numeral are numerical exponentiation and a power of M. Other numerical returns come from smaller products. In particular both direct rules have even base and exponent at least two.

## How a cycle of length four supplies the next seed

We have $Q(L_2^+)=N$ because the number of calls on M is divisible by four. Therefore $L_3$ on N or $L_2^+$ returns $L_2^+$. In $Q(L_3)$ or $Q(L_3^+)$, the final count of $L_2$ is divisible by four by the preceding numerical observation.

**$L_4$ sends both $L_3$ and every $L_3^+$ to N.** Indeed the application requires p copies of $L_2$ on $L_3$ where $4\mid p$. The first gives $L_2^{[q]}L_1$ with $4\mid q$. This leaves a total of $p+q-1$ copies from $L_1$, exactly three modulo four.

[Propagation by two levels](632-mixed.md#the-pair-lemma-that-makes-the-search-work) now gives the same property for every even $L_j$ from four onwards. These even operators alternate from N through the parent power to N. Every odd $L_j$ from three onwards sends N to a power of its parent and then preserves the parent-power class.

## The orbit of $W_2$

We need R on L towers. In the following formulas a parenthesized plus allows either the bare or the powered term.

* $L_2 U=Y_{2n} L_1=W^{[p]}Y_{2n-1}=N$. The [countdown in 641](641-survivor.md#what-the-first-operator-computes) first gives N at step n, with an even number of steps left. Therefore $R(L_2)=L_1^+$ and $R(L_2^+)=E_\beta$ for some odd $\beta$. Indeed the latter needs a multiple of four calls from U. After the first there are three modulo four calls of the cycle from N.
* $R(L_3)=L_2^+$. In fact $L_3 U=Y_{2n} L_2=Q(L_2)Y_{2n-1}=Y_{j-1}^+$ where $Q(L_2)$ is the bare $Y_j$ in the second row of the cycle. This odd argument gives a parent power on the next step.
* At even $i\ge4$, $L_i U=Y_{2n} L_{i-1}=L_{i-2}^{[p]}Y_{2n-1}=N$. From six onwards the first of these p calls gives a parent power and the second N. At four use $4\mid p$ and the four-step cycle, whose first transition is unchanged on an odd Y. It follows that $R(L_i^{(+)})=L_{i-1}^+$.
* At odd $i\ge5$, $L_i U=Y_{2n} L_{i-1}=Y_{2n-1}^+$, whence $R(L_i)=L_{i-1}^+$.

Now $W_2 y=R(y)W$. For even $i\ge4$, the power of $L_{i-1}$ starts from W by giving $L_{i-2}^+$ since $Q(W)=N$, then preserves that class. This proves the first countdown. In particular

$$ Q(W_2)=L_{n^3-2}^+ . $$

At $L_2^+$ take the actual $\beta$ above. The even tower $E_\beta$ on W gives $Y_{2\beta-1}^+$, preserved by any remaining copies, again by $Q(W)=N$ and the Y pair law. At odd $i\ge3$, $R(Y_i^{(+)})=Y_{i-1}^+$ by 641, giving $Y_{i-2}^+$ on W. At one the R value is numerical, yielding $W^+$. Finally $R(W^+)=N$ yields $W^+$ again. Every class encountered gives N under Q by the preceding lemmas.

### A lower bound on the second countdown

Put $r=n^{n^2}$. Consider the last three calls after a numeral in the calculation of $R(L_2^+)$, giving $L_1^+,Y_{2b},E_\beta$. We claim

$$ \beta\ge b-1\ge nr^2/8-1>2r. $$

The second call takes the form $W^{[q]}L_1$, where $[W]_q=Q(L_1^+)$. Here $q\ge r$. Indeed $L_1 M=[W]_r$, and applying $L_1$ to $[W]_s$ gives $(W^{[2s]}M)W$. Each pair of W calls from a numeral strictly increases its index, as shown above, so the new count exceeds s. In $W^{[q]}L_1$ the first call gives N. The next $(q-2)/2$ pairs raise its index to at least $q/2$. The last call therefore gives $Y_{2b}$ with $b\ge nq^2/8$.

Now put $a=b-1$. The last $L_2$ call begins the $J_a$ iteration with $E_f$, f even and $f\ge a$ as above. At every later positive index c the long-count refinement applies to $J_a E_c$. At f this follows from $f\ge a$. At a subsequent c below a, the preceding application of $J_a$ already gives $w(E_c)\ge w(J_a)$, so $w(Q(E_c))-w(J_{c-1})\ge2a$. Thus every next index is zero or one less than the current index. At a itself the next is necessarily zero by the alternating pair law on the parent or its power. Zero returns to a. Hence every positive index reached is at least a, including $\beta$.

## A colour calculus for the first three operators

Call the following arguments stable for this calculation. Allow each positive operator bare or powered. Colours are taken modulo two.

| Stable argument | Colour |
|---|---:|
| N | 0 |
| $Y_{2b}$, $b\ge1$ | b |
| $V_{2b-1}$, $1\le b\le n$ | $b-1$ |
| $L_{2b+1}$, $b\ge0$ | $b-1$ |

Call the following operators alternating, with the colour of the indicated parent.

| Alternating operator | Parent |
|---|---|
| $Y_{2a+1}$, $a\ge0$ | $Y_{2a}$ |
| $V_{2a}$, $1\le a\le n-1$ | $V_{2a-1}$ |
| $L_{2a+2}$, $a\ge1$ | $L_{2a+1}$ |

For a stable input of colour b, **every alternating operator with parent colour a returns a stable value of colour $a(1-b)$**. The exceptional $L_2$ instead returns a stable value of colour $1-b$.

Here is the proof. Q on a positive stable value other than $L_1,L_3$ and their powers gives a power of an alternating operator with parent colour $1-b$. This uses the Y, V and L pair laws. At $V_1$ the power is of $Y_{2n-1}$ with parent colour $n-1$ odd. This joins the two towers. For $L_1$ the answer is $W^+$, and for $L_3$ it is a power of $L_2$ of count divisible by four.

A power $W^+$ acting on any stable input returns a stable value of colour zero. Indeed W sends N to a pure even Y with even half-height and sends each positive even Y to N. On odd V use [632b's R table](632b-even.md#when-a-power-automatically-discharges-the-obligation). Above one the even V power on M gives N. At one a power of A acts on M, giving $Y_q$ where q is divisible by four. To see the divisibility directly, $V_1 U=Y_{2n-1}^+$ and the next call gives a numeral on $U=[A]_n$, multiplying n by an even index. Further pairs repeat the same calculation. On odd L the R powers above give N on M, including $L_3$ because its $L_2$ count is divisible by four. The bare R answers for odd L persist under further pairs since these operators preserve the parent-power class.

Now write an alternating operator as $A x$. On N it returns a power of x, and on $L_1^{(+)}$ it gives $W^+ x$, of colour zero as required. On $L_3^{(+)}$ it gives an even number of $L_2$ calls on x. In every other case we use the Q answer above on x. An even number of calls of colour $1-b$ takes colour a to $a(1-b)$, since colour zero forces zero and colour one flips. The $L_2$ calculation is the same with parent $L_1$ of colour one, giving $1-b$ in all cases. These simultaneous calculations induct on the terminating product derivation in [632](632-mixed.md#why-a-closed-table-suffices-for-termination). Each application used after expanding $Q(y)x$ is a subcalculation. At $L_3^{(+)}$ the Q answer is a power of $L_2$, a positive stable computation covered by the same induction. The colour rule for an even number of calls follows by iterating the single-call rule on those smaller derivations.

### Probing the third operator

Since $n^3$ is divisible by eight, $L_{n^3-2}$ is an alternating operator of parent colour one. Consequently

$$ W_3 U=V_{2n} W_2=Q(W_2)V_{2n-1}=L_{n^3-2}^+ V_{2n-1} $$

is stable of colour one. It is also ordinary in the sense of 632b. The [descent lemma](632b-even.md#when-a-power-automatically-discharges-the-obligation) applies to the at least n copies of the positive ordinary operator. Thus it is a **positive** even Y or odd L, possibly powered. Numerical results and all V exceptions are excluded.

The next probe $R(W_3)$ is stable of colour zero. The R value on that intermediate input is a power of an alternating operator, $L_2$, or W. It acts on $W_2$. For the first alternative, $X=A x$ of colour a starts with $X W_2=Q(W_2)x$, stable of colour a, then an odd number of further X calls gives colour zero. The same calculation for $L_2$ starts at colour one and flips an odd number of times. For W the first call gives $R(W_2)M=N$ by [632b](632b-even.md#starting-the-induction), leaving an odd number of calls on a numeral.

There is a second use of this calculation. Let $G=A W_2$. Then $Q(G)=(W_2^{[2r]}M)W_2$ is **stable of colour zero**. Indeed $n^3/2<2r<\beta$, so its first factor is a power of an odd Y in the middle of the second countdown. The calculation of $X^+ W_2$ for alternating X therefore applies. This is a result on the first A level over $W_2$.

## Scope and reproducibility

~~~sh
python3 -B swap649.py
python3 -B -m unittest test_swap649
~~~

[The checker](../swap649.py) reconstructs the source, replays 31,939 finite pure product cases with fixed even counts, and checks the colour arithmetic. The finite counts are test instances of the recursive equations. They do not replace the actual counts in the derivation. [The tests](../test_swap649.py) compare the orbit formula with individual transitions, including a refusal beyond the first countdown when $\beta$ is unavailable.

The all-height inductions are handwritten. This sharpens the early levels without raising the previous unconditional limit of four W levels for all finite iterations on M. The next question is how the colour rule changes on towers built over $W_2$. We have no general law for that extension or for the whole program's score.
