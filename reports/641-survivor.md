# 641. The last copy in the permutation of Cascade

~~~text
37.17237989  0001011000011000000101100110111011010
             λm.m (λx.x (λb c.c (c x) b)) m
~~~

Supply the Church input $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Brackets mean iteration and $[f]_r=\lambda u.f^{[r]}u$. Use full normal-order β including under binders without η, scoring only a literal numeral up to renaming. Divergences and other normal forms leave the record alone.

**What would it take to break the descent proof?** For odd $n\ge5$ a bad second call requires $n-3$ nested or successive occurrences of a specific coincidence. Each time, a power of length at least $2n^{n^2}+n$ must stay in the positive ordinary data right through its penultimate step and produce an exceptional value on its very last step. We derive a sufficient test for extending the proof at *any* level. It uses just two runs with an explicit stopping bound on the same initial term.

We also give an unconditional formula at arbitrary heights for the action of the first operator on pure towers, for both parities. It lets us exhibit both of the suspicious shapes in the application calculus. Neither witness places the exceptional value at the point that would defeat the induction.

## What the first operator computes

As in [632](632-mixed.md#descent-from-the-actual-source), put

$$
D_x b c=c(c x)b,\quad A=D_M,\quad U=M A=[A]_n,\quad B=D_U,\quad
W_j=B^{[j]}M,\quad Y_h=A^{[h]}M,\quad V_h=A^{[h]}U .
$$

Write $Q(y)=y(y M)$ and $R(y)=y(y U)$. Thus $(A a)y=Q(y)a$ and $W_{i+1}y=R(y)W_i$. Let N be a numeral whose index has the input parity and is at least n. A superscript $+$ means a power with a count satisfying the same conditions. Powers flatten by multiplication. All equalities between classes allow new representatives.

For $n\ge3$, $W_1 C_t=Y_{nt^2}$. For arbitrary positive h and y either $Y_h$ or $Y_h^+$,

| Condition | $W_1 y$ |
|---|---|
| $h=1,2$ | N |
| $h=3$ | $Y_1^+$ |
| $h\ge4$, h and n have equal parity | N |
| $h\ge4$, opposite parities | $Y_{h-2}^+$ |

So on a numeral we return to a numeral every two calls. There is also an unbounded countdown. From a positive height of the opposite parity the first numeral comes after exactly $\lceil h/2\rceil$ calls. The powers along the way have one leading binder with variable head after normalization. The [calculator](../survivor641.py) evaluates the shape at any iteration directly.

### The pair law

We need the [pair lemma](632-mixed.md#the-pair-lemma-that-makes-the-search-work). On a numeral $Y_i$ produces a power of its parent, counting a power of M as numerical. Odd i alternate these two classes, while even i keep the parent power once reached. In particular $Q(Y_i)$ and $Q(Y_i^+)$ are N at odd heights, and $Y_{i-1}^+$ at even heights.

### Why the powers are long enough

Set $r=n^{n^2}$ and $B_*=2r+n$. Every count in $Q(Y_{2l})$ and $Q(Y_{2l}^+)$, for $l\ge1$, is at least $B_*$. The same holds for the counts of $V_{d-1}$ in $Q(O_d)$ and $R(O_d)$ at odd $d\ge3$ in the range of 637.

Here is an additive weight proof. In the pure Y and V calculation assign weight $t-1$ to $C_t$, q to $[A]_q$, and one plus the parent's weight to a bare $A a$. A waiting power of p copies of a bare tower adds $p-1$ to its weight. Then every completed product used here has weight at least the sum of the input weights. Indeed, induct over the completed calls in [the product calculation](632-mixed.md#the-application-language).

* Numerical application exponentiates or multiplies counts. On a bare tower it adds exactly the numeral's weight. A power as operator repeatedly adds the bare operator's weight, which is at least one.
* $(A a)y=y(y M)a$ uses smaller completed calls. The numerical shortcut $(A a) C_t=[a]_{n^{t^2}}$ also suffices directly, including when a is M or U. On $[A]_q$ the shortcut gives $Y_{2q}a$, with more than enough weight. A direct construction $[A]_q b$ adds exactly q when it is used. These are all the rules needed. No monotonicity of raw term size under β is assumed.

Let S be an even Y or an odd V above one, with parent T. Then $S M=[T]_r$. The second call gives $(T^{[2r]}M)T$, whose first factor is numerical by the pair lemma and has weight at least $2r+n-1$. Further S calls only increase this lower bound on the new count, since they use the preceding count in place of r. This proves the Q assertions. For the R assertion, $V_d U=Y_{2n}V_{d-1}=Q(V_{d-1})Y_{2n-1}$. The numerical $Q(V_{d-1})$ has index at least r already, since it includes a call on $[V_{d-2}]_r$. A second $V_d$ therefore uses at least $2r$ calls of $Y_{2n-1}$ on M, returning a power of its own parent with count at least $B_*$. Subsequent calls work as for Q.

### A strip that extends to arbitrary heights

For odd n and $k,l\ge1$ we have

$$ -B_*\le k-l<B_* \quad\Longrightarrow\quad
Y_{2k+1}(Y_{2l}\text{ or }Y_{2l}^+)\in N . $$

Indeed this calls $Y_{2l-1}$ an odd number $p\ge B_*$ of times on $Y_{2k}$. At $l=1$, $Y_1$ drops an even height by two per step by the pair lemma and preserves N. Here $k\le B_*$. Otherwise the first call uses the pair $(l-1,k)$, with smaller sum and difference $-1-(k-l)$ in the same interval. The remaining even count preserves N. This proves an infinite strip by induction, including two towers with an arbitrarily large common part.

### Applying the strip

At even h the first $Y_h U=Y_{2n}Y_{h-1}$ gives $Y_{2n-1}^+$ by the odd pair law. The next copy gives $Y_{h-1}^+$, fixed by further copies. Thus $W_1 y=R(y)M$ applies $Y_{h-1}$ to M an input-parity number of times, giving exactly the table.

At $h=1$, the first call on U gives $Y_{2n-1}^+$ and the second N. At odd $h\ge3$,

$$ Y_h U=Y_{2n} Y_{h-1}=Y_{h-2}^{[p]}Y_{2n-1}. $$

The first of those p calls gives a parent power and the second N. Thus at even n, or at $h=3$, this first call on U gives N. The next gives $Y_{h-1}^+$ and further pairs preserve its kind. At odd $n,h$ with $h\ge5$, the first gives $Y_{h-3}^+$. The strip with difference one proves the second gives N. Further pairs again preserve N. Applying the resulting R to M proves the other rows.

## Both warnings have real witnesses

First take odd n. Call $V_d$ and $V_d^+$ at positive odd d the class $O_d$. The [two probes of 637](637-descent.md#why-the-odd-case-needs-a-new-rule) give

$$
W_1 U\in O_{2n-1},\qquad W_1 O_d=V_{d-1}^{[p]} M\in O_{d-2}
\quad(3\le d\le 2n-1).
$$

This uses the odd count and the alternating pair law for even V. Consequently **$W_1^{[n]}U$ actually reaches $V_1^+$**. The next call sees $R(O_1)=[A]_q$ and therefore returns $Y_q$. Here q is odd and at least $n^2$, since producing this power raises U to a count at least n. The pure table gives N one step later. In particular $R(W_1^+)$ returns a bare Y tower. This rules out banning $V_1^+$ throughout the probe calculus. We have not shown that the original source needs this particular probe.

Second, put $L_h=A^{[h]}W_1$. For both parities **$Q(L_2)$ returns a bare Y tower**. Indeed $Q(W_1)$ and $Q(W_1^+)$ are N by the two-call return. Thus $L_1$ takes N to $W_1^+$ and preserves that class. It follows that $Q(L_1)$ and $Q(L_1^+)$ are $W_1^+$. Also $L_1 U=Y_{2n} W_1=Y_{2n-1}^+$, so $R(L_1)=W_1^+$. Now

$$
Q(L_2)=L_2 L_1^+=W_1^{[p]}L_1=W_1^{[p-1+q]}M
$$

for two counts p and q of the input parity, since $W_1 L_1=R(L_1)M$. The total count is odd. This is a genuine call in a reduct of the source. Inside $Q(W_2)$ the [descent of 632](632-mixed.md#descent-from-the-actual-source) exposes $Q(L_{n^3-1})$, and hence $Q(L_2)$. This witness concerns a tower on $W_1$. It leaves open the return of $Q(W_k)$ itself at general k.

## Two probes can certify any next level

Fix odd $n\ge5$. Use the ordinary language and [induction conditions of 637](637-descent.md#keep-the-exceptions-out-of-the-product-results) through level k. Ordinary data are N, the positive $W_i$ through k, the positive A towers on $W_0,\dots,W_k$ and powers of those positive operators. Safe results exclude bare positive W. To add $W_{k+1}$ it suffices to exclude $V_1^+$ from the exceptional answers of $R(W_{k+1})$. Indeed its other possible answers are safe or $V_d^+$ with $3\le d\le2n-3$, and the extra copies in $R(W_{k+1}^+)$ absorb any exception as in 637.

The numerical and powered cases of $Q(W_k)$ already pass. In the remaining case write

$$ Q(W_k)=A x,\qquad x=A^{[h-1]} W_s,\qquad h=n t^2,\quad s\le k-2 . $$

Here the bare product was ultimately made by a W acting on a numeral.

**Criterion.** Starting at the same x each time, iterate $V_{2n-2}$ and $V_{2n-6}$ separately. In each run it suffices to encounter N or any exceptional $O_b$ by step $B_*-1$. There is no k in this stopping bound. An earlier hit, even on the first or second step, suffices. The two powers in this test arise from Q on odd V towers, so the count estimate applies.

For an even $2\le e\le 2n-2$, one step $V_e z=Q(z)V_{e-1}$ from ordinary data stays ordinary or gives $O_b$ with $b\le e-1$. The [fourth row of 637](637-descent.md#a-bounded-multiplication-table-with-an-unbounded-proof) gives $V_e O_b=N$. Also $V_e N=V_{e-1}^+$. Thus an early hit before the last step of an odd power forces its final result to be either N or $V_{e-1}^+$. One spare copy matters. A hit on the very last step could return a much smaller exceptional index.

First we need

$$ W_{k+1} U=Q(W_k)V_{2n-1}=V_{2n-2}^{[p]} x. $$

If this gives N we are finished. Otherwise the first test puts us at $V_{2n-3}^+$. The second application becomes

$$ V_{2n-4}^{[q]} W_k,\qquad
V_{2n-4}W_k=Q(W_k)V_{2n-5}=V_{2n-6}^{[r]} x. $$

The second test makes this innermost application N or $V_{2n-7}^+$. An even positive number of outer calls remains, so we finish at N or $V_{2n-5}^+$. Both pass. This uses the **same bare answer** twice. Testing two independently chosen bare terms would discard that information.

### Two ways to discharge the tests after a single step

The first is automatic on a pure Y tower with $3\le h\le2B_*+3$. For odd $3\le i\le2B_*+1$, even $2\le a\le2B_*+2$, and the exceptional indices in 637, we have

$$ Y_i O_d=N,\qquad V_e Y_a=N . $$

Induct together on the sum of indices. At one the first equation applies an odd number of copies of $Y_{2n-1}$ to $Y_{i-1}$, so the strip gives N. At two the second equation applies at least $B_*$ copies of $Y_1$ to $O_{e-1}$. These descend by two to $O_1$, then give $Y_{2n-2}^+$ and descend to N within $2n-1$ steps as in 637. Otherwise the first equation uses $V_{d-1}$ on $Y_{i-1}$ and the second uses $Y_{a-1}$ on $O_{e-1}$. In each case the smaller sum gives N and the remaining even count preserves it. Thus the first probe already answers N.

The second works **at any base level s and without a height bound**. Find an even $0<j<h$ such that $A^{[j]}W_s=A a$ sends a and every allowed power of a to N. By the [propagation lemma](632-mixed.md#the-pair-lemma-that-makes-the-search-work) the same property holds two levels higher and therefore all the way up to the even height $h-1$. Hence $Q(x)$ is numerical. Each $V_e x$ immediately gives $O_{e-1}$ and the two probes certify $R(W_{k+1})\in O_{2n-5}$. This reduces one infinite family of heights to finding a single alternating seed. The code accepts such a seed as an explicit hypothesis.

## What a bad return would have to contain

Measure a loss of u pairs in a power $V_e^{[p]}z$ from an ordinary z when its answer is $O_{e-1-2u}$. For $u>0$ the first $p-1$ steps must all give **positive ordinary data**. Otherwise the early-hit rule applies. In the last application, $Q(z')V_{e-1}$, the first factor can only be a bare A tower. A numeral loses zero pairs and a positive power absorbs the entire exception by [637](637-descent.md#count-the-levels-spent-on-the-last-application). This bare tower requires another power with e reduced by two, accounting recursively for $u-1$ further losses. Thus each additional lost pair costs a separate final application with at least $B_*-1$ preceding positive ordinary answers. The outer powers come from Q or R on the indicated odd V towers, and the recursive losses from Q on such towers. All have the proved count bound.

Suppose the first call on U yields $O_d$ and the second $O_1$. We must have $d\ge3$ since $W_{k+1}O_1$ is ordinary. Write

$$ d=2n-3-2u,\qquad 1=d-2-2v . $$

The first power starts at x of level s, so $u\le s$ by 637. The second power starts at $W_k$, but its first step is $(A x)V_{d-2}$. At $d=3$ this uses a power of $Y_{2n-1}$ on x. Above three it uses a power of $V_{d-3}$ on x. In either case a first ordinary result stays at level at most s. A first exceptional result forces zero further loss. Hence **$v\le s$ too**. We obtain

$$ u+v=n-3,\qquad 0\le u,v\le s . $$

At the first level where the old bound fails, $k=(n+1)/2$, the only possibility is $s=u=v=(n-3)/2$. At 101 a bad return at this boundary requires two chains of exactly 49 coincidences, with at least $98(2\cdot101^{101^2}+100)$ preceding positive ordinary steps across them. This is a necessary pattern in the evaluation by these equations. It supplies no probability estimate. Very long powers are common here.

### How tall must the bare answer be?

When $s>0$ these maximum losses also require a very tall starting term. An ordinary step of $V_e$ cannot raise the base level. **Every step staying at the same positive base level consumes at least two A constructors.** To see this, order ordinary heights by base level first and A height second. Assign a power the height of its bare operator.

First, a positive ordinary operator at a positive base level acting on $O_d$ gives an exception or an ordinary answer strictly below the operator. At one the W rule puts the answer at a smaller base level. The A rule uses $Y_{2n-1}^+$ on the parent, both lower. Above one the operation is a power of $V_{d-1}$ on that parent. Induct on d as in 637. Each ordinary step here uses $Q(z)O_{d-2}$ and a smaller exceptional index. On a level-zero argument all ordinary results stay at zero. An intervening exception resets to N, and the same bounds persist for the remaining calls. For a powered ordinary operator, after reaching ordinary data strictly below the operator, all remaining copies keep it below by the ordinary product theorem.

Now $V_e z=Q(z)O_{e-1}$. On a positive z, $Q(z)$ already has strictly smaller height by ordinary closure. If it is numerical we get an exception. Otherwise the previous paragraph gives a second strict drop whenever we remain at the same positive base level.

* For $u=s>0$, all $p-1$ initial ordinary steps from x must stay at level s. Dropping even one base level would make the maximum loss impossible at the final application. Therefore $h-1\ge2(B_*-1)$.
* For $v=s>0$ we have $d=3+2s$. The very first step of the second power computes a whole $V_{d-3}$ power from x. This must preserve base level s throughout. Then all but the last of the remaining outer steps must also preserve s. That costs at least $B_*+(B_*-2)$ steps, giving **$h\ge4B_*-3$**.

## Scope and reproducibility

~~~sh
python3 -B survivor641.py
python3 -B -m unittest test_survivor641
~~~

[The code](../survivor641.py) checks 137,081 near-diagonal equations and 140,664 short-probe cases, and implements the loss filter. [Tests](../test_survivor641.py) check the closed form against individual transitions and include a hit one step too late. The probe interface takes proved hits as **premises**. No computation here supplies them for arbitrary k. The inductions are handwritten.

The [unconditional bound](637-descent.md) remains $(n+3)/2$ on odd inputs and [four on even inputs](632b-even.md) for all finite iterates from M. The new conditional test targets the missing bare case at arbitrary levels. Proving that every generated parent passes it, or finding a specific failure, remains open. Even complete closure would leave the surrounding third update and the eventual record comparison with Cascade.
