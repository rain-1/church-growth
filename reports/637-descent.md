# 637. A growing number of levels in the permutation of Cascade

~~~text
37.17237989  0001011000011000000101100110111011010
             λm.m (λx.x (λb c.c (c x) b)) m
~~~

Give the source the Church numeral $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Brackets mean iteration and $[f]_r=\lambda u.f^{[r]}u$. Use full normal-order β reduction including under binders without η, scoring only a literal numeral up to renaming. Divergences and other normal forms leave the running maximum unchanged.

**Theorem.** For odd $n\ge3$ and every finite d,

$$ W_j^{[d]} M\text{ normalizes whenever }1\le j\le (n+3)/2. $$

In particular **every fixed level** is covered on a tail of the odd inputs. A single input supplies a budget shared by the levels. At 101 we get 52 levels, at 1,001 we get 502. We also obtain a sufficient condition for continuing the induction without a fixed level limit.

Recall [how the source reaches these calls](632-mixed.md#descent-from-the-actual-source). Put

$$ D_x b c=c(c x)b,\quad A=D_M,\quad U=M A=[A]_n,\quad B=D_U,\quad W_j=B^{[j]}M .$$

Write $Q(y)=y(y M)$ and $R(y)=y(y U)$. The update takes x to $x D_x$. The third update exposes $W_j^{[2]}M$ in reducts up to $j=2n^{n^2}-2$. This still exceeds the range proved here. The [even-input result](632b-even.md) reaches level four. Neither argument establishes the growth comparison with Cascade.

## Why the odd case needs a new rule

On even inputs in 632b we insist that $R(W_i)$ return to the ordinary alphabet. This fails the very first time for odd n. We will find $R(W_1)=V_{2n-3}^+$, where $V_h=A^{[h]}U$ is outside that alphabet. A second operator can turn this into another exceptional datum. **One further call is enough to get back.** What matters is that whenever this happens inside a power there is still a copy available.

Use N for numerals of odd index at least n and a superscript $+$ for a waiting power with odd count at least n. All generated counts have this parity and lower bound by multiplication and exponentiation. Let $Y_h=A^{[h]}M$. For odd $1\le d\le 2n-1$, let $O_d$ denote $V_d$ or $V_d^+$. For positive even $e\le2n-2$, let $E_e$ denote $V_e$ or $V_e^+$. An exceptional output with one of these subscripts will always be a **power**.

## A bounded multiplication table with an unbounded proof

The four rows we need all give N. In the table $3\le i\le2n-1$ is odd, $a,e$ are positive even and at most $2n-2$, and the right Y may also be powered.

| Left | Right | Result |
|---|---|---|
| $Y_i$ | $Y_a$ | N |
| $Y_i$ | $O_d$ | N |
| $V_e$ | $Y_a$ | N |
| $V_e$ | $O_d$ | N |

We use $(A x)y=Q(y)x$ and the [pair lemma](632-mixed.md#the-pair-lemma-that-makes-the-search-work), which permits the same right-hand classes for bare and powered arguments. In particular

$$
Q(Y_a)=Y_{a-1}^+,\quad Q(E_e)=N,\quad
Q(O_1)=Y_{2n-1}^+,\quad Q(O_d)=V_{d-1}^+\quad(d\ge3).
$$

The count in $Q(Y_a)$ is at least $2n$. Indeed the first $Y_a M$ has count $n^{n^2}$. All subsequent calls on a parent power give $C_t Y_{a-1}$ where $C_t$ is an even number of iterations of $Y_{a-1}$ on M. Here $t\ge n^n$. In the pure Y calculation the only direct ways to produce a numeral are numerical exponentiation and a power of M. Every other numerical return comes from a smaller product. Both direct ways give at least $n^n$.

The small left operator $Y_1$ on $Y_a$ drops a by two, reaching N at two. Indeed $Y_{a-1}^{[p]}M$ for odd p leaves a parent power after the final unpaired call. Likewise $Y_1 O_d=V_{d-2}^+$ for $d\ge3$, and $Y_1 O_1=Y_{2n-2}^+$. Thus $2n-1$ calls always suffice to reach N, and $Y_1$ preserves N.

Prove the first row by induction on $i+a$. We have $Y_i Y_a=Y_{a-1}^{[p]}Y_{i-1}$. At $a=2$ use the countdown. Otherwise the first call reaches N by the smaller sum. The remaining even count preserves N. Here and below the alternating pair laws on N hold for any such numeral by the propagation proof of 632.

Prove rows two and three together by induction on the sum of indices. For $Y_i O_1$ use $Y_{2n-1}^+$ on $Y_{i-1}$ and the first row. Above one, $Y_i O_d=V_{d-1}^{[p]}Y_{i-1}$. Conversely $V_e Y_a=Y_{a-1}^{[p]} V_{e-1}$. At $a=2$ we have enough calls for the longer countdown. In every other case the first call uses the smaller sum, then an even count preserves N. Finally $V_e O_1=Y_{2n-1}^{[p]}V_{e-1}$ uses row two, and $V_e O_d=V_{d-1}^{[p]}V_{e-1}$ for $d\ge3$ uses row four at a smaller sum.

Consequently $R(E_e)=N$. Indeed $V_e U=Y_{2n}V_{e-1}$. At $e=2$ this gives $Y_{2n-1}^{[p]}Y_{2n-1}$, a power of $Y_{2n-2}$ by the odd Y law. At larger e it gives $V_{e-2}^{[p]}Y_{2n-1}=V_{e-3}^+$ since the first copy gives that power and the next N. The second $V_e$ therefore gives N by row three or four. Additional pairs preserve N.

As in [632b](632b-even.md#when-a-power-automatically-discharges-the-obligation), $R(O_1)$ is a power of A and $R(O_d)=V_{d-1}^+$ above one. The proof there applies unchanged since R always uses an even number of copies. These identities also show $W_1 U=V_{2n}M=V_{2n-1}^+$ and $R(W_1)=V_{2n-2}^{[p]}M=V_{2n-3}^+$.

## Keep the exceptions out of the product results

Ordinary data at level k consist of N and these operators, bare or powered,

$$ W_i\quad(1\le i\le k),\qquad A^{[h]} W_i\quad(h\ge1,\ 0\le i\le k). $$

All normalize in isolation, as in 632b. Call an ordinary result **safe** if it is N, a waiting power, or a bare A tower. In particular it cannot be a bare $W_i$ with $i>0$.

Use this induction condition at each positive level i.

* $R(W_i)$ is safe at level $i-1$, or is a power in $O_d$ for $3\le d\le 2n-1$.
* $R(W_i^+)$ is safe at level $i-1$.

Under these conditions through k every ordinary product at level k has a safe result **except possibly bare $W_i W_j$**. That exception can also return a powered $E_e$. A further copy of $W_i$ on that result gives $N W_{i-1}$ by the formula for $R(E_e)$, so a powered left factor is safe.

Here are the details of closure. Use the same height order as in 632b, with powers keeping height. At level zero use the Y products of 632. Add $W_i$, then the A towers over it one at a time. At each maximum height a positive operator gives a strictly lower ordinary result, apart from the stated exception.

* On a numeral $C_t$ use $(A x)C_t=[x]_{n^{t^2}}$ and $W_i C_t=A^{[nt^2]}W_{i-1}$. On an ordinary positive argument y use $Q(y)x$ in an A row, $R(y)W_{i-1}$ in a W row. All Q calls from M are safe since no intermediate product returns a bare W. For an A tower $A b$ the first call on U is $Y_{2n} b$, followed by ordinary products. The W rows on U use the induction conditions in pairs.
* At the new height first compute the top operator on lower arguments. The products above are all lower. Next handle a top argument. Its Q calls start on M, so the first part applies. When R is needed the top is at least a W. The formula for an A tower on U again has lower operands, and a W at the top uses the stated conditions. This leaves only products on lower data. Further copies work the same way, using the extra call in the exception.
* In the exceptional product $W_i W_j$ we need $V_d^+ W_{i-1}$ with $d\ge3$ odd. On an ordinary lower argument x each $V_d x$ gives $Q(x)V_{d-1}$. If the first factor is N the result is $V_{d-1}^+$. If positive, its first bare call on $V_{d-1}$ gives a power of its parent or N since both Q and R on $E_{d-1}$ are numerical. Any further calls give safe lower data. On $V_{d-1}^+$ the $V_d$ row preserves that power class. This proves exactly the claimed exception.

Thus any bare product **answer** at level k has form $A^{[h]} W_l$ with $l<k$. The sole direct rule producing a bare answer is the W row on a numeral. The same proof also gives $W_{k+1}$ on every safe input of level k with a safe answer at level k. It requires no new condition on U.

## Count the levels spent on the last application

Suppose the conditions hold through k. For ordinary x at level k we claim

$$ Q(x)O_d\ \in\ \{\text{safe}\}\ \cup\
  \{V_b^+:d-2k\le b\le d,\ b\text{ positive odd}\}. $$

For this and subsequent bounds membership means a reduction to a representative. At each odd d, in increasing order, prove both statements for every sublevel through k, first the bare drop and then the Q bound. The bare drop says that a bare positive ordinary operator acting on $O_d$ gives safe data or drops the exceptional index by at least two.

At one the bare A row uses $Y_{2n-1}^+$ on an ordinary parent. The W row applies a power of A to the preceding W, yielding a bare tower. Both results are safe. Above one, the A and W rows both apply $V_{d-1}^+$ to their parent.

To see what this last power can do, consider general $V_e^{[p]}x$ for $e=d-1$. As long as its argument z is ordinary, a single step gives $Q(z)O_{e-1}$, covered by the smaller index. If the result is ever exceptional **before the last step**, the following call gives N by row four. Thereafter N and $V_{e-1}^+$ alternate. Otherwise just bound the last application. Thus the same interval holds for this power with d replaced by $e-1$. This proves the claimed drop.

Now apply $Q(x)$ to $O_d$. A numeral produces a power of $V_d$. A waiting power of a positive operator has at least n calls, enough to consume even $O_{2n-1}$, after which the answer stays safe. A bare answer in $Q(x)$ must be an A tower on a base of level at most $k-1$. For $d>1$ its $V_{d-1}^+$ calculation therefore has lower bound

$$ (d-2)-2(k-1)=d-2k . $$

This proves the claim, including the case $k=0$ where a bare answer is impossible. The bare drop argument also works for $W_{k+1}$ because its parent still has level k.

## Closing a level

Since $U(U U)=A^{[2n]}U$, the first call is

$$ W_{k+1} U=V_{2n} W_k=Q(W_k) V_{2n-1}. $$

There is a saving here. Here we know the argument is precisely $W_k$. Put $l=\max(0,k-1)$. For $k>0$ we have

$$ Q(W_k)=R(T) W_{k-1},\qquad T=A^{[n^3]} W_{k-1}. $$

This is already a product at level l. The first call of T on U gives $Y_{2n}$ applied to the parent of T. Thus $R(T)$ is safe at level l, and the final product is safe as well. In particular any bare answer of $Q(W_k)$ has base level **strictly below l**. At $k=0$ we just have $Q(M)$ numerical.

It follows that the bound on $Q(W_k) O_d$ can use l in place of k. The proof uses only the shape of the product answer. An ordinary output also stays at level l. In $V_e^{[p]} W_k$ the first step is $Q(W_k)O_{e-1}$. If ordinary, all further steps operate at level l. If exceptional, the next call gives N. Thus we can use l for the whole power as well.

The first $W_{k+1}$ call on U can now leave an exception only at an index $d\ge 2n-1-2l$. On the second call an ordinary answer stays ordinary. On $O_1$ it becomes ordinary too. On $O_d$ with $d>1$ we get $V_{d-1}^+ W_k$. The bound for a power therefore gives

$$ 2n-3-4l\ \le b\le\ 2n-3 $$

for any exceptional answer to $R(W_{k+1})$. Finally $R(W_{k+1}^+)$ has at least $2n$ calls, so the bare drop absorbs any exception and the result is safe. Indeed after two calls any residual index is at most $2n-3$, requiring at most $n-1$ further copies with at least $2n-2$ available. We can add $W_{k+1}$ whenever $2n-3-4l\ge3$. Thus the conditions hold through level $(n+1)/2$. The next W still acts on every safe input of the previous level, including M, proving the stated extra level.

## A sufficient test at arbitrary levels

Under the same induction hypotheses, **any level** can be added if $Q(W_k)$ is numerical or a waiting power. In the numerical case the first $W_{k+1}$ on U gives $V_{2n-1}^+$. The second gives $V_{2n-2}^{[p]} W_k$. The very first copy produces $V_{2n-3}^+$ by the same numerical hypothesis. The next gives N, and the remaining odd number leaves $V_{2n-3}^+$. In the power case there are already enough copies in the first call to absorb the exception. More generally, if $Q(W_k)$ is a bare A tower based on $W_a$, we can use $l=a+1$ for both estimates regardless of k. The insight is that only the level of that **particular return** can make the bound deteriorate. We have no uniform estimate of it for arbitrarily large k.

The [prover](../descent637.py) generates the actual sets allowed by these rules. At the first excluded level it allows $V_1^+$ in the second call. This is a failure of the estimate. No concrete occurrence has been proved. That index is dangerous because its parent is U, so the extra call that absorbs $E_e$ no longer applies. A useful next test would retain which bare towers can actually occur on the **last** step of a power.

~~~sh
python3 -B descent637.py
python3 -B -m unittest test_descent637
~~~

There are 697,000 product checks across all odd inputs from 3 through 101. The [tests](../test_descent637.py) include a deliberately insufficient countdown budget and the boundary where the proof must refuse. The height induction and the extension to all odd n are handwritten. This gives no whole-source verdict.
