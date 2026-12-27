# 318. Ten bits to feed back the whole answer

The [81-bit programs](183-copy.md) use the input to choose a very large tower height. For another six bits, an entirely different program beats **every fixed product of the old tree clocks**, even clocks whose source descriptions are arbitrarily long.

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$, $E=F_{\varepsilon_0}$ with $\varepsilon_0[n]=\tau_n$, $\tau_0=1$, $\tau_{j+1}=\omega^{\tau_j}$. A successor row satisfies $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$. We compare literal Church indices. The unshared BLC size of $C_k$ is $5k+6$.

Take P to be the 77-bit copying stack of [note 183](183-copy.md), expanding every abbreviation in place.

~~~text
Z = λx y.y
D = λs y.s y y
G = λc d.c (λs a.d (λh.s h a)) (d d)
P = λm.m G Z D m

87  A = λm.m P m
000101100001010101100000010111000000111100001011110101100110100000100000010111010101010

91  B = λm.m (m P) m
0001011001100001010101100000010111000000111100001011110101100110100000100000010111010101010

91  C = λm.(m m) P m
0001010110100001010101100000010111000000111100001011110101100110100000100000010111010101010
~~~

All three are strict. **For $n\ge6$** their indices satisfy

$$
\boxed{ E^{[n-1]}(n)<a(n)< F_{\varepsilon_0+1}(n)
       <b(n)<c(n)<F_{\varepsilon_0+1}^{[2]}(n). }
$$

More precisely b lies strictly between $E^{[n^2-1]}(n)$ and $E^{[n^2]}(n)$, and c between $E^{[n^n-1]}(n)$ and $E^{[n^n]}(n)$. The entire 77-bit function is run again on its last answer, including rebuilding its stack for that new input. The first restart has already changed what determines the height.

For every fixed tree product in the original construction, the old index is eventually below $E(E(n))$. Indeed the number of layers is bounded by $F_4(n)$ eventually, using [note 173](173-quadratic.md), and $F_4(n)<E(n)$. This also works for the [exact construction](182-epsilon.md). Thus even A wins eventually. It does so for running maxima, since the increasing upper bound absorbs any finite initial record. The same comparison covers the [47-bit family with all fixed copy counts and all product clocks](313-copies.md) already beaten by P.

## The same three placements at lower levels

Substitute these programs for P. Write F for the indicated row, and $F^+(n)=F^{[n]}(n)$.

| P | F | A below $F^+$ | B above $F^+$ | C above $F^+$ |
|---|---|---:|---:|---:|
| [41-bit winner](167-landmarks.md) | $F_{\omega^\omega}$ | 51 | 55 | 55 |
| [54-bit uncorrected program](174-third.md) | $F_{\omega^{\omega^\omega}}$ | 64 | 68 | 68, I at zero |
| [77-bit copying stack](183-copy.md) | $F_{\varepsilon_0}$ | 87 | 91 | 91 |

All unflagged entries are strict. The 51-bit program eventually beats every fixed product clock in the 41- and 47-bit families. The 64-bit program beats both 58-bit programs. The 68-bit B here is different from the [68-bit hydra](315-hydras.md). Their relative growth remains open here.

For any P that returns a positive numeral on every positive input, write

$$
W(P)=\lambda m.[Q_1(m)(\ldots(Q_k(m)\,P)\ldots)]\,m
$$

for any nonempty list of binary application trees of the input. The closed P occurs **once**. With l input leaves across the factors this costs $6+4l$ additional bits. For positive n, each factor has the index obtained by replacing a leaf by n and each application of indices u and v by $v^u$. If q is the product of those indices the result is $p^{[q(n)]}(n)$. This follows by composition of iteration counts. In particular A, B and C have counts n, $n^2$ and $n^n$.

At zero any factor giving Z erases the entire iterated operator, leaving I applied to Z. If every factor gives I, the result is P applied to Z. The linear and square placements therefore repair a failed zero. The power placement preserves it. At one there is exactly one call of P.

## An induction for arbitrary nesting

Use $F=F_\alpha$ with $\alpha$ any of our finite towers or $\varepsilon_0$, plus any fixed finite number of successors. All estimates are on a common sufficiently late tail. The three possible certificates for a seed are

| Sign | Test |
|---|---|
| − | $F(x-2)+2\le p(x)<F(x)$ |
| 0 | $p(x)=F(x)$ |
| + | $F(x)<p(x)<F^{[2]}(x)$ |

For the 77-bit seed, note 183 gives $p(x)>\Phi_{x-2}(x)\ge E(x-2)+2$ by integer increase at fixed height. This argument applies once $x\ge6$. The original 79-bit stack with a discarding continuation has the same two-input estimate. For the other delayed seeds the stronger lower bound $F(x-1)<p(x)$ suffices. The two-call upper bounds for the fast seeds come from [notes 175](175-towers.md), [183](183-copy.md) and [312–313](312-double.md). The variable heights in the stack bounds are eventually smaller than $E(n)$, as above.

For **any** integer q at least one, repeated calls obey the following strict bounds in the two inexact cases.

$$
\begin{aligned}
- \quad & F^{[q-1]}(n)+2 \ \le\ p^{[q]}(n)<F^{[q]}(n),\\
+ \quad & F^{[q]}(n)<p^{[q]}(n)<F^{[2q]}(n).
\end{aligned}
$$

For the first line the first call reaches at least $n+2$. If the current answer is at least $z+2$, the next is at least $F(z)+2$. Thus the delay is paid just once. The other inequalities follow by monotonicity of the **reference function**. No monotonicity assumption on p is needed.

Now replace F by $F^+$. With a single leaf the sign is preserved. For minus use $F^{[n-1]}(n)\ge F^{[n-2]}(n-2)$ to recover the two-unit margin. Otherwise $q(n)\ge n^2$ and the new sign is always plus. In both cases the fast upper estimate holds since $2q(n)<n+F^+(n)$ eventually. This is precisely the number of F calls available in two calls of $F^+$. For the explicit 87- and 91-bit estimates $2n^n<F^+(n)$ already follows from the elementary $F_3$ estimate at $n\ge6$ and the tower comparisons. This proves the displayed bounds and allows the construction to be repeated at any fixed depth.

## Comparing two compiled programs

[The classifier](../successor_growth.py) recognizes the seeds and peels nested applications of W. Each wrapper adds one successor row. For example wrapping A once more with a linear clock gives a 97-bit strict program just below $F_{\varepsilon_0+2}$, beating all three programs above.

* Compare height, then number of successors. A difference of even one successor separates the intervals eventually. $F_{\alpha+1}(n-2)$ exceeds two calls of $F_\alpha$ at n since its first call advances beyond n and enough calls remain. Larger heights dominate this successor by the coefficient test of note 183 at $n-2$, using the defining tower branch for $\varepsilon_0$ when necessary.
* At equal level compare the clocks from outside in. Each product is a monomial in n with a hereditary exponent, by [note 33](33-towers.md). Distinct clocks differ by a factor at least n on a tail. This covers both the two-call allowance and the lost first call in the iteration inequalities.
* With clocks tied, compare the seed signs. Distinct signs are separated by the common F. Identical seeds or two exact seeds give equality on the positive tail. Other ties are left undecided.

To justify moving a distinction outward through equal clocks, each strict comparison uses an increasing unbounded separator, allowing equality on at most one side. Iterate that separator the same number of times on both sides. The strict side stays strict by increase of the separator. These separators also prove the eventual running-record comparisons. Equal tails give equal running records eventually since these functions are unbounded.

~~~sh
python3 successor_growth.py
python3 -m unittest test_successor_growth
~~~

The tests expose the repetition counts under a rigid function variable and check the zero and one reductions and representative comparisons. The results are mathematical bounds with finite checks. No global minimum length or record against all larger program families is claimed.
