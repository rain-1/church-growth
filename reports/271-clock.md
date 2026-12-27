# Two enormous clocks stop at the same small obstruction

The two [42-bit candidates](../results/demand-race.csv) turned out to compute **exactly the same partial function**. They agree on all successful inputs. Every input from three onward diverges before the first lambda. Changing just the first operand of the update gives a different partial function with an infinite numerical domain, an infinite divergent domain and an Ackermannian branch.

Use full β-normalization without η, $M=C_n=\lambda f x.f^{[n]}x$, $I=\lambda x.x$. A divergence below is a deterministic call-by-name weak-head divergence. For $r\ge1$ put
$$
G_r a b=(b^{[r]}a)\,b\,a,\qquad X_0=M,\qquad X_{i+1}=G_r X_i.
$$
Here $b^{[r]}a$ means r nested applications of b to a.

| Row | BLC | Answer at $n\ge2$ | Numerical inputs |
|---|---|---|---|
| 42.338 | `000101010110011000000101011011010110101010` | $r=1,\ X_{n^2} M M$ | $0,1,2$ |
| 42.342 | `000101010101101000000101011011010110101010` | $r=1,\ X_{n^n} M M$ | $0,1,2$ |
| 42.332 | `000101010110000001010110011011010110101010` | $r=2,\ X_n M M$ | $0,2,4$ and every odd input |
| 44.747 | `00010101011001101000000101011011010110100010` | $r=1,\ X_{(n^n)^n} I$ | $0,1$ |
| 44.1749 | `00010101011000000101011001101101011010001010` | $r=2,\ X_n I M$ | $0,2,4$ and every odd input |

For example the first two programs are $\lambda m.m(m G_1)m m m$ and $\lambda m.m m G_1 m m m$. Iterating an n-fold power n times gives $n^2$ copies. Using $M M$ gives a numeral of index $n^n$. Both counts are four at two, where the [common answer](272-last-value.md) is already enormous. Direct β reduction at zero and one gives the input numeral for **all five** sources. In particular $C_0 C_0=I$, so the positive exponent formula is unnecessary at zero.

## The exact phase diagram

For $n\ge2$ the following is a theorem for every positive r and **every height h**, including zero.

| Parity of n | Parity of r | $X_h M M$ numerical exactly when |
|---|---|---|
| odd | odd | $h\le2$ |
| even | either | $h\le4$ |
| odd | even | all h |

In every failing case even $X_h M$ diverges at weak head. We give the proof because the two ways of entering the loop explain how a small change of syntax can turn on an infinite branch.

Write $A=X_1,\ B=X_2,\ C=X_3,\ D=X_4$. Throughout a calculation N denotes any Church numeral of index at least two of the same parity as n. Write $P_T$ for any composition power of T with such a count. Different occurrences need not have the same count. Every positive level forces its operand, since the argument b is at the head. We can therefore follow a demanded subcall under any number of positive levels or trailing arguments. A loop with a paid head contraction at each lap proves divergence by [note 270](270-power-demand.md).

Two useful equations, for $T=X_i$, are
$$
X_{i+1} C_p=T^{[p^r]} C_p\,T,\qquad
X_{i+1}(U^{[s]})=(U^{[sr]}T)\, U^{[s]}\, T.
$$
The second allows $s=1$ for U exposing an abstraction. The first implies that divergence on M propagates to all higher levels.

## What already happens in the first two levels

$A N$ is numerical. Also $A A=(A^{[r]}M) A M$ is numerical, since a numeral acting on A makes a power of A and that power acts on M. Hence every positive power of A acting on A is numerical. The two equations now give
$$
B N\in P_A,\qquad B A\in N,\qquad B P_A\in N.
$$
For the last two, $(A^{[sr]} A)$ is numerical. The remaining operands turn this into a positive power of A applied to A. These facts settle the first three heights after supplying both final operands.

For **odd r** consider the call
$$
A B=(B^{[r]} M)\,B\,M .
$$
B alternates between numerals and powers of A. Thus the parenthesis reduces to a positive power of A. Its application to B demands $A B$ again. On **odd n** the expression $C M=(B^{[n^r]}M) B$ immediately enters this loop. This proves the first line of the table.

## The extra two heights at even n

Take n even. B sends N to $P_A$ and back. Thus $C N\in P_B$. We next prove $B B\in P_A$ in both cases.

* For odd r, $B^{[r]}A$ is numerical. Then $B B=(B^{[r]}A) B A$ is an even power of B acting on A, hence in $P_A$.
* For even r, $A B=(B^{[r]}M) B M$ is numerical since the last action is an even power of B on M. Now $B^{[r]}A$ is in $P_A$. That power applied to B is numerical, so the final A gives $P_A$.

Consequently $P_B B$ is numerical by alternation. For $s$ positive even,
$$
C(B^{[s]})=(B^{[sr]}B)\,B^{[s]}\,B\in N.
$$
The first parenthesis is numerical, and the last action is again an even power of B on B. Thus C swaps N and $P_B$. It follows that $D N\in P_C$ and both $C M M$ and $D M M$ are numerical.

At height five we must evaluate $D^{[n^r]}M$. Already the second action requires $D P_C$, hence $C C$. There are two ways to fail.

* **Odd r.** $C C$ forces $C B=(B^{[r]} B) B B$. The first parenthesis belongs to $P_A$. Its next operand forces the old $A B$ loop.
* **Even r.** $C A=(A^{[r]} B) A B$ is numerical using $A B\in N$. Hence $C^{[r]} A\in P_B$ and
  $$B C=(C^{[r]} A) C A$$
  demands $B C$ again. To reach it, observe $C B=(B^{[r]} B) B B\in N$, so $C^{[r]}B\in P_B$. Therefore $C C=(C^{[r]} B) C B$ forces precisely this loop.

This proves the second line. In particular the first failure of row 332 is at **six**, since it uses h equal to n and the odd branch below never fails.

## The surviving branch at odd n and even r

A positive block of level j means a single $X_j$ or an odd composition power of at least three copies. A numeral has level zero. The following table gives one application of $X_i$ for $i>0$.

| Operator | Numerical operand | Positive odd level j | Positive even level j |
|---|---|---|---|
| i odd | N | N | $P_{X_{j-1}}$ |
| i even | $P_{X_{i-1}}$ | N | $P_{X_{i-1}}$ |

All outputs are strictly below the larger input level. A long power of an odd level gives N on every input, since even an initial positive result has odd level and a second action gives N. An even level alternates between N and powers of its predecessor from then on.

Here is a well-founded verification. At maximum height h first construct the new row on lower operands. All ingredients have smaller heights, so earlier calculations suffice. Then construct the right column at h, handling odd left heights before even ones. For a numerical operand use $X_i C_p=X_{i-1}^{[p^r]} C_p\,X_{i-1}$. At $i=1$ use arithmetic. At even i the preceding odd level preserves N. At odd $i>1$ the odd count of actions of the preceding even level gives a long power of the odd level $i-2$, which sends the last operand to N.

For an operand $V=X_j^{[s]}$ of positive height set $T=X_{i-1}$, allowing $s=1$. Evaluate
$$
(X_j^{[sr]}T)\,V\,T.
$$
The parenthesis uses an even number of steps. For j odd it yields N. For j even it yields N when T has even level (including zero), and a long power of level $j-1$ when T has odd level. These calls use the lower square or the new row on lower operands.

When the parenthesis is N, the result is a long odd power of $X_j$ acting on T. This gives N for j odd and a long power of level $j-1$ for j even. In the remaining case i and j are both even. The long power of odd level $j-1$ acts on V to give N by the already established odd rows, leaving $N T$. Thus the output has level $i-1$. This proves the table. Both possible answers to $X_h M$ become numerical on the last M.

[`power_colours.py`](../power_colours.py) independently discovers the coarser table of **colours**, forgetting the exact positive odd level. It proposes the colours from a finite square, then checks every permitted child and operand colour, distinguishing levels at the current maximum from lower ones. A single level must always return below that maximum. An application on a top operand can appeal only to earlier left colours. A long power verifies its first three actions and stability under two more. The odd-first order succeeds, and the opposite order fails. The induction, rather than the extent of the sample, justifies the infinite branch.

## The two identity probes

$X_{i+1} I=X_i I X_i$, so $A I=M$, $B I=M A\in P_A$. For odd r, $C I$ forces $A B$ at either input parity. For even r and even n, $C I\in N$ and $D I\in P_C$. Then $X_5 I$ demands $C D$, which demands $D B=(B^{[r]} C) B C$, entering the $B C$ loop. Divergence propagates by the identity equation. For even r and odd n, the application table shows that $X_i I$ alternates between N at odd heights and long powers of the preceding odd level at positive even heights. Either accepts the final M. These statements give the two 44-bit domains above.

## How fast are the infinitely many successes of row 332?

Use [the hierarchy of note 167](167-landmarks.md). At odd inputs $n\ge3$, the output index u satisfies, for some fixed positive integers a and b,
$$
F_\omega(n)<F_{n+1}(n)<u(n)\le F_{a n+b}(n)
$$
on the odd tail. In particular these successes outrun every primitive recursive function, but the [33-bit champion](39-diagonals.md) eventually beats them.

For the lower bound fix n. For each odd j write $X_j C_x=C_{f_j(x)}$ on odd $x\ge3$. We prove $f_j(x)\ge F_{j+1}(x)$. At one the answer is indexed by $n^{x^{n^{x^2}}}$, larger than $F_2(x)=x2^x$. Put $O=X_j$, $H=X_{j+1}$. Then
$$
H C_x=O^{[m]},\qquad m=f_j^{[x^2]}(x)\ge F_{j+2}(x).
$$
A second H action gives $(O^{[2m]}O)\,O^{[m]}\,O=O^{[pm]}O$ with $C_p=O^{[2m]}O$. Here $O O$ is numerical by the odd column. Each subsequent O increases the index, so the two-step action on numerals is at least $F_{j+2}$. All indices stay odd and at least three.

Now $X_{j+2} C_x=H^{[x^2]} C_x\,H$. The first $(x^2-1)/2\ge x$ pairs raise the numerical index to at least $F_{j+3}(x)$. The last H makes a power of O of at least that length. Applied to H, its first two copies give a numeral by the odd row, and all remaining copies increase the index by at least one. This proves the induction. Take $j=x=n$ and supply the last M, which strictly increases the index.

For the upper bound keep the exact index or power count in every table entry. The three stages per height used above each require a fixed number of arithmetic operations, composition and counted iterations of already available routines. This is a fixed recipe per stage independent of the height. A previously available bound $F_k(z)$ on all data and calls, with $k\ge3$ and $z\ge3$ covering the inputs, pays for z such calls by $F_{k+1}(z)$. A fixed number of successive subrecipes is absorbed by another fixed increase of k. Computed counts are evaluated first and included in the running bound. Thus each stage costs at most a fixed number of extra finite rows, giving the linear index bound at height n. See [the level accounting](84-ceiling38.md). The 33-bit champion builds $n^n$ levels with base $x^n$ and each next level iterating the old one at least x times from x, so its index exceeds this linear-level ceiling eventually.

```sh
python3 power_colours.py
python3 -m unittest test_power_demand.Power.test_identification test_power_demand.Power.test_thresholds test_power_demand.Power.test_induction
```

The finite checks include exponents r from one through eight and earlier independent evaluation at the small successful heights. The exact height laws and growth comparisons use the handwritten inductions above. These functions fail strict numericality even when they have infinitely many numerical answers.
