# 592. One address bit per program bit, after a fixed cost

[Survey of universal programs](530-enumerators.md) · [90-bit simulation theorem](586-shortfold.md) · [Address compiler](../short586.py) · [Arithmetic checks](../enumerators530.py) · [Replay](530-replay.txt)

An enumerator can put a program anywhere it likes. Even a theorem saying that every program appears infinitely often leaves room for tremendously wasteful addresses. The stronger property of the swapped 90-bit enumerator lets us keep the cost of a **fixed interpreter** separate from the cost of the program it runs.

## The machine and the budget

~~~text
I x       = x
K x y     = x
S x y z   = x z (y z)
G g t x   = g (g t (x S K)) (λa.a x)
W n       = n G n I n
~~~

Expand literally. The input is $C_n=\lambda f x.f^{[n]}x$. Use untyped β conversion without η and full normal order. A score j requires the literal normal form $C_j$ up to renaming. All other outcomes, including divergence, are ignored. Define
$$
D_T(k)=\max\bigl(\{-1\}\cup\{j:\exists n<2^k,\ T\,C_n=_\beta C_j\}\bigr).
$$
Here k budgets the **binary address**, including zero at budget zero. When comparing two machines we keep each machine fixed. We never charge the exponentially larger unary expansion of an address against k.

**Theorem.** For every fixed closed Church-input program P there is an effectively obtainable constant $c_P$ such that
$$
D_P(k)\le D_W(k+c_P)\qquad(k\ge0).
$$
In fact every single computation of P, including its nonnumerical results and its failures, is represented within that budget.

**Proof.** The [indexed compiler](586-shortfold.md#compiling-a-whole-progression) gives $0<a<b$ such that $W\,C_{a+bj}=_\beta P\,C_j$ for every $j\ge0$. If $j<2^k$, then
$$
a+bj\le a+b(2^k-1)<b2^k\le2^{k+\lceil\log_2 b\rceil}.
$$
Take $c_P=\lceil\log_2 b\rceil$. The equality preserves both existence of a weak head and existence of a full normal form, as well as every literal numeral score. Taking the maximum proves the inequality. ∎

For example, the indexed compiler on the SK spelling AASKK of the identity gives $b=5\cdot2^{987540}$ and $c_P=987543$. A 20-bit input index therefore needs at most 987,563 address bits in that implementation. A 21-bit index needs at most 987,564. The constant dominates this example. The extra cost per additional bit is the interesting quantity.

## From arbitrary binary words to Church inputs

Let M be any fixed partial computable function from finite binary words to natural numbers. Give it a whole word with its length known. Prefix it with a one before reading it as an integer, so $j(w)=[1w]_2$.

| Word w | Integer j | How to recover w |
|---|---:|---|
| Empty | 1 | Remove the one in 1 |
| 0 | 2 | Remove the first one in 10 |
| 00 | 4 | Remove the first one in 100 |
| 01 | 5 | Remove the first one in 101 |
| 1 | 3 | Remove the first one in 11 |

Choose a fixed Church-input program $P_M$ that decodes j, simulates M and produces the literal numeral for its result. On undefined inputs use a simulation that stays in head recursion. This is the usual λ-representation of a partial computable computation. It may inspect the data as syntax, with no need for the normal form of M itself. The case $j=0$ is unused.

Apply the theorem to this **one** program. For every word w the address $a+b[1w]_2$ has at most
$$
|w|+1+\lceil\log_2 b\rceil
$$
bits. On that address W produces exactly the corresponding numeral if M returns, and has no weak head otherwise. This is a computable, injective translation. The constants depend on M alone.

One way to express the conclusion is to use plain description length. Let $C_M(x)$ be the minimum length of a word on which M returns x. Fix the partial machine that interprets its whole binary input as n, with the empty word denoting zero, and runs W on $C_n$. It returns j only on a literal numeral $C_j$. Denote its minimum description length by $C_W(x)$. Then
$$
C_W(x)\le C_M(x)+1+\lceil\log_2 b\rceil
$$
for every x in the range of M. This is the optimality property for **plain** descriptions. The word boundary is supplied. Prefix-free descriptions, parsing a BLC stream and preserving runtime are separate requirements.

## The consequence for closed BBλ

Write $B(t)$ for the largest unshared BLC size of the β-normal form of any closed source of at most t bits, starting at zero if none normalizes. Fix M as follows.

1. Parse the entire word as one closed BLC source. Return zero on malformed words, including the empty word.
2. On valid input, simulate normal order on syntax, continuing under lambdas.
3. When a normal form is reached, count its unshared BLC bits and return that number.

Every normalizing closed term contributes, whatever shape its normal form has. An input without a normal form never finishes the simulation. The maximal output of M on words of length at most t is exactly $B(t)$. The previous translation therefore gives a fixed c with
$$
\boxed{B(t)\le D_W(t+c).}
$$

The [compressed Church numerals in report 530](530-enumerators.md#a-quantitative-bridge-to-lambweh) give the converse bound
$$
5D_W(k)+6\le B(5k+171).
$$
The two directions have different costs. Only the first has coefficient one here. The proof of the first also applies to the [98-bit source](583-relay.md) because it too has indexed simulation. [The other 90-bit source](587-extension.md) cannot use this particular progression theorem. Its best possible address overhead remains a separate question.

## What was checked

Run **python3 -B enumerators530.py**. The checker uses the actual progression for the identity to test the word encoding, decoding and bit bound on all 511 words through eight digits, including leading zeroes. It also checks the separate compressed-numeral construction in the opposite direction. [Report 587's replay](587-replay.txt) covers the underlying lambda controller and address arithmetic.

The general result is a mathematical corollary of the simulation theorem. We have not emitted a full BLC normalizer as the fixed Church program or computed its particular c. The identity example gives no estimate of that constant. The inequalities establish neither a comparison at equal small budgets nor a speed bound.
