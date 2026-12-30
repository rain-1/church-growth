# 591. Two independent computations at the same address

[Compiler](../duet591.py) · [Component tests](../test_extension587.py) · [Counting pairs](583-relay.md) · [Counting zeroes](586-shortfold.md) · [Separation](587-extension.md) · [Replay](587-replay.txt)

The two 90-bit enumerators differ only in the positions of two arguments. How closely do their normalization domains have to agree? We can prescribe both domains independently on a **single** arithmetic progression.

Use pure untyped β conversion, without η. Supply a Church numeral $C_n=\lambda f x.f^{[n]}x$ as the only input. Weak-head evaluation stops at the first exposed lambda. Full normalization uses normal order. Expand all definitions literally for the indicated costs.

~~~text
I x       = x
K x y     = x
S x y z   = x z (y z)
G g t x   = g (g t (x S K)) (λa.a x)

U n       = n G I n n         90 bits
W n       = n G n I n         90 bits
V n       = n G I n n n n     98 bits
~~~

**Theorem.** For any two closed lambda terms P and Q, we can compute $0<a<b$ such that at **every** $n=a+bj$, $j\ge0$,

$$
\begin{aligned}
V\,C_n &=_\beta P\,C_j,\\
W\,C_n &=_\beta Q\,C_j,\\
U\,C_n\text{ fully normalizes}&\iff P\,C_j\text{ fully normalizes}.
\end{aligned}
$$

The original U always exposes two lambdas on this progression. P and Q need not be solvable. In particular any ordered pair of computably enumerable sets occurs as the two full-normalization domains of U and W on a common progression. Take P and Q to simulate the respective recognizers on j, returning I on success and staying in head recursion otherwise.

For example, one can arrange that U fully normalizes exactly on the even entries and W exactly on the odd entries. Choose P and Q to flip a Church boolean j times, then select I and a head loop in opposite orders. Or let P be a universal halting test and Q always return zero. The same addresses now give a fixed numerical answer in W and an undecidable full-normalization problem beneath the lambdas of U.

## A difference of one versus n

Use $Z=C_0$, $N=C_n$, $L x=x S K$ and $D x=\lambda c.c x$. The depth-n path i is its n-bit binary spelling from N, taking L at zero and D at one. Write $x_i$ for its value, $m=n+2$, and restrict to $n\equiv4\bmod10$, $n\ge14$. As in [552](552-fold.md#the-fold-still-chooses-a-program) and [586](586-shortfold.md#the-power-at-every-leaf), the two folds reach exactly the same selected leaf. They supply different stacks.

| Source | What the selected leaf receives |
|---|---|
| U | One Z, then $x_{m+1}=D y$, then the ordinary remaining leaves |
| V | The same, followed by two copies of N |
| W | n copies of Z, then the resulting operator is iterated n times on $x_{m+1}=D y$ |

In W the fold continues with one power per later leaf. These reductions rely only on $x_0=K$ and $x_1=D Z$, so they hold with arbitrary code at the selected leaf.

Use a counter $A_i$ with the following equations, realized by self-application as in [586](586-shortfold.md#one-neighbour-two-different-tolls).

~~~text
Aᵢ b        = b Hᵢ Aᵢ₊₁
Hᵢ          = even(i) fastᵢ (λy v.scan)
even(i)     = i (λp x y.p y x) K
~~~

The index i is a Church numeral. Put $A_0$ at the selected leaf. Since $A_i Z=A_{i+1}$, the old fold sends $A_1$ to the next leaf and the swapped fold sends $A_n$. The first counter is odd. The second is even. This single parity test suffices to tell the two machines apart.

## The odd branch

With one Z already consumed, $A_1(D y)=H_1\,y\,A_2=\mathrm{scan}$. The unexamined leaves now begin at the even index $m+2$. They form $k=2^{n-1}-(n+4)/2$ pairs $(L z,D z)$, each with a common parent. Take scan to be $T(u,Z)$ from [583](583-relay.md#the-two-marker-calculation). In full,

~~~text
R r u t a b = b (K K) (λx.x x u (succ t)) (u I t) r
T(u,t)      = R R u t
~~~

Each real pair advances t once because $(D z)(K K)=K$. Thus U returns $T(u,C_k)$. In V the two extra copies of N select $u I C_k$ because $N(K K)=K K$. The suspended normal term u from [583](583-relay.md#why-the-original-root-reflects-full-normalization) yields $P\,C_j$ when given I and $C_k$. It recovers n as one plus the bit length of k, then obtains j by the common address decoder below. In U the only possibly nonnormalizing operand under the bound head is the same $u I C_k$. The unused branch containing Q disappears before that head is exposed.

## The even branch

Use the fast handler of [586](586-shortfold.md#one-neighbour-two-different-tolls) with target Q. It ignores both y and the suspended next controller. It returns $Q\,C_j$ under $2^n+n-6$ erasers $E z=K z$. In the iteration $A_n^{[n]}(D y)$ each of the remaining $n-1$ applications of $A_n$ removes two erasers, since $A_n$ supplies two arguments to its input. Even the test of parity need never be evaluated in those applications. This leaves $2^n-n-4$ erasers, exactly one per subsequent fold step. The final result is $Q\,C_j$.

## One address for both

The [compiler](../duet591.py) first assembles the single closed controller including both handlers. The [common suffix method](583-relay.md#compiling-the-leaf) encodes it by a reset followed by SK instructions, obtaining a word w of length d. Append d copies of the five-digit identity 11100 to w. Write v for the value of the resulting $6d$ digits, and choose $q\in\{0,\ldots,4\}$ so $q2^{6d}+v\equiv1\bmod5$. Use
$$
a=q2^{6d}+v-2,\qquad b=5\cdot2^{6d}.
$$
Both decoders begin with two copies of $n+2$. While the first ends in 11100, shift the first right five places and the second six. Since w cannot end in 11100, this leaves $5j+q$ in the second register. Floor division by five gives j. Neither handler has to know the length of the other.

## Checks and limitations

~~~sh
python3 -B duet591.py --check
python3 -B duet591.py --blc --p 0010 --q 0000110 --index 7 --output address.bits
python3 -B -m unittest -v test_extension587 test_relay583
~~~

The example chooses P equal to I and Q equal to K. At entry seven, V returns $C_7$ and W returns $\lambda x.C_7$. U fully normalizes. With the default SK spellings AASKK and K the first address has 2,423,881 binary digits and the step is $5\cdot2^{2423880}$. The second command translates both inputs by bracket abstraction, which spells K more verbosely. Its first address has 2,425,437 digits and its step is $5\cdot2^{2425434}$.

The checks exercise both branches with divergent alternatives, the exact eraser count, the marked and unmarked pair scans, and the index arithmetic of the full emitted progression. This is a mathematical proof with component tests. It does not evaluate these immense inputs end to end. In particular this gives two independently prescribed **domains** for the 90-bit sources. The direct pair of results uses V and W. The limitation on the old 90-bit root in [587](587-extension.md) still applies.
