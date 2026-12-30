# 586. A 90-bit direct simulator on arithmetic progressions

[Compiler and checks](../short586.py) · [The 98-bit construction](583-relay.md) · [Original 90-bit fold](552-fold.md) · [Why the 88-bit seed fails](576-selector.md#an-88-bit-fold-with-a-power-at-every-leaf)

The trick is to exchange two arguments. This moves the Church numeral from the starting state into the transition at **every leaf**. Now the selected program receives n copies of zero. It can count to n before encountering any untrusted argument. One predictable neighbour suffices to tell it the count is finished.

~~~text
I x       = x
K x y     = x
S x y z   = x z (y z)
F g t x   = g (g t (x S K)) (λa.a x)

U n       = n F I n n         earlier 90 bits
W n       = n F n I n         new 90 bits

000101010110000000010111100101111011001011000000001011110100111010000011000011011010001010
~~~

Expand the definitions literally. Input $N=C_n=\lambda f x.f^{[n]}x$ is supplied for free. Write $f^{[r]}x$ for r-fold iteration. Use untyped β conversion without η and full normal order for normalization.

**Theorem.** For every closed term P we can effectively compute $0<a<b$ such that

$$
\boxed{W\,C_{a+bj}=_\beta P\,C_j\qquad\text{for all }j\ge0.}
$$

There are also compilers giving the constant answer P or the native answer $P\,C_{a+bj}$, each with its own progression. The equalities include computations with no weak head. In particular W reproduces the chosen program's weak-head domain, full-normalization domain and literal numerical results along the indexed progression. All three are direct statements about the root. The earlier U [reflects full normalization](583-relay.md) at the addresses used by that construction, where its root always has a weak head. The [extension theorem](587-extension.md) shows that U cannot reproduce the constant identity on any whole progression. We can still [program the full-normalization domains of U and W independently](591-duet.md) at the same addresses.

## The power at every leaf

Let $L x=x\,S\,K$, $D x=\lambda c.c\,x$, $Z=C_0$. Obtain $x_i$ by reading i as an n-digit binary word from N, left to right with L on zero and D on one. Define
$$
t_{-1}=I,\qquad t_i=N\,t_{i-1}\,x_i=t_{i-1}^{[n]}x_i .
$$
Then $W N=t_{2^n-1}$. Indeed $F^{[h]}N$ takes an accumulator and a seed and applies this transition over all depth-h descendants in order. At zero this is the definition of N. The step processes the left subtree then the right.

Assume $n\equiv4\bmod10$ and $n\ge14$. As in [552](552-fold.md#the-fold-still-chooses-a-program), $x_0=K$, $x_1=D Z$. Briefly, $(S^{[j]}K)u v$ gives $a_j$ for $a_0=u,a_1=v,a_{i+2}=a_i a_{i+1}$. At $u=S,v=K$ the seventh and eighth terms, counting from zero, are both I. Thus $L^2 N=I$. Further L steps cycle through $I,Z,K,S,\lambda u v.u v u,I$.

Write $E z=K z$. The first two accumulators are
$$
t_0=I^{[n]}K=K,\qquad t_1=K^{[n]}(D Z)=E^{[n]}(D Z).
$$
For any $q\ge1$ and arbitrary v and x we have
$$
(E^{[q]}v)^{[n]}x=E^{[q-1]}v.
$$
The outermost copy ignores the entire inner iteration. Thus each subsequent leaf removes exactly one eraser. This is where the exchange of I and N matters. Starting the accumulator at N too would give $n^{n+1}$ erasers, far too many for the remaining leaves, as [576](576-selector.md) shows.

Put $m=n+2$. We reach
$$
t_{m-1}=D Z,\qquad
t_m=(D Z)^{[n]}x_m=x_m\,\underbrace{Z\,\cdots\,Z}_{n}.
$$
The next leaf has the form $x_{m+1}=D y$ because m is even. We never need to evaluate y.

## One neighbour, two different tolls

Choose an answer $Q_i$ depending effectively on i. We will use $P$, $P\,C_i$ or $P\,(\mathrm{index}\,C_i)$, with index described below. Place the following controller $A_0$ at the selected leaf $x_m$.

~~~text
double t f x = t f (t f x)
succ t f x   = f (t f x)
H i y v      = i double C₁ K (i K Qᵢ) I I I I I I
R r i b      = b (H i) (r r (succ i))
Aᵢ           = R R Cᵢ
~~~

Here i is a Church numeral in the code. $H$ is inlined inside R. The six I operands pay a fixed adjustment, avoiding any subtraction algorithm.

* $A_i Z=A_{i+1}$. The n zeroes give $t_m=A_n$.
* $A_n(D y)=H\,C_n\,y\,A_{n+1}=E^{[2^n+n-6]}Q_n$. Indeed n doublings of one produce $2^n$. The two iterations of K put $2^n+n$ erasers around the answer, then the six operands take six away. Both y and the suspended next controller are ignored.
* $A_n(E^{[r]}v)=E^{[r-2]}v$ for $r\ge2$. The controller supplies exactly two arguments to its input, so both disappear.

Now $t_{m+1}=A_n^{[n]}(D y)$. Reduce the innermost application first, then the other $n-1$. The number of erasers left is exactly
$$
(2^n+n-6)-2(n-1)=2^n-n-4.
$$
This is also the number of unprocessed leaves, since indices zero through $m+1=n+3$ are done. Each remaining **fold** step charges one eraser, as proved earlier. The final accumulator is $Q_n$. This argument uses only finite β conversions, even when $Q_n$ or some discarded leaf diverges. No branch evaluates a hypothetical halting test.

## Compiling a whole progression

We use the [suffix method of 583](583-relay.md#compiling-the-leaf) with the new controller. The first nine digits 111010100 reset any seed to I. Write $A_0$ as $(\lambda x.x x)\,R\,Z$ and use ordinary bracket abstraction without η to produce its prefix SK tree. Each symbol appends the following word, with its operation on a free value x proved in [552](552-fold.md#rediscovering-k).

| Symbol | Word | Operation |
|---|---|---|
| Application | 1110111101100110111011000011101100 | $\lambda a b.x(a b)$ |
| S | 1101100 | $x S$ |
| K | 1101111011001101110110000 | $x K$ |

Call the result including the reset w of length d. By induction on the tree, w produces $A_0$ from any starting value. Its last symbol is an S or K instruction, so w ends in 00 and never in 11100. Use $s=w$ in constant and native modes. For indexed mode append d copies of 11100, an open identity, giving $|s|=6d$.

Set $\ell=|s|$, $v=[s]_2$ and choose $q\in\{0,1,2,3,4\}$ making $q\,2^\ell+v\equiv1\bmod5$. Then
$$
a=q\,2^\ell+v-2,\qquad b=5\cdot2^\ell,\qquad n=a+bj .
$$
We have $14\le a<b$ because the reset begins with one and w has at least nine digits. These n are even and congruent to four modulo five. The n-bit word for $m=n+2$ ends in s, so $x_m=A_0$ as required.

In indexed mode a fixed lambda expression recovers j. Begin both registers at $n+2$. While the first has low digits 11100, shift it right five places and the second right six. Use $n+2$ iterations with no change after the first failed test. There are exactly d successes because w does not end in 11100. Thus the second register is left at $5j+q$. Floor division by five returns j. The [same lambda implementation](../relay583.py) as in 583 uses Church pairs, parity and integer halves. The decoder is fixed before w is known. This proves all three progression statements.

## Reproduction and limits

~~~sh
python3 -B short586.py --check
python3 -B short586.py --blc 0010 --mode indexed --index 7 --output address.bits
python3 -B -m unittest -v test_relay583 test_fold552
~~~

For the identity AASKK, here are the actual sizes from the [compiler](../short586.py).

| Mode | Result at $a+bj$ | Exponent $\ell$ in $b=5\cdot2^\ell$ | Binary digits of a |
|---|---|---:|---:|
| Constant | I | 12,168 | 12,168 |
| Native | $C_{a+bj}$ | 12,368 | 12,369 |
| Indexed | $C_j$ | 987,540 | 987,543 |

The checks compare the fold with a symbolic expansion, test the two initial leaves and first jump, then exercise the controller and all remaining eraser transitions with small mock streams containing divergent arguments. They validate the arithmetic progression and its decoding separately. The indexed first address has SHA-256 `c68fc8e8b3fd954d33f02935ad16819d3ea561fbab6beb6f54d25cadbb741d83` as ASCII digits without a newline. No one needs to construct the corresponding Church numeral to generate this file.

The proof is mathematical. These finite checks give no Lean verification or end-to-end execution of the million-digit construction. The source matches the 90-bit direct enumeration bound and improves the 98-bit upper bound for direct simulation along progressions. The period is enormous. There is no global minimality or speed claim.
