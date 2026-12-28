# 350. An independent replay of the 87 bits

> **Update.** [379](379-feedback.md) gives a Lean proof that the 87-bit program beats the 82-bit entry via the 83-bit program. [374](374-fourth.md) covers the separate comparison with 90. The audit below records the earlier handwritten argument.

**Result.** With full β-normalization, no η, and unshared BLC output size, the following closed term gives a larger normal form than the 82-bit program in the [BBλ table](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions). The comparison uses the actual programs. A new implementation checks the finite part of the proof.

~~~text
(λm.m m m (λg a b y.y g g a b y) m m m m) (λf x.f(f x))
010001010101010101101010000000000101010101101111011110111011010101010100000011100111010
~~~

Write p for its output index. In the [conventions of 345](345-klammer.md), put

$$
 J=V_{11}(1:14\,;\,\omega^{14}\cdot13),\qquad \alpha=J\cdot15.
$$

Then the lower bound is

$$
 p\ \ge\ 2^{F_\alpha(4)},\qquad
 \mathrm{BB}_\lambda(87)\ \ge\ 5\cdot 2^{F_\alpha(4)}+6.
$$

The simpler choice $L_{11}\cdot15$ in place of $\alpha$ also works by a separate projection. [351](351-collapse.md) locates both indices below $\Lambda$ and hence below Bachmann–Howard. This says nothing about an upper bound on the computation.

## What was already known

[Patcail's discussion, final page](https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/export?format=pdf#page=26) already asks about the two-copy operator in the **61-bit function** $D=\lambda m.m\,H\,m\,m\,m\,m$ with $H=\lambda g a b y.y\,g\,g\,a\,b\,y$. [Tromp's example](https://codegolf.stackexchange.com/a/295110) and [BO.lam](https://github.com/tromp/AIT/blob/master/fast_growing_and_conjectures/BO.lam) give context for the three-copy variant. We credit that prior work. What we offer is a termination argument, an ordinal lower bound and a checkable use of two copies at a particular closed budget.

The 94-bit neighbor has three occurrences of g in the body of H. Deleting the application of one index 4 saves $2+5=7$ bits. The extra cost over D is eight bits for the two extra clock applications of m and eighteen for the outer application and its argument. The wiki table inspected jumps from 82 to 90. Its 90- and 94-bit descriptions are lower bounds. We establish neither a comparison against those programs nor priority among all programs of size at most 87. The claim is a candidate lower bound.

## Recover the computation from the bits

Let $M=C_2=\lambda f x.f(fx)$, $X_0=M$, $X_{j+1}=H X_j$. The clock $(M M)M$ reduces to $C_{16}$ since $C_a C_b=_\beta C_{b^a}$ for positive indices. This leaves $X_{16} M M M$. [340](340-paths.md) proves that this normalizes to a literal Church numeral. A numeral of index p has two binders, p applications, p occurrences of index two and one index one, hence $5p+6$ bits.

[verify_87.py](../verify_87.py) starts with the published literal. It imports no project modules. It checks scope, exact exhaustion, length and the operator, then uses capture-avoiding substitution on one-based indices. It normalizes the clock and a test of the copying rule on two free variables. From here on it keeps applications as pairs. In the trace below **an integer j means the atom $X_j$**, so 0 means the numeral two. Juxtaposition associates left. Write $a^{[r]}b$ for r nested applications of a to b.

The exact moves at the head are

~~~text
0 A B Y        =β A (A B) Y
(j+1) A B Y    =β Y j j A B Y
~~~

The two inequalities we use come from [342](342-projection.md). In any context we can prune subtrees and decrease labels, preserving the root, edges and child order. In application notation the children of an operand are the successive operators applied to it. We may also replace a positive head applied to A, B and Y by $(A^{[r]}B)Y$ for $1\le r\le2^{\nu(Y)}$. Here $\nu(V)$ counts saved outer applications in the observation $V M M M$. Every Y has $\nu(Y)\ge\nu(M)=4$. This guarantees **sixteen** copies in every such replacement, called a fan. The checker allows no more than sixteen in the launch. These moves preserve lower bounds. A fan need not be a β reduction to the displayed smaller term.

Here is the whole prefix, with the first two copied operands pruned away.

~~~text
16 0 0 0
15 15 0 0 0
14 14 15 0 0 0
0 13 13 14 15 0 0 0
13 (13 13) 14 15 0 0 0
15 12 12 (13 13) 14 15 0 0 0
~~~

The genuine zero repetition gave only two copies. One 13 survives while its sibling does the work.

## How to spend four fans

Take $2\le h\le13$, $1\le e\le14$, $0\le d\le13$. Define application expressions

~~~text
U = 1 1
R = 1 (U^[e] (h 1))
W = 1 (U^[e] 1)
A = 1 (W^[d] (R 1))
C = 1 (A^[k] 1)
~~~

The next four lines are the targets after each fan and pruning. The budget for the final one is $1\le k$ and $k+1+z\le16$, with $z\ge0$.

~~~text
4 copies          1 U (13 13) 14 15 0 0 0
e+2 copies        1 R 14 15 0 0 0
d+3 copies        1 A 15 0 0 0
k+1+z copies      (0^[z] C) 0 0 0
~~~

1. The repeated 12s can supply a U followed by a disposable 1. The other 13 is still the first child of the 13 at its parent.
2. Keep that first child as h. The repeated U's provide e ones in the entry, a spare 1 and another disposable 1. R is now a compact header at level $h-2$ with position one.
3. Keep the first R intact. In each of the next d copies, remove just h. The result W is the code of $\omega^e$ since it contains e copies of U and a spare. The last two copies supply the spare and disposable again.
4. Keep k copies of the resulting principal item A, one spare and z extra zeros. The list C encodes
   $V_{h-2}(1:e\,;\,\omega^e\cdot d)\cdot k$.

In particular $(h,e,d,k,z)=(13,1,0,1,2)$ reproduces [349](349-closed.md). Changing only the last two parameters to $(15,0)$ gives $L_{11}\cdot15$. Taking $(13,14,13,15,0)$ gives the stated $\alpha$. These are independent choices of pruning. No pointwise monotonicity in the ordinal index is needed. By the barrier argument of [348](348-barriers.md), descent from either sum at 4 visits $L_{11}+1$ and has already taken a predecessor step by then.

## From the finite prefix to the actual answer

[346](346-trigger.md) proves that the code C for an index a has $\nu(C V)\ge F_a(x)$ for $2\le x\le\nu(V)$. We use its base-two extension in [349](349-closed.md). Internal repetitions formerly made by zero use a positive fan with four copies at depth at least three. In a predecessor the spare is two edges below the list. On return the disposable is one edge below a child of that list. Every list being edited is at depth at least one. Variable-size fans use the same waiting siblings and $2^{\max(4,x)}\ge2x+4$. The one true zero repetition in the prefix is outside that induction.

For $z=0$, the final observation is $C M M M$. By [342](342-projection.md) its numeral has index $2^{\nu(C M)}$. Request $x=4$ on $V=M$. This proves the claimed lower bound. For $z=2$, put $Z=M(M C)$. Then $Z M=_\beta C^{[4]} M$, so the four calls starting at 4 provide $F_{a+1}(4)$ in the exponent. Each subsequent request can use the lower bound from the preceding call.

## Comparing the actual 82-bit entry

The [wiki's 82-bit term](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions) is, in named form,

~~~text
(λm.m P m) (λf x.f(f x))
P = λn.n (λk h f y.y k h f y) n n n n
~~~

Thus it returns $P(P(2))$ in index notation. Let $U(x)=F_{\omega^{\omega^\omega}}(x)$. [174](174-third.md) gives the exact recurrence for P and the upper bound $P_-(n)<U(n)$ at $n\ge6$ for the variant replacing the penultimate n by $(n\,n)$.

Here are the details needed to handle the small argument. On the common domain $x\ge2$ write $g_n(x)=x^n$, $A_n f=f^{[n]}$ and use the operators $W_j$ of 174 with clock $n^x$. Then $P(n)=(W_{n-1}(A_n)g_n)(n)$. The seed, iteration count and clock are nondecreasing in n. The operators preserve comparisons between increasing functions above successor and between inflationary, order-preserving operators on them. Indeed at level zero we iterate the operator $n^x$ times, and at the next level we iterate the previous transformation x times. Each iterate dominates its starting point. Induction therefore also gives $W_{j+1}\ge W_j$. This proves that P is nondecreasing on this whole domain, $P(n)\le P_-(n)$ by increasing the seed, and $P(2)\ge g_2^{[2]}(2)=16$. The same comparison for the clock x in 174 gives increasing U. Consequently

$$
 P(P(2))\le P(P(6))\le P_-(P(6))<U(P(6))<U(U(6)).
$$

Now use the projection with $h=2,e=1,d=0,k=1,z=2$. It gives $p>F_{\varepsilon_0+1}(4)$. For $x\ge3$, $F_{\varepsilon_0}(x)\ge U(x)$ since the first step is the tower of x copies of $\omega$, and descent at fixed x visits the tower of height three. Indeed $\omega$ descends to one, and any such descent lifts through exponentiation. A limit exponent steps directly and a successor exponent leaves x copies, of which the last $x-1$ can be stepped away. A fixed-argument descent never increases the row value. The first of the four calls at 4 already exceeds 6, two more therefore beat $U(U(6))$, and the fourth increases the result again. This proves the strict comparison of output indices and hence of sizes.

## Replay and limits

~~~sh
python3 -O verify_87.py
python3 -O hydra_87.py
python3 -m unittest test_hydra_87 test_hydra_klammer test_hydra_veblen test_hydra_programs test_gamma
~~~

The [cross-checks](../test_hydra_87.py) reconstruct the 82-bit term, reject all 87 single-bit mutations of the candidate, compare the two implementations on 1,440 choices of label, number of summands and extra zeros with the original header, and check 196 choices of entry and tail with 15 summands. These two sets overlap. They also test local ordinal edits with the [base-two compiler](../hydra_87.py) on both sums and 250 seeded examples at requests 2, 3 and 4.

The independent implementation stops at the finite projection and takes the pruning and fan results as lemmas. The termination proof, ordinal simulation and comparison are handwritten. No full normal form was constructed, and no Lean certificate or independent external review is claimed.
