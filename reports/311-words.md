# 311. The last letter of the 47-bit program

> **Sharper two-copy result.** [Note 314](314-cut.md) narrows the interval to $G_j(2n-1)<p_{j+1}(n)<G_j(2n)$ for $j\ge3$, $n\ge16$ and $G_j=F_{\omega^j\cdot2}$.

The self-application in [note 186](186-polymorphic.md) admits an exact first-order evaluator. It answers a question left open by [the tower bound](309-projection.md). **The 47-bit program eventually loses to the hyper-Ackermann diagonal**, hence also to the ordinary $\varepsilon_0$ diagonal. The quadratic clock in the 81-bit comparison is no longer needed.

~~~text
00010101011000000001010101101110111011010101010
H g a y = y g g a y
P m     = m H m m m
~~~

Use full β-normalization without η and $M=C_n=\lambda f x.f^{[n]}x$. Put $X_0=M,\ X_{i+1}=H X_i$, so $P M=X_n M M$. Write $p_i(n)$ for the literal output index of $X_i M M$. Use [our x-fold successor convention](167-landmarks.md) and define

$$
G_j(x)=F_{\omega^j\cdot 2}(x),\qquad J(n)=F_{\omega^\omega}(n)=F_{\omega^n}(n).
$$

For $n\ge16$ and **every** $j\ge2$,

$$
p_{j+1}(n)<G_j(2n+1)<G_j(G_j(n))<F_{\omega^{j+1}}(n).
$$

[Note 312](312-double.md) supplies the other side, $G_j(n)<p_{j+1}(n)$. The proof here also gives numericality for a much wider family. The words can have arbitrary length, and the letters can occur in any order.

## An exact rule for application

Fix $n\ge1$. A nonempty word $u=i_1\ldots i_k$ represents the **right-associated** term $X_{i_1}(X_{i_2}(\cdots X_{i_k}))$. Letters are natural numbers. Write $j^a v$ for concatenating a copies of the letter j before the word v. In this notation $0$ means M. In an ordinary product $U V$ of lambda terms the association convention is still to the left.

**Word theorem.** When u ends in j, applying u to any word v gives, up to β, the word

$$
u\star v=j^{A(u,v)}v
$$

for a positive integer $A(u,v)$. The entire effect of the operator is to prepend copies of its **last** letter. All the other letters control the number of copies. That number can depend on v.

Here is the algorithm. We will prove that every recursive call descends before relying on the equations.

* A single letter gives count 1.
* If u begins with zero and has at least two letters, write $u=0^k w$ with k as large as possible leaving w nonempty. Start $a=0$. Exactly $n^k$ times replace a by $a+A(w,j^a v)$. Return the last a.
* Otherwise write $u=i w$ with $i>0$ and w nonempty. Put $l=i-1$ and let h be the last letter of v. Evaluate these four calls in order.

$$
\begin{aligned}
a&=A(v,l),\\
b&=A(h^a l,l),\\
c&=A(l^{b+1},w),\\
A(i w,v)&=A(l^c w,v).
\end{aligned}
$$

To see the last rule, $X_i W V=(V X_l X_l) W V$. The first two calls give the word $l^{b+1}$ for the parenthesis. The third gives $l^c w$ for the result on W. The last supplies V. The zero rule uses $M W V=W^{[n]} V$, and nesting k zeros raises the repetition count to $n^k$. Each repetition prepends more j's, explaining the sum of the counts. These verifications prove the theorem by well-founded induction once we establish descent.

Here and below the same letters also denote their one-letter words. For example with $n=2$, $A(1j,0)=16$ for every j. On the slightly longer operand $00$ the count is 65,536. The first is the action of $X_1 X_j$ on $C_2$, the second its action on $C_4$.

## The ordinal that ignores exactly the right copies

Give the last letter t of either word weight $B(t)=\omega^t$. Each earlier letter has weight

$$
L(0)=0,\qquad L(t)=\omega^{t-1}\cdot 2\quad(t>0).
$$

Use **natural sum**, adding coefficients of equal powers without losing any term. Add all the weights with two adjustments.

1. In the **second** word discard the weight of the entire initial run of j's, where j is the last letter of the **first** word. Never discard the endpoint.
2. Add one if the first word has more than one letter and starts with zero.

Call the result $\rho(u,v)$. The free run is essential. A single iteration can put arbitrarily many high letters there. They are free only while the matching endpoint remains available to account for them.

For the zero rule all new copies are free. The removed zeros had zero weight and the extra one disappears. For the other rule we have $L(i)=2$ copies of $B(l)$, and $B(t)$ strictly dominates every finite sum of copies of $L(t)$, even at $t=0$. Here are all four decreases.

| Child | Why its rank drops |
|---|---|
| $(v,l)$ | The h endpoint stays. The disappearing j endpoint covers all the previously free j's in v. One copy of $B(l)$ pays for the new endpoint. There is still a second copy and a strict saving at j, enough even for the possible new unit. |
| $(h^a l,l)$ | Both copies of $B(l)$ pay for the two new endpoints. The old h endpoint covers the a copies of $L(h)$. The old j endpoint also disappears, enough for a possible unit. |
| $(l^{b+1},w)$ | The j endpoint stays and the interior of w cannot become more expensive. The two copies of $B(l)$ pay for one l endpoint and b copies of $L(l)$ with a strict saving. The h endpoint also disappears. |
| $(l^c w,v)$ | Both endpoints and the free run stay fixed. The removed $L(i)$ dominates c copies of $L(l)$ even after adding a possible unit. |

Thus every call strictly decreases a polynomial ordinal below $\omega^\omega$. The proof allows **arbitrary positive** lengths a, b and c. Only estimates on the actual lengths can convert this termination argument into a growth bound.

## Reading out a number

Every application tree on the $X_i$ now reduces by the word theorem to one word W. Set $j=\operatorname{last}(W)$ and compute $a=A(W,0)$ and $b=A(j^a0,0)$. Then $W M M$ is represented by $0^{b+1}$. By $C_n C_z=C_{z^n}$ this is a literal numeral of index

$$
n^{n^b}.
$$

This proves existence of a full normal form by confluence, including at one. At zero the general word theorem is not needed. Directly $P C_0=C_0$. An intermediate word need never be fully normalized in isolation.

## How much work can the recursion hide?

We bound the **numbers returned**, with no assertion about the running time of a particular interpreter. For $x\ge\max(16,n,|u|,|v|)$ we claim

$$
A(u,v)\le F_{8\cdot\rho(u,v)+6}(x).
$$

Multiplication by eight is on the **left**. It changes only the finite part of an ordinal polynomial. Recall [the coefficient test](183-copy.md). For $\alpha<\beta$, $F_\alpha(z)\le F_\beta(z)$ when every finite coefficient of $\alpha$, including those inside exponents, is smaller than z. We also use increase in the numerical argument.

Here j may be much bigger than n, so it matters that the estimate is independent of the largest letter. For $\alpha<\beta<\omega^\omega$, bounds on the **multiplicities alone** suffice. At a limit $\lambda=\gamma+\omega^{e+1}>\alpha$ the branch at z is $\gamma+\omega^e z$. If $\alpha>\gamma$, its remainder has at most $z-1$ copies of $\omega^e$ and smaller powers. Hence $\lambda[z]>\alpha$ regardless of e. Descending at z by this rule and ordinary predecessors must reach $\alpha$. Successors can only decrease the value on descent, since all the functions are increasing above the identity here. This proves the local test and the claimed estimate will use the original x, independently of the size of the letters.

For the induction let $D=F_{8\cdot\rho}$ for the parent. Its rank is at least two, so $D(z)>z^z+100z+100$ for $z\ge16$ by comparison with $F_3$. At a recursive call whose word lengths are at most the current bound z, write $\eta$ for its rank. Then

$$8\cdot\eta+6<8\cdot\rho.$$

The multiplicities of $\eta$ are at most $4z+3$. Those of the child's index are at most $32z+30$. So the induction hypothesis and the local test at $D(z)$ bound the child result by $D(D(z))$. One further D call covers concatenating the indicated words, adding the returned number to a running count and keeping the earlier quantities. For instance the new lengths are at most the old bound plus the returned count plus one.

The positive case uses only four such groups of three calls. In the zero case first allow $D(x)$ for $n^k$ and then three D calls per iteration. Thus $1+3D(x)$ calls suffice for either case. Two iterations of $F_{8\cdot\rho+1}$ already cover this many D calls, since they allow $x+D^{[x]}(x)$. The six spare successors in the claimed bound more than suffice. This proves the estimate by induction on the same rank.

## Where the factor two comes from

$X_{j+1} M M=(M X_j X_j)M M$. The parenthesis is the word $j^{n+1}$. Apply the readout rule twice. For $j\ge2$ the first call has rank and index

$$
\rho=\omega^j+\omega^{j-1}\cdot(2n)+1,\qquad
\theta=8\cdot\rho+6=\omega^j+\omega^{j-1}\cdot(2n)+14.
$$

Put $D=F_\theta$. Its count a is at most $D(n+1)\le D^{[2]}(n)$. The second call $A(j^a0,0)$ has rank strictly below $\omega^j$ since both endpoints are zero. With $z=D^{[3]}(n)>a+1$, its multiplicities after pricing are below $D(z)$ by the preceding calculation. Its count b is at most $D^{[2]}(z)$. Two further D calls cover $n^{n^b}$. Thus the index is strictly below $F_{\theta+1}(n)$.

At $2n+1$ the first branch of $\omega^j\cdot2$ is $\omega^j+\omega^{j-1}\cdot(2n+1)$. This exceeds $\theta+1$, whose multiplicities are at most $2n$. The local test proves the desired upper bound $G_j(2n+1)$. Since $G_j(n)>2n+1$, two calls at n exceed this bound. Finally the successor row above $\omega^j\cdot2$ already allows n calls, and its index is strictly below $\omega^{j+1}$ with multiplicities at most two. This proves all the inequalities at the beginning of the note.

## Replay

~~~sh
python3 word47.py --audit
python3 -m unittest test_word47
~~~

[The evaluator](../word47.py) checks strict descent on every recursive edge it takes. The independent enumeration of possible call shapes checks 57,120 decreases for words of at most three letters over four levels, with several deliberately arbitrary repetition counts. This experiment is a regression test for the proof.

With a cap the return value is the exact minimum of the count and the cap. Indeed $A(u,v)\ge n^{|u|-1}$ by the same induction. The zero rule sums $n^k$ lower bounds, while in the last positive call c is at least one. In the positive rule an intermediate count hitting the cap forces the next count to hit it as well for $n\ge2$, by this length estimate. At one every count equals one. The final two numerical powers can be capped directly. Without a cap even very small inputs can exceed ordinary machine resources.
