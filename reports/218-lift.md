# A single lambda term that advances the Veblen row

A familiar Church numeral iterates a function. What if the function being iterated turns an ordinal operation into one that runs through its fixed points? Here is a construction in which **one and the same closed lambda term** does that job at every finite row. [Note 219](219-rows.md) has the 171-bit source and the races. This note proves the uniform induction.

Use full β-normalization without η and literal Church numerals $C_x=\lambda f u.f^{[x]}u$. All realizations below concern $x\ge2$. The [preceding note](217-descent.md) defines the finite Veblen rows, fundamental sequences, safe paths and canonical operations $V_{i,b}$, with $V_{0,b}=F_b$. Ordinal labels in this note are below $\varphi_\omega(0)$.

~~~text
I = λu.u
f = λd.d I
d₀ = λs y.s y y
G = λc d.c (λs a.d (λh.s h a)) (d I)
P = λs a k d.d (λh.h (d (λy.s (y y) a k d)))
R = λg c.c P g f

g₀ = G
gⱼ₊₁ = R gⱼ
~~~

Define $p(b)=\omega^b$ for positive b and $p(0)=0$. Our target actions are

$$
 B_0(b)=\omega^b,\qquad B_j(b)=\varphi_j(p(p(b)))+1\quad(j\ge1).
$$

**Theorem.** For any finite list of rows $j_1,\ldots,j_m$, start with f and apply $g_{j_1},\ldots,g_{j_m}$ in that order. Apply the result to $d_0$ and $C_x$. The full normal form is a Church numeral whose index is at least

$$ F_{B_{j_m}(\cdots B_{j_1}(0)\cdots)}(x). $$

In particular a single $g_n$ applied to f gives a bound of $F_{\varphi_n(0)+1}(x)$ for positive n. The list and the row numbers can depend on the input. No ordinal is represented as data in the program.

## A lower bound that includes termination

A term realizes an integer x from below when it is β-convertible to some $C_z$ with $z\ge x$. At a function type it must send every such realizer of each operand to a realizer of the indicated result. This recursive definition uses the spaces $A_i$ of [note 217](217-descent.md), with integers at type $-1$. It is closed under β-conversion and weakening the target pointwise. At the end, convertibility to a literal numeral gives existence of that full normal form by confluence.

This one-sided condition is helpful. We never need to order the actual intermediate lambda terms as functions. We compare only the guaranteed outputs of their tests.

There are two sequences of terms, extended by the same rule

$$
 t_{i+1}=\lambda s a.t_i(\lambda h.s\,h\,a).
$$

The first starts at $d_0$, the second at $P_1=P$. By substitution,

$$
\begin{aligned}
 d_i\,s\,a_i\cdots a_1\,y &= s\,y\,a_i\cdots a_1\,y,\\
 P_i\,s\,a_i\cdots a_1\,k\,d &=
 d\,(\lambda h.h\,(d\,(\lambda y.s\,(y\,y)\,a_i\cdots a_1\,k\,d))).
\end{aligned}
$$

In both sequences $t_i(\lambda h.h\,D)=(t_{i+1} I)D$. Write $U_i=P_i I$. The term $d_i I$ realizes $M_i$ from below. At zero its action has index $z^z\ge x+1$. At higher types the actual last numeral supplies $z\ge x$ iterations where the target asks for x. Extra iterations are affordable by inflation. At the bottom the seed z also dominates x.

## An ordinal budget for tests

The base tests use tokens $t_i=d_i$ for $i\ge0$. Write $H_i^*(b)$ for lower realization of $V_{i,b}$. Every further test stage uses the **same** tokens $t_i=P_i$ for $i\ge1$. Define nested sets of codes for b by transfinite recursion up to $\theta=\omega^\omega$.

$$
\begin{aligned}
 K^0(b)&=\{c:\forall i\ge0,\ c\,d_i\in H_i^*(b)\},\\
 K^{r+1}(b)&=K^r(b)\cap\{c:\forall i\ge1,\ c\,P_i\in H_i^r(b)\},\\
 K^\lambda(b)&=\bigcap_{r<\lambda}K^r(b)\quad(\lambda\text{ a nonzero limit}).
\end{aligned}
$$

The new tests $H_i^r$ will use only $K^r$, which has already been defined. A code in $K^r$ passes the base tests and every stage strictly below r. We retain all these tests because the very last operation will consume one stage. A single finite budget would give no uniform license to repeat it.

At each stage, including the base, we will have three properties. Omit the superscript from H in their statement.

* $t_i I\in H_i(0)$.
* If $D\in H_i(b)$ then $t_i(\lambda h.h\,D)\in H_i(b+1)$.
* **Diagonal rule.** Let $\lambda$ be a limit. Suppose for each $z\ge2$ that $s\,C_z\in H_i(b_z)$ with $0<b_z<\lambda$, and for every $2\le x\le z$ the label $b_z$ safely descends at x to $\lambda[x]$. Then $t_i\,s\in H_i(\lambda)$.

At the base the first two follow from the preceding token calculation and the successor definition. For the third, on a complete list of realized arguments the actual last input is $C_z$ for some $z\ge x$, up to β. The first token equation supplies exactly the tested branch at z with the same argument list. Its guaranteed value at x dominates the $\lambda[x]$ branch by descent. This proves the rule without a monotonicity assumption on $s\,C_z$.

Now fix $r<\theta$ and suppose the properties hold for every constituent test of $K^r$. Define the new tests using $K=K^r$. Write

$$ c_j(\rho)=\varphi_j(\rho)+1,\qquad j\ge1.$$

A sum $\alpha+\omega^\beta$ is **aligned** when $\alpha=0$ or its last Cantor exponent is at least $\beta$. Impose the following tests, universally over all indicated labels and all terms passing the input tests.

1. An auxiliary test $H_{0,j}^r(\beta)$ requires a term to send $K(c_j(\rho))$ to $K(c_j(\rho+\omega^\beta))$ for each aligned sum. It must also send $K(0)$ to $K(c_j(p(\beta)))$.
2. $H_1^r(\beta)$ requires a term to send $H_{0,j}^r(\alpha)$ to $H_{0,j}^r(\alpha+\omega^\beta)$ for aligned sums and every j. There is one extra test. Given **any** g sending $K(b)$ to $K(B_{j-1}(b))$ for every b, it must send g to $H_{0,j}^r(p(\beta))$.
3. For $i\ge2$, $H_i^r(\beta)$ requires a term to send $H_{i-1}^r(\alpha)$ to $H_{i-1}^r(\alpha+\omega^\beta)$ for each aligned sum.

The conditional test on g keeps the construction well founded. It assumes a mapping property on K for the duration of a test. It makes no assumption that the particular $g_j$ have already been proved correct. The two exceptions $p(0)=0$ let the very first call start a new row from nothing.

## How to read a complete test

Unwinding a test $H_i^r(b)$ supplies $a_i,\ldots,a_1,k$ and asks for a code in K. With ordinary arguments of labels $\alpha_{i-1},\ldots,\alpha_0$ and seed $c_j(\rho)$, the resulting label is

$$
 \varphi_j\bigl(\rho+\omega^{\alpha_0+\omega^{\alpha_1+\cdots+\omega^b}}\bigr)+1.
$$

Equivalently start at b, replace the current label u successively by $\alpha+\omega^u$ for each argument in order, then by $\rho+\omega^u$, then apply $\varphi_j$ and add one. For the special g or zero seed replace the corresponding update by $p(u)$. At positive u that just uses empty prefix. All remaining arguments valid at b remain valid at smaller positive labels, since the alignment requirements only weaken.

This proves the diagonal rule at stage r. Indeed with a limit target $\lambda$ the portion before the final successor is a context $C(\lambda)$ built from aligned prefixes and row applications. At any constituent test of K with token d, the second token equation exposes

$$
 d\,(\lambda h.h\,(d\,(\lambda y.s\,(y\,y)\,a_i\cdots a_1\,k\,d))).
$$

For $y=C_z$ the selected label is $b_{z^z}$. The inner branch therefore has label $C(b_{z^z})+1$ at d. This is strictly below the limit $C(\lambda)$. Take its predecessor, then use the substitution lemma of [note 217](217-descent.md) to descend safely to $C(\lambda)[x]$ whenever $2\le x\le z$. The lower diagonal rule followed by the lower successor rule gives exactly $C(\lambda)+1$. This holds at every lower token, as required. The new successor rule follows as soon as $U_{i+1}\in H_{i+1}^r(0)$ by applying it to the operand of label b.

## Why the new tokens pass their tests

We prove $U_i\in H_i^r(0)$ by the same complete tests. In the displayed expression take $s=I$. At actual input z the branch has the form

$$
 a_i^{[t]}a_{i-1}\cdots a_1\,k\,d,\qquad t=z^z\ge x+1.
$$

For $i=1$ the operand of the iteration is k. The outer two d calls perform one diagonal and one successor in a constituent test of K. It remains to exhibit the branch labels before those two operations.

**An ordinary first argument.** Suppose $a_i$ has label $\alpha$ in its test. The next ordinary operand has label $\eta$, where for $i=1$ we mean the seed $c_j(\eta)$. We must add one to $\alpha$ in the target. Thus, at the next operand we need the limit

$$ L=\eta+\omega^{\alpha+1},\qquad L[x]=\eta+\omega^\alpha x. $$

The t applications give $\eta+\omega^\alpha t$ in that position. Alignment at the target suffices for all repetitions. For a special next operand (g at $i=2$, zero seed at $i=1$), take $\eta=0$. The first application gives $p(\alpha)$, so the count is t if $\alpha>0$ and $t-1$ if $\alpha=0$. In the latter case the label after the first application is zero in the **ordinary** test, so every later application adds one. In either case the branch is positive, below L and can drop copies down to $L[x]$ by safe descent. Any remaining special operands therefore see a positive label. Apply the substitution lemma to the remaining context, including the final $\varphi_j$. As in the preceding section the branch's final successor can be dropped, then restored outside the diagonal. This proves all ordinary-first tests, including the two exceptions at the next position.

**The special first argument.** This occurs only for $U_1 g$. Put $l=j-1$. The branch action on labels is now $B_l^{[t]}$. It must reach the fundamental sequence of

$$
 \lambda=\begin{cases}
 \varphi_{l+1}(0)&\text{from seed }0,\\
 \varphi_{l+1}(\rho+1)&\text{from seed }\mu+1,\quad \mu=\varphi_{l+1}(\rho).
 \end{cases}
$$

In either case every finite iterate stays strictly below the indicated fixed point. We verify the safe paths in detail.

* From $\mu+1$, t iterations safely descend to $\varphi_l^{[t]}(\mu+1)$. For $l=0$ this is equality. For $l>0$ every input b encountered is one above an atom of positive row. The path $\omega^b\leadsto_x b$ is the row-zero peel of note 217, safe since its sources have rank zero. Lift it through one more exponential to get $\omega^{\omega^b}\leadsto_x\omega^b\leadsto_x b$. Hence $B_l(b)$ descends safely to $\varphi_l(b)$ by dropping the successor and lifting those peels. Iterate this comparison using safe substitution.
* From zero, t iterations safely descend to $\varphi_l^{[t-1]}(1)$ for $t\ge2$. At row zero the first iterate is 1. At a higher row the first is $\varphi_l(0)+1$. After the second, the previous peeling argument gives $\varphi_l(\varphi_l(0)+1)$. The inner argument descends to 1 with all step sources of rank at most l, being below $\varphi_{l+1}(0)$. Its **lift** is safe by the source-rank lemma of note 217. Continue as above.

In both cases surplus positive heights peel down to height x. The lower diagonal and successor give $\lambda+1$. This proves the outstanding test and completes the transfinite induction on stages.

## Closing the loop

First $f\in K^r(0)$ for every budget r by the token test. Also G realizes $B_0$ at every budget. Its action at a token is

$$
 G\,c\,t_i=c\,t_{i+1}\,(t_i I).
$$

At the base use the inequality $V_{i+1,b}M_i\ge V_{i,\omega^b}$ of note 217. At each further stage the ordinary test gives the label $0+\omega^b$ directly.

Here is the important cost of advancing a row. If $g_l$ maps $K^r(b)$ to $K^r(B_l(b))$ for every b, then $g_{l+1}$ maps $K^{r+1}(b)$ to $K^r(B_{l+1}(b))$. Indeed, given $c\in K^{r+1}(b)$,

$$
 R\,g_l\,c=c\,P_1\,g_l\,f .
$$

Here $c\,P_1\in H_1^r(b)$. The special test on $g_l$ gives $H_{0,l+1}^r(p(b))$ and the zero seed f gives the label $c_{l+1}(p(p(b)))$ in $K^r$. Each exceptional operand accounts for one p. The proof has spent one stage.

**Recovering the spent stage.** We claim $g_l$ maps $K^s(b)$ to $K^s(B_l(b))$ at every positive ordinal $s\le\theta$ of the form $\omega^l\cdot a$. We proved the case $l=0$ above. For the next row take $s=\omega^{l+1}\cdot a$. The positive multiples $r=\omega^l\cdot b'$ strictly below s are cofinal in s, since $s=\omega^l\cdot(\omega\cdot a)$. For every such r a code in $K^s$ already belongs to $K^{r+1}$. Apply the one-stage calculation at r by the induction hypothesis. The very same output passes $K^r$ for cofinally many r, so by intersection it passes $K^s$.

The first renewal happens at $\omega$. At the next row we need arbitrarily many such renewals, which $\omega^2$ supplies. Finally $\omega^l\cdot\theta=\theta$ for every finite l. Thus **every** $g_l$ acts on the common set of tests at budget $\theta$. Start with f there, apply the entire finite list, and read the base test at $d_0$ and $C_x$. This proves the theorem.

The budget indexes a proof construction. The program itself carries no ordinal annotations. We have proved lower bounds and existence of the full normal forms, with no assertion of strong normalization or matching upper bounds.

Run `python3 -m unittest test_veblen test_veblen_steps` for structural β checks, ordinal paths and the two boundary inputs of the closed programs. See [note 219](219-rows.md) for what the checks cover.
