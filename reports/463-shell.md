# 463. The 61-bit operation cannot be hidden in 60 bits and still win

The two [61-bit witnesses](383-triple.md) both use $T=\lambda g f y.y\,g\,f\,M$ with $M=C_2=\lambda f x.f(f x)$. Could a clever use of sharing expose T and start the same kind of feedback at a lower cost?

**Computer-assisted theorem.** Every closed BLC program of at most 60 bits that can expose T as a subterm by any finite sequence of **closed** β-contractions has either no full β-normal form or an answer of at most $5\cdot 2^{65536}+27$ bits. The largest answer of the enclosing search class comes from putting an enormous numeral in the seed position. Neither of the two winners uses T as an iterator. The bound is below even the initial tower of 18 twos used in w218.

The score is unshared BLC syntax after full β-normalization without η. A closed contraction means that the entire redex is closed, including its body under the binder. One may perform such contractions anywhere, including in arguments and under abstractions. In particular any number of weak-head steps on a closed term is allowed. The theorem leaves open programs that construct T using open contractions, supply it implicitly through other operations, or change its action. There is no global bound on unrestricted 60-bit programs here.

## Two marks for arbitrarily long reduction histories

Put $S(b)=\lambda g f y.y\,g\,f\,b$, using fresh binders. As in [394](394-compression.md), look for one literal M and, separately, an occurrence of $S(b)$ where b is independent of g, f and y. It may refer to enclosing variables.

Every source that can expose T must already have **both marks**. Indeed a closed redex contracts to a closed term. No proper subterm of M is closed, so a marked M cannot cross the boundary of this result. If it lies within the result it was already in the argument or in the body before substitution, since no copy of a closed argument can supply a proper piece of M. For the other mark, every proper part of the fixed syntax of $S(b)$ outside the filler uses a variable bound by the shell. So the fixed syntax cannot straddle a closed result or be assembled using a closed argument as a proper piece. Changes wholly within b preserve the independence condition backwards because the substituted argument is closed and the replaced variable is external to the shell. Repeating proves the claim without any bound on reduction lengths or sizes.

The [enumerator from 394](../compress49.py) reserves 16 bits for M, 21 for the shell excluding b, and generates the remaining syntax with the exact BLC costs. Its scope mask blocks the three shell variables within b, and its two marks can lie in disjoint subtrees or one inside the other. The structural choices are a variable, binder, application or required mark. Splitting costs and marks among the children covers every case. The [checker](../shell60.py) deduplicates complete bit strings and verifies closed parsing.

| Source bits | Direct answers | Symbolic answers | No full normal form |
|---|---:|---:|---:|
| through 54 | 10,675 | 0 | 0 |
| 55 | 12,273 | 2 | 0 |
| 56 | 14,818 | 0 | 0 |
| 57 | 40,895 | 6 | 20 |
| 58 | 55,370 | 1 | 0 |
| 59 | 139,357 | 24 | 61 |
| 60 | 204,938 | 1 | 16 |
| **Total** | **478,326** | **34** | **97** |

The largest direct answer has 2,795 bits. Every other case must reach one of the explicit rules below. A failed evaluation alone carries no weight. We may strip unused binders with closed bodies at a cost of two output bits apiece and $S(b)$ with closed b at a cost of 21. In each case the surrounding syntax retains the whole normal form and requires it to exist. Every remaining ordinary head step preserves the score.

## Which seed wins?

Write $C_n=\lambda f x.f^{[n]}x$ with brackets for iteration. A tree of copies of M normalizes by $C_a C_b\to^* C_{b^a}$ for positive indices. This closes 28 cases. The final index is $2^d$ with d equal to 16, 32, 256 or 65,536, occurring 19, 4, 3 and 2 times respectively. Its length is $5\cdot 2^d+6$ before any surrounding wrappers.

Three more cases reach $J J$ with $J=\lambda x.x(x M)$. Since $J C_n$ gives $C_{2^{n^2}}$, $J J\to J(J M)$ gives $C_{2^{256}}$. The last three reach $H H$ with $H=\lambda x.x M x$. This reaches $C_{16}H$, with normal-form length $22\cdot 2^{16}-18$ by the rule replacing a variable-headed tree v by $v M v$.

Exactly two sources in the enclosing class attain the maximum, both 59 bits. They are $S((\lambda x.x(x x)x x)M)$ and $S((\lambda x.x x x x x)M)$, with application associating left.

~~~text
00000001010110111011001000101011001101010100000011100111010
00000001010110111011001000101010110101010100000011100111010
~~~

Both bodies supply the seed $C_{2^{65536}}$, accounting for the 21 extra bits. This is a sharp bound on the two-mark class, with no assertion that these two programs can actually expose T.

## Three ways to recycle an argument

Use $K(u)=\lambda z.u$ with z fresh and $D=\lambda x.x x$. The following three proofs cover the distinct growing configurations at 60 bits. In each proof an actual infinite head computation excludes a normal form by standardization.

**A delayed constant returns to the same worker.** Let $A=\lambda x.M x (K(x))$. Then $A x\to^* x(x K(x))$ and $A K(v)\to^* v$. Put $u_0=A$, $u_{i+1}=u_i K(u_i)$. Each $u_i$ head-reduces to A, since $u_{i+1}\to^* A K(u_i)\to^*u_i$. Hence

$$
 A u_i\to^* u_i u_{i+1}\to^* A u_{i+1}.
$$

This proves the single `mirror-const` case $A A$ even though some of its binders erase their arguments.

**A saved argument gets longer.** Put $C=\lambda x.x K(x)$ and $P=M C$. The two `push-pair` cases reach $P P$ or $P K(P)$. The first reaches $P K(P) K(C P)$. Starting with $x_0=P$, put $x_{i+1}=C K(x_i)$, so each $x_{i+1}$ head-reduces to $x_i$ and hence to P. Now

$$
 P K(x_i)\to^* C(C K(x_i))\to^* x_i K(C K(x_i))\to^* P K(x_{i+1}).
$$

The same infinite computation works with any extra arguments.

**A three-slot stack cannot empty.** Let $F=\lambda x.x S(x)$ and $Q=M F$. In this `shell-stack` case the shell receives a succession of different terms as its seed. Rather than compute them, use the alphabet of closed expressions given by $X::=Q\mid F X\mid S(X)$. After opening $Q Q$ the computation reaches

$$
 Q\,S(Q)\,S(FQ)\to^* S(Q)\,S(S(Q))\,S(F(S(Q)))\,S(FQ).
$$

This is a letter with three waiting letters. The only possible actions thereafter are

$$
 Q X\to^* X S(X) S(F X),\qquad
 F X\to X S(X),\qquad
 S(X) a b c\to^* c a b X .
$$

The first two increase the number of waiting letters by one. The last uses three and replaces all three. Every new operand and every new head belongs to the same alphabet. The computation can perform a next action forever. No bound on nesting depth is necessary. For the literal program the whole construction costs 60 bits.

## Remaining divergence rules

The counts below refer to the first successful label from the checker. They include any surrounding wrappers stripped before the rule applies.

* **52 omega, 6 loop.** With $\Omega=D D$, head contraction returns to the same term. The checker may follow arguments of a rigid variable head, or descend beneath a binder when there are no waiting arguments. A demanded $\Omega$ with any suffix suffices. For `loop` an entire closed term repeats after a positive number of forced head steps.
* **8 grow, 3 suspend, 4 erase.** For $X=\lambda x.x x b$ the term $X X$ reappears with an additional argument. For $X=\lambda x.S(b)(x x)$ the same $X X$ is a required argument of a rigid head beneath two lambdas. In both formulas b can depend on x. In the erase cases the operand of the self-application is $\lambda x.x((\lambda z.x)b)$ or $\lambda x.((\lambda z.x)b)x$ with fresh z. It reduces under its binder to D. Confluence transfers the failure of $\Omega$.
* **6 dup, 3 dup-const.** Let $N=M D$. Four head steps send $N N$ to $N N(D N)$. Also $N K(v)\to^* D(D K(v))\to^* D v$ by reducing inside the argument. For $v=N,D$ this reaches $N N$ or $\Omega$.
* **2 mirror-open.** The programs reduce to $M B$ with $B=\lambda x y.y y(x x)$ or $\lambda x y.x x(y y)$. Open the first binder to obtain $B(B z)$. In the first case this gives $\lambda y.y y((B z)(B z))$, and $(B z)(B z)$ reproduces itself with an extra operand $z z$. In the second case it gives $\lambda y.(B z)(B z)(y y)$, with $(B z)(B z)$ reducing to $z z((B z)(B z))$. Here the repeated occurrence is a required argument under the rigid head z.
* **9 builder.** These are self-applications from [388](388-spines.md). With $B=\lambda x.x(M x)$ take letters generated by B, application and the unary constructor $M v$. A letter applied to at least one other letter keeps that property. Decompose a composite head first. A B action consumes one operand and appends one, and $M v u$ becomes $v(v u)$. With $B=\lambda x.M x x$, use just B and application, since $B v$ becomes $v(v v)$. Finally for $B=\lambda x.M(x x)$, $B B$ becomes $M(B B)$. Applying it to any argument v gives $(B B)((B B)v)$ and repeats. The argument can be the variable introduced by opening the lambda of $M(B B)$.

## Replay

~~~sh
python3 -BO shell60.py --crosscheck
~~~

[shell60.py](../shell60.py) prints the BLC string, rule, number of preliminary head contractions and wrapper overhead for each of the 131 exceptions. It also checks the launch identities on finite arguments, the full partition and both maximizing strings. The optional second evaluator checks ordinary bit lengths by substitution independently of the closure evaluator. The backwards argument and the unbounded divergence proofs are handwritten. This calculation addresses the 61-bit kernel only, with full β-normalization as the scoring rule.
