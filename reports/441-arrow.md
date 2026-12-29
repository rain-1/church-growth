# 441. A result type for the extra lambda

[440](440-guard.md) exposed a lambda where the proof required a rigid head. **There is a positive typing theorem for that exact expression.** With the notation below, at every even height $m\ge4$,

$$
 X(A_N(v)):\ E(A)\longrightarrow E^2(L)
$$

whenever N is rigid and v is Good. Here $E(s)=s\to s$. In particular the actual $X(A_1)$ inside wrapper 136 normalizes. On any rigid input r, its result $X(A_1)\,r$ can be applied arbitrarily many times to an endomorphism of L. This includes every fresh variable.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

We ask for existence of full β-normal forms without η. [427](427-composition.md) gives weak-head termination. **$A_2$ and the whole wrapper remain open.** Iterating the result $X(A_1)\,r$ and iterating X itself are different problems. [442](442-focused.md) isolates the obstruction and gives a stronger rule.

## Objects and types

Write $m=2h+2$, $K=2^m$, $D(g)=B g$ and $C(v)x=v(D^m x)$. Superscripts in brackets mean repeated application. Composition acts from right to left. The blocks from [431](431-combs.md) and [439](439-reset.md) are

$$
 \begin{aligned}
 X(v)&=C(D(C(v))),\qquad T(v)=C(D^{m+1}(X(v))),\\
 Y(v)&=C(D(T(v))),\qquad P v=D^{m+1}(Y(v)),\\
 g&=N\circ P,\qquad A_N(v)=P v\circ(D^{m-1}g)^{[2]} .
 \end{aligned}
$$

The source has $h=11$. Its sequence starts at a rigid $A_0$, with $A_{j+1}=A_N(A_j)$. Use open terms modulo β-conversion, R for normalizers with free head and no initial lambda, H for all normalizers. A carrier is any set between R and H. Arrows are semantic, so $u\in s\to t$ means $u z\in t$ for every $z\in s$. They are carriers by rigid application and the fresh-argument test of [432](432-semantic.md). Put

$$
 V=\bigcup_s E(s),\quad
 \operatorname{Good}(v)\iff C(v)\in V\to R,\quad
 I=\{v\in H\mid\operatorname{Good}(v)\}.
$$

Every rigid is Good since a preserver lifts to a preserver under D. Let $G(s)=(s\to H)\to R$, let L be its least fixed point, and put $A=L\to H$. Thus $L=A\to R$.

**Inclusion.** $L\subseteq A$. Indeed $L\subseteq A\to H$ immediately, so $G(A)\subseteq L\to R\subseteq A$. Now use leastness.

There is a useful further simplification in the concrete lambda calculus. The least L is exactly $H\to R$ and $A=H$. To see this, substituting a member of $H\to R$ for a free variable in a normal form preserves normalizability. Induct over a normal form written as lambdas followed by a variable and its arguments, renaming binders first. Normalize the substituted arguments by induction. A replaced head with no arguments is normalizable, and with one argument it becomes rigid, so it accepts the rest. An untouched head remains a variable. It follows that every normalizer sends $H\to R$ into H by testing its normal form, opening the first binder when present. Thus $H\to R$ is fixed by G. Conversely $H\to R\subseteq A\to R=L$. This simplification is a handwritten fact about lambda syntax. The abstract Lean proof only needs the inclusion.

## A larger seed class at the preceding level

The proof in 439 used a rigid starting value for $Y(v)^{[2K]}$. We need every seed in L. Keep $F(s)=s\to R$, $Q(s)=s\to L$, and the list types from 439. Make a different choice for the empty list,

$$
 S_O=Q(F^{m-2}(S_O\to R)),\qquad L\subseteq S_O\subseteq A .
$$

This choice exists. F and Q both send the interval $[L,A]$ into itself. The right-hand side is monotone, so take its least fixed point **on this interval**. Equivalently, on the full carrier lattice first join the right-hand side with L, as in the code. A is pre-fixed and at the resulting least fixed point the join is redundant. The rest of the finite-tree construction needs only the displayed equation and $S_O\subseteq A$.

Recall the judgment $(a,b)=S_a\to S_b$. For a seed $z\in L$ we need exactly two new facts in the schedule.

* The seed has every judgment, since $S_a\subseteq A$ and $z$ sends A into R.
* Its K-fold run sends $(O,O)$ into $S_O\to R$. Indeed $S_O\to S_O\subseteq L\to H=A$, so the **first** application already returns a rigid. Each subsequent application does too.

All higher rows of the schedule are unchanged. Consequently for $Y=Y(v)$ with Good(v), every $z\in L$ satisfies

$$
 Y^{[2K]}z\in H,\qquad Y^{[2K]}z\in E(V\to L)\to H .
$$

The second conclusion uses the final-application argument of 440. The fresh-variable tests in the proof still use genuine rigid probes.

## Why the lift alternates

Define $U=(D Y)^{[K]}$ as a composition. The larger seed class gives

$$
 U a\in A\qquad\text{for }a\in R\ \text{or}\ a=D^m t,\ t\in V.
 \tag{1}
$$

Indeed $U a\,z=a(Y^{[2K]}z)$ for $z\in L$. This is immediate for rigid a. For $a=D^m t$, test on another fresh q. The resulting argument of $Y^{[2K]}z$ is $(D^{m-1}t)^{[2]}q$, which preserves $V\to L$ by the guard calculation of 440. For completeness, on $w\in V\to L$ it gives $q((D^{m-2}t)^{[4]}w)$. The operand tested on a fresh b becomes $w((D^{m-3}t)^{[8]}b)$. This last argument belongs to V since it preserves any carrier preserved by $D^{m-4}t$.

Put $b=D^2 Y$. For $z\in L$, the application equation

$$
 (b^{[K/2]}z)\,a=z(U a)
$$

and (1) prove $b^{[K/2]}z\in I$. The rigid tests give normalization, and the $D^m t$ tests give Good. The old absorption proof gives $g^{[K]}\colon I\to R$ because P normalizes on every Good parameter.

Lift both maps through $m-2$ boxes. Each box reverses a domain and halves the required repetition count. Use result H on the first arrow and R on the next. Each pair then acts on carriers by G, so it fixes L exactly. Since $4^h=K/4$, we obtain

$$
 \begin{aligned}
 (D^m Y)^{[2]}&\colon L=G^h(L)\longrightarrow G^h(I),\\
 (D^{m-2}g)^{[4]}&\colon G^h(I)\longrightarrow G^h(R)\subseteq L .
 \end{aligned}
$$

Call their composite M, in the order shown. It preserves L. This is the reason to alternate the arrow results. The uniform rigid padding used by the list schedule is still available inside the previous proof.

## Getting the extra lambda back

Two applications of the precomposition law give $A_N(v)\,u\,z=u(Mz)$. Thus **for every carrier s**, $A_N(v)$ preserves $L\to s$. In particular it preserves $E(L)$ and A.

Write $f=C(A_N(v))$. If t preserves L then $D(t)$ preserves A and $D^2(t)$ preserves L. Even height therefore gives $D^m t\in E(L)$. Applying $A_N(v)$ shows $f\in E^2(L)$.

Finally take $x\in E(A),y\in E(L),z\in L$. By odd height $D^{m-1}x$ preserves L. The open equation gives

$$
 X(A_N(v))\,x\,y\,z=f(f y)\big((D^{m-1}x)^{[2]}z\big)\in L .
$$

The extra lambda has somewhere to go. The result on x and y belongs to $E(L)$, exactly one arrow higher than the old target L. One corollary at the actual height is the full normalization of $X(A_1)\,A_1$, since $A_1$ itself preserves A.

## Checks and boundaries

[ForestArrow.lean](../Church/ForestArrow.lean) checks the interval construction, both extended seed conclusions, alternating transport, preservation for every codomain and the theorem for X. Its assumptions are the abstract term laws in [ForestAlgebra](../Church/ForestAlgebra.lean). The lambda interpretation and the entrance from the 49-bit source remain handwritten.

~~~sh
lake build Church.ForestArrow
printf '%s\n' 'import Church.ForestArrow' 'open Church.ForestReset.Algebra' \
  '#check higherX' '#print axioms atSecond24' | lake env lean --stdin
~~~

There is no normal-form size claim. The output type $E^2(L)$ need not justify the next use of X. The counterexample in [442](442-focused.md) shows that even the particular output on a fresh rigid can fail to preserve A.
