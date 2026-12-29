# 445. Changing two arrow results proves the second iterate

**The second iterate of the inner operator of $A_2$ normalizes.** The previous sufficient condition in [442](442-focused.md) asked us to handle an arbitrary endomorphism of an arbitrary carrier. The enclosing calculation only needs a particular arrow type. [444](444-insert.md) let us handle two other types. Changing two arrow results inside the proof makes the requirements fit together.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

This is wrapper 136. We study existence of a full β-normal form without η. Weak-head termination is known. **The theorem concerns a subcalculation.** $A_2$ and full normalization of the whole wrapper remain open.

## Statement and notation

Use $m=2p+2$ with $p\ge3$, $K=2^m$. At the actual height $m=24$ we have $p=11$ and $K=16\,777\,216$. Define $D(g)=B g$ and $C(v)x=v(D^m x)$. Superscripts in brackets count repeated applications. Composition acts from right to left.

$$
 \begin{aligned}
 X(v)&=C(D(C(v))), & T(v)&=C(D^{m+1}(X(v))),\\
 Y(v)&=C(D(T(v))), & P v&=D^{m+1}(Y(v)),\\
 g&=N\circ P, & A_N(v)&=P v\circ(D^{m-1}g)^{[2]},\\
 X'&=X(A_N(v)), & x_0&=r,\qquad x_{i+1}=X' x_i .
 \end{aligned}
$$

The [entrance calculation](431-combs.md) starts at a rigid $A_0$, forms $A_{j+1}=A_N(A_j)$ and ultimately requires $A_K$. Taking $v=A_0$ makes $X'=X(A_1)$.

Use open terms modulo β-conversion. H is all normalizers, R those with a free head and no leading lambda. Carriers lie between R and H. Arrows are by application. Write $E(s)=s\to s$, $V=\bigcup_s E(s)$, $G(s)=(s\to H)\to R$, $L=\mu G$, $A=L\to H$, $O=E(L)$, $Q(s)=s\to L$. Thus $R\subseteq L\subseteq O\subseteq A\subseteq H$ by [441](441-arrow.md). A parameter v is Good when $C(v)\in V\to R$.

**Theorem.** For rigid N and r and every Good v,

$$
 \boxed{X'(X' r)\in E^2(L).}
$$

In particular the result can itself be applied any finite number of times to an endomorphism of L. Iterating $X'$ on r is a different question. This proof advances that sequence from $x_1$ to $x_2$.

## 1. What the enclosing block really needs

Use the ordinary cells $[v;s]=Q(G^p(s\to v))$ of [443](443-phase.md). Define

$$
 S=[O;S],\qquad U=G^p(S\to O),\qquad S=U\to L.
$$

Choose the least S on $[L,O]$. Equivalently take the least fixed point of the **square** of $s\mapsto[O;s]$ there, as in the two-phase construction. For a monotone map F the least fixed point s of its square satisfies $s\subseteq F(s)$ since $F(s)$ is also fixed by the square. Applying F gives the reverse inclusion. Thus S is exactly the row type for parameter O.

Call u guarded when $C(u)\in U\to R$. Since $U\subseteq V$, Good implies guarded. We claim that **$P u$ normalizes on every guarded u**.

Recall the ordinary phase equations for $i=0,1$,

$$
 a_i=[a_{1-i};[O;a_i]],\qquad
 c_i=[a_{1-i};c_{1-i}],\qquad a_i\subseteq c_i\subseteq O .
$$

Since the row type decreases with its parameter and $a_{1-i}\subseteq O$, we have $S\subseteq a_i$. Also $S=[O;S]\subseteq[O;a_i]$. The exchange argument of 443 uses only two facts about $X(u)$. It preserves $a_i$ and sends O into $[O;a_i]$. Both follow from the single reset

$$
 X(u):O\to [w;s]\qquad(S\subseteq s,\ w\subseteq O).
$$

Indeed $G^p(s\to w)\subseteq U$. For $x\in O$ and y in that domain, $C(u)(C(u)y)$ is rigid by the guard and $R\subseteq U$. The odd lift of x preserves A, so the open equation for X gives $X(u)x y\in A\to R=L$. This proves the reset. The same two exchanges now give arbitrary Y runs for u. In particular $Y(u)^{[2K]}:R\to H$. Lifting through $m+1$ boxes as in [439](439-reset.md) proves the claim about P.

## 2. A smaller sufficient test for the next X

Write $Y=Y(v)$ and $W=(D Y)^{[K]}$. To prove $X' x\in E^2(L)$ it suffices to show

$$
 x^{[K]}(W a)\in A\quad
 \text{when }a\in R\text{ or }a=D^m t,\ t\in U. \tag{1}
$$

Here is the transport argument. For $z\in L$ put

$$
 u=(D^2Y)^{[K/2]}\big((D x)^{[K/2]}z\big).
$$

By precomposition, $u a=z(x^{[K]}(W a))$. Condition (1) and $L=A\to R$ give a rigid on both families. The first proves u normalizes by the fresh-variable test. The second proves u guarded. Thus u belongs to the carrier I of normalizable guarded parameters. By step 1 and rigidity of N we have $g^{[K]}:I\to R$.

As in 442, lift the pair defining u together through p pairs of arrows with results H and R. Each pair divides both repetition counts by four and applies G to the endpoint types. The result is

$$
 (D^mY)^{[2]}\circ(D^{m-1}x)^{[2]}:L\to G^p(I).
$$

Then $(D^{m-2}g)^{[4]}$ sends this to $G^p(R)\subseteq L$. These are exactly the three operations on z in $X' x y z$ before applying $D^m(f y)$, with $f=C(A_N(v))$. For $y\in E(L)$, [441](441-arrow.md) gives $f y\in E(L)$, so the even lift preserves L. This proves (1) sufficient.

For $x=x_1$, the rigid family already follows from $x_1\in E^2(L)$ and $W a\in E(L)$ for rigid a. The second family is the point of the new construction.

## 3. Two arrow results change

Use the ordinary construction above for the P that consumes u. For the Y inside W we are free to choose a **different** diagram. An arrow lift of a map from s to t takes $t\to b$ to $s\to b$ for any common result b. Keep the same number of lifts, changing only the third and fourth results.

~~~text
ordinary    H R H R H R ... H R
modified    H R L O H R ... H R
~~~

Define the new stack and cells by

$$
 B_*(M)=(G(M)\to L)\to O,\qquad
 \Pi(M)=G^{p-2}(B_*(M)),\qquad
 [v;s]_*=\Pi(s\to v)\to L .
$$

Since $p\ge3$ the stack still ends in an arrow into R, hence lies in V. It is monotone and preserves $[L,A]$. Indeed if $L\subseteq M\subseteq A$ then $G(M)$ also lies in this interval, and taking an arrow with domain in the interval and any carrier as codomain stays in the interval. Thus the fixed points and exchanges of 443 work unchanged on the modified cells for Good v.

We also need the return inclusion from 443. Write $M_i=c_i\to a_i$ and $J=E(M_0)\cap E(M_1)$ for the **modified** diagram, so $c_i=\Pi(M_{1-i})\to L$. For $M=M_{1-i}$ we have $J\subseteq M\to H$, hence $G(J)\subseteq G(M)\to R\subseteq G(M)\to L$. Thus $B_*(M)\subseteq G(J)\to H$, giving $G^2(J)\subseteq B_*(M)\to R$. Repeating the implication $s\subseteq t\to H\Rightarrow G(s)\subseteq G(t)\to R$ another $p-2$ times yields

$$
 G^p(J)\subseteq\Pi(M)\to R\subseteq c_i.
$$

Consequently $G^{p+1}(J)\subseteq J$ as before. In the insertion proof of 444, after $D t$ preserves $G(M)$ use the next two lifts with results L and O, then the remaining ordinary pairs. So every t preserving both $M_i\to H$ still satisfies

$$
 x_1^{[K]}(W(D^m t))\in A .
$$

## 4. Why every required input qualifies

This is where the two constructions meet. Define a ceiling from the **ordinary** S by

$$
 F=G^{p-2}(S\to O),\qquad C_* = F\to L,\qquad U=G^2(F).
$$

We have $L\subseteq C_*$ since $F\subseteq A$. Suppose $s\subseteq C_*$ and let $M=s\to w$ for any carrier w. Then

$$
 s\subseteq F\to H,\qquad G(F)\subseteq M,\qquad U\subseteq G(M).
 \tag{2}
$$

It follows that $G(M)\to L\subseteq U\to L=S$. This gives exactly the inclusion needed at the changed pair,

$$
 S\to O\subseteq (G(M)\to L)\to O=B_*(M).
$$

Apply $G^{p-2}$ and reverse the domain once. We obtain

$$
 F\subseteq\Pi(M),\qquad [w;s]_*\subseteq C_* .
$$

So **every modified cell keeps its tail below the ceiling, independently of its entry**. This is a fixed-point induction, with no assumption that the final domains already satisfy the bound. For each fixed entry the row map takes two cell steps and joins with L, so its least fixed point is below $C_*$. The domain equations then take single cell steps and join with those rows, so their least solution is below $C_*$ too. Both steps use the least constructions of 443.

Now apply (2) to $s=c_i,w=a_i$. Every $t\in U$ sends $M_i\to H$ to R, and hence preserves it. This holds for both phases. Step 3 proves the second family of (1). Step 2 proves the theorem.

The counterexample of 444 to replacing compatibility by arbitrary membership in V still stands. The smaller guard is what makes the two tests sufficient here.

## Search and replay

[gate49.py](../gate49.py) searches for short edits to the arrow results. It fixes the two end pairs HR, varies up to two interior letters along $R\subseteq L\subseteq O\subseteq A\subseteq H$, and checks two inclusions by structural arrow comparison. For a proposed stack $\Pi$ the tests are

* $G^{p-2}((U\to L)\to O)\subseteq\Pi(M)$ assuming $U\subseteq G(M)$,
* $G^p(J)\subseteq\Pi(M)\to L$ assuming $J\subseteq M\to H$.

| Height | No changes | One change | Two changes |
|---:|---:|---:|---:|
| 8 | 0/1 | 0/8 | 6/16 |
| 10 | 0/1 | 0/16 | 6/96 |
| 24 | 0/1 | 0/72 | 6/2,448 |

All six successes change the second pair to an element of $\{R,L\}\times\{O,A,H\}$. LO uniquely minimizes total movement along the chain. This is minimality for this search and comparison rule only. The search checks two local constraints. The theorem for LO is separately established for every even height at least eight.

[ForestPhase.lean](../Church/ForestPhase.lean) and [ForestInsert.lean](../Church/ForestInsert.lean) share the proofs for both schedules. [ForestGate.lean](../Church/ForestGate.lean) proves the guard reduction, the ceiling induction, compatibility and the second iterate. Lean checks the implications in the [abstract term algebra](../Church/ForestAlgebra.lean). The interpretation in open lambda terms and the derivation of this internal operator from the BLC source are handwritten.

~~~sh
lake build Church.ForestGate
printf '%s\n' 'import Church.ForestGate' 'open Church.ForestReset.Algebra' \
  '#check twiceX' '#check twice24' '#check twice24Normal' \
  '#print axioms twice24Normal' '#print axioms gateCompatible' \
  '#print axioms gateBox' | lake env lean --stdin
python3 -BO gate49.py
python3 -BO phase49.py
python3 -BO -m unittest test_phase49 test_focus49 test_reset49 test_ladder49 test_semantic
~~~

## What is left

For the third iterate, (1) now asks for $x_2^{[K]}(W(D^m t))\in A$ on $t\in U$. One precise obstruction to repeating the proof is visible in 444. To start its paired calculation on $G(J)$ instead of L we would like the preceding result on $x_1$ to land in $J\to H$. We have $E(Z)$ for $Z=G^{p+1}(J)\subseteq J$. This controls a smaller domain than needed. An argument about which elements of J are actually used could pay off again. Even a theorem for every rigid-seeded iterate would still leave other arguments of the enclosing T and Y to check.
