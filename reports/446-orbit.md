# 446. The third iterate and every finite iterate

**The third iterate is the first instance of an induction.** At the actual height of wrapper 136 we prove

$$
 \forall j\ge 0,\qquad X(A_1)^{[j]}r\in E^2(L)
$$

for every rigid r. This implies existence of full β-normal forms, without η. The proof works at every even height from eight and allows the rigid heads and the Good starting parameter to change between applications.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

The source has a weak head. Its full answer is open. The theorem concerns the inner operator of $A_2$. [448](448-outside.md) describes the next enclosing applications and the point where a direct reuse of this proof fails.

## Why the third iterate looked different

Use open terms modulo β-conversion. H is all normalizers and R those with a free head and no initial lambda. Carriers lie between R and H. Arrows are by application. Write $E(s)=s\to s$, $V=\bigcup_s E(s)$, $G(s)=(s\to H)\to R$, $L=\mu G$, $A=L\to H$, $O=E(L)$. Thus $L=A\to R$ and $L\subseteq O\subseteq A$ by [441](441-arrow.md).

Fix $m=2p+2$, $p\ge3$, $K=2^m$. At the source $p=11$ and $K=16\,777\,216$. Bracketed exponents count repeated applications. Let $D(g)=B g$ and $C(v)x=v(D^m x)$. The blocks from [431](431-combs.md) are

$$
 \begin{aligned}
 X(v)&=C(D(C(v))), & T(v)&=C(D^{m+1}(X(v))),\\
 Y(v)&=C(D(T(v))), & P v&=D^{m+1}(Y(v)),\\
 g&=N\circ P, & A_N(v)&=P v\circ(D^{m-1}g)^{[2]} .
 \end{aligned}
$$

Take N rigid and v Good, meaning $C(v)\in V\to R$. This includes every rigid v. Set $X'=X(A_N(v))$, $f=C(A_N(v))$, $Y=Y(v)$ and $W=(D Y)^{[K]}$. With $v=A_0$ rigid we have $A_N(v)=A_1$.

[445](445-gate.md) proved $X'(X' r)\in E^2(L)$. The proof tracked the action of an inner expression on $Z=G^{p+1}(J)\subseteq J$. At the next step it seemed to need that action on the larger J. Our solution is to keep a second observation of what a term can do. For every phase with operator type M, consider **both** $M\to M$ and $M\to H$. The first records closure. The second asks only for normalizability on M. The very same application preserves both types. The second is the missing input for the next induction step.

## 1. Change one more result

Keep the outer test from 445,

$$
 S=U\to L,\qquad U=G^p(S\to O)
$$

with the least S on $[L,O]$. Use the following arrow results, from inside to outside, for the two phases of the inner Y calculation.

~~~text
445   H R L O H R ... H R
446   H H L O H R ... H R
~~~

Define
$$
 B_2(M)=(M\to H)\to H,\qquad
 \Pi(M)=G^{p-2}((B_2(M)\to L)\to O),\qquad
 [v;s]=\Pi(s\to v)\to L .
$$

Choose the phases of [443](443-phase.md) with these cells. For $i=0,1$ let $h=1-i$.

$$
 a_i=[a_h;[O;a_i]],\quad c_i=[a_h;c_h],\quad
 L\subseteq a_i\subseteq c_i\subseteq O,\quad
 M_i=c_i\to a_i .
$$

For clarity, first solve $s=[b;[O;s]]$ by a least fixed point for each b. The solution decreases in b. Solve its monotone square for the first row and apply the solution once to obtain the other row. With the rows fixed solve the domain equations by the least construction with $a_i$ joined into $c_i$. The joins are redundant by the cell inequalities in 443. This still works because the modified stack is monotone and preserves $[L,A]$. Its last result is R, so it lands in V.

Put $J=E(M_0)\cap E(M_1)$ and $Z=G^{p+1}(J)$. Four facts will be used.

* $Y$ preserves J. The exchange proof of 443 uses only the bounds above and the common arrow results on both sides of each lift.
* $Z\subseteq J$. For $M=M_h$, $J\subseteq M\to H$ gives $G(J)\subseteq B_2(M)\to L$, hence $G^2(J)\subseteq ((B_2(M)\to L)\to O)\to R$. Repeat the arrow comparison $p-2$ times to get $G^p(J)\subseteq\Pi(M)\to L=c_i$. Consequently $G^{p+1}(J)\subseteq M_i\to R$.
* Every t in U preserves both $M_i\to H$. In 445 the ceiling induction used $U\subseteq G(s\to w)$ to bound a cell with tail s. That inclusion still gives $U\subseteq B_2(s\to w)$, so the same induction over the **least** rows and domains works here.
* Whenever $y^{[K]}:R\to J$, we have $f y\in E(Z)$ and $(f y)^{[K]}:R\to J$. This is the entry calculation of [444](444-insert.md) followed by the return inclusion. It only uses the seed, last-application and return lemmas, all available for this schedule.

These are checked for the new schedule in [ForestPhase](../Church/ForestPhase.lean), [ForestGate](../Church/ForestGate.lean) and [ForestInsert](../Church/ForestInsert.lean).

## 2. The invariant

Let $Q_i=M_i\to H$. Define three carriers

$$
 \begin{aligned}
 \mathcal D&=\{y\in H\mid y^{[K]}:R\to J\},\\
 \mathcal P&=E(J)\cap E(Q_0)\cap E(Q_1),\\
 \mathcal B&=\mathcal D\to\mathcal P.
 \end{aligned}
$$

The explicit normalizability condition in $\mathcal D$ lets a rigid head store its argument. Since $E(J)\subseteq\mathcal D$, every $x\in\mathcal B$ sends a member of $\mathcal D$ into $\mathcal P$ after **any positive number** of applications.

The probes are $a\in R$ or $a=D^m t$ for $t\in U$. For either family $W a\in E(J)$, because

$$
 W a\,z=a(Y^{[2K]}z).
$$

For rigid a this gives a rigid. In the other case $D^m t$ preserves J by lifting preservation of $M_h\to H$ with the remaining arrow results $H,L,O,(H,R)^{p-2},L,a_i,M_i$ in that order. This is precisely why choosing the second result H is allowed.

It follows for every $x\in\mathcal B$ that

$$
 x^{[K]}(W a)\in Q_i\to H \quad (i=0,1). \tag{1}
$$

We actually have $E(Q_i)$ here. Forgetting the result to H exposes a useful match of arrow types.

## 3. A weaker guard and the bridge

We need $P u$ to normalize. The following weaker guard suffices,

$$
 C(u):U\to L .
$$

In fact $L\subseteq U$ since $S\subseteq O\subseteq A$ and G fixes L. So applying $C(u)$ twice to a member of U gives a member of $L=A\to R$. The next argument in the X reset of 445 belongs to A. This yields exactly the rigid needed there. The remainder of the two-phase proof of $P u$ is unchanged. Let I be the carrier of normalizers satisfying this weaker guard. Then $g^{[K]}:I\to R$ by rigidity of N.

For $h=1-i$ put $B_h= B_2(M_h)\to L=(Q_h\to H)\to L$. Take $z\in B_h$ and form

$$
 u=(D^2Y)^{[K/2]}\big((D x)^{[K/2]}z\big).
$$

Precomposition gives $u a=z(x^{[K]}(W a))$. Condition (1) gives L for both probe families. The rigid probes prove normalization of u by the fresh-variable test. The others prove the weaker guard. Thus **the displayed pair maps $B_h$ into I**.

There is also a way back. For $y\in\mathcal D$ we know $(f y)^{[K]}:R\to J\subseteq Q_h$. Two arrow reversals with results H and L give

$$
 (D^2(f y))^{[K/4]}:R\to B_h .
$$

Indeed the lifted map starts on $(R\to H)\to L$, which contains R. The three operations now run from $B_h$ to I to R to $B_h$.

## 4. The outermost result is free

For an **arbitrary** carrier t put

$$
 \Lambda_{i,t}(s)=
 \big((G^{p-2}(s\to O)\to L)\to a_i\big)\to t.
$$

Unfold the phase equation once. It says exactly

$$
 M_i\to t=\Lambda_{i,t}(B_h).
$$

This is a stack of $2p$ arrows with results $O,(H,R)^{p-2},L,a_i,t$. Its even length restores the order of composition. The precomposition law $(D b)^{[n]}u\,z=u(b^{[2n]}z)$ halves each count at each lift. On a pair the lift reverses the order as well as the arrow domain, as proved in [442](442-focused.md). No type for the intermediate value inside the pair is assumed.

Lift all three operations along this stack. The factor is $4^p=K/4$. In order of execution on an argument z we get

| Operation on z | Resulting carrier |
|---|---|
| Start | $\Lambda_{i,t}(B_h)$ |
| $(D^mY)^{[2]}\circ(D^{m-1}x)^{[2]}$ | $\Lambda_{i,t}(I)$ |
| $(D^{m-2}g)^{[4]}$ | $\Lambda_{i,t}(R)$ |
| $D^m(f y)$ | $\Lambda_{i,t}(B_h)$ |

The composite is exactly $X' x y$ by the open X equation and the equation for $A_N(v)$. Hence

$$
 X' x y\in E(M_i\to t) \quad\text{for every t}.
$$

With $t=M_i$ in each phase we obtain preservation of J. With $t=H$ we obtain preservation of both $Q_i$. Together these give $X' x y\in\mathcal P$. We have proved **$X'\in E(\mathcal B)$**.

Every rigid belongs to $\mathcal B$. Induction now gives the entire orbit, even with changing admissible parameters. To retrieve the type of 445, $L\subseteq Q_i$ since $M_i\subseteq A$. Restrict (1) to L. This gives $x^{[K]}(W a)\in A$ on every required probe, so the theorem of 445 gives $X' x\in E^2(L)$. The zero iterate is rigid. This proves the claimed result at all indices.

## Replay and scope

[ForestOrbit.lean](../Church/ForestOrbit.lean) checks the computations above in the [abstract term algebra](../Church/ForestAlgebra.lean). The lambda interpretation and entrance from the 49-bit string remain handwritten. No estimate of the size of the normal forms is involved. [447](447-synthesis.md) gives the symbolic search for the observations. [448](448-outside.md) gives the boundary of the induction.

~~~sh
lake build Church.ForestOrbit
printf '%s\n' 'import Church.ForestOrbit' 'open Church.ForestReset.Algebra' \
  '#check third24' '#check orbitX' '#check orbit24' \
  '#print axioms orbitX' '#print axioms mixedOrbit' | lake env lean --stdin
~~~
