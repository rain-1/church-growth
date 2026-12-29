# 444. Inserting a box between arbitrarily long runs

The first open family in [442](442-focused.md) has two different repetition counts. One occurs inside a supplied argument. The other iterates a new function on that argument. **Both repetitions can be handled without a length bound** if the insertion preserves two specified carriers. The restriction is genuine. A 34-bit constant passes the older V test but fails the new sufficient condition.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

This is a result about an internal application in wrapper 136 under full β-normalization without η. [445](445-gate.md) uses it to prove the second iterate of the new X. The case $A_2$ and full normalization of the whole wrapper remain open. The source already has a weak head.

## The exact target

Use the notation of [443](443-phase.md). Thus $m=2p+2\ge4$, $K=2^m$, $d=2K$, $D(g)=B g$, $C(v)x=v(D^m x)$. Write $g^{[j]}x$ for j applications of g to x. Take N and r rigid and v Good, meaning $C(v)\in V\to R$. In particular v may be rigid. Recall

$$
 \begin{aligned}
 X(v)&=C(D(C(v))), & T(v)&=C(D^{m+1}(X(v))), & Y(v)&=C(D(T(v))),\\
 P v&=D^{m+1}(Y(v)), & g&=N\circ P, & A_N(v)&=P v\circ(D^{m-1}g)^{[2]} .
 \end{aligned}
$$

Put $Y=Y(v)$, $U=(D Y)^{[K]}$, $f=C(A_N(v))$, $X'=X(A_N(v))$, $x_1=X' r$. At the source height $m=24$ we need a test involving $K=16\,777\,216$. The open sufficient condition for $X' x_1\in E^2(L)$ from 442 is

$$
 x_1^{[K]} w_t\in A \quad\text{for all }t\in V,\qquad
 w_t=U(D^m t).
$$

As before R is the rigid normalizers, H all normalizers, $E(s)=s\to s$, $V=\bigcup_s E(s)$ over carriers $R\subseteq s\subseteq H$, $G(s)=(s\to H)\to R$, $L=\mu G$ and $A=L\to H$. Arrows are by application on open terms modulo β.

## The two tests

Take the phase diagram from 443. Write $c_0=c,c_1=d'$, $a_0=a,a_1=b$, $M_i=c_i\to a_i$, $J=E(M_0)\cap E(M_1)$, $Z=G^{p+1}(J)$. In particular

$$
 c_i=G^p(M_{1-i})\to L,\qquad L\subseteq Z\subseteq J .
$$

The lower bound follows from $L\subseteq J$ and $G(L)=L$. The upper bound is the return lemma of 443. Call t compatible if

$$
 t\in E(M_0\to H)\ \cap\ E(M_1\to H).
$$

This implies $t\in V$. Every rigid and the identity qualify because they preserve every carrier. Also $D(k)$ qualifies whenever k preserves both $M_i$, for example when k is a rigid or the identity.

**Theorem.** For every compatible t and **every** $j>0$,

$$
 x_1^{[j]}w_t\in E(Z)\subseteq A .
$$

In fact $w_t$ may be replaced by any y satisfying $y^{[K]}:R\to J$. In particular any operator preserving J works. This permits any finite composition of compatible insertions $D^m t$ and blocks $Y(v')$ with Good parameters $v'$ at this same height.

## How the inserted operator finds its way back

Fix i. Lift preservation of $M_{1-i}\to H$ through D, using $D(k)u z=u(k(k z))$. Here is the full sequence of carriers preserved.

| Power of D on t | Preserved carrier |
|---|---|
| 1 | $G(M_{1-i})$ |
| $2p-1$ | $G^p(M_{1-i})$, by another $p-1$ pairs of lifts |
| $2p$ | $c_i$ |
| $2p+1$ | $M_i$ |
| $2p+2$ | $E(M_i)$ |

Doing this for both i gives $D^m t\in E(J)$. Now $w_t z=D^m t(Y^{[d]}z)$ by precomposition. The invariant of 443 proves that $w_t$ preserves J. This step works equally well with any number of Y applications.

## The larger domain for the middle calculation

We need to show that the outer iteration can make use of what the inner one preserves. The key is to enlarge the domain used in [441](441-arrow.md). Put $I=\{u\in H\mid C(u)\in V\to R\}$ and $b_Y=D^2Y$. Then

$$
 b_Y^{[K/2]}:G(J)\to I .
$$

Indeed for $z\in G(J)$ we have $(b_Y^{[K/2]}z)a=z(U a)$. We claim $U a\in J\to H$ whenever a is rigid or $a=D^m t$ for **any** $t\in V$. Fix $s\in J$. Then $U a\,s=a(Y^{[d]}s)$, immediate for rigid a. In the other case apply to a fresh rigid q to get

$$
 Y^{[d]}s\big((D^{m-1}t)^{[2]}q\big).
$$

The argument preserves $V\to L$ by the guard calculation of [440](440-guard.md). The last-application lemma in 443 applies to $Y^{[d-1]}s\in J$. This proves the claim by the fresh-variable test. Thus $z(U a)$ is rigid on both families, proving normalization on the first and Good on the second. Notice that this is a single application of $U a$ on J. It does not show that $U a$ preserves J.

By 440, P normalizes on Good inputs. Thus $g^{[K]}:I\to R$ by rigidity of N. Lift these two maps through p pairs of boxes with results H and R. Using $4^p=K/4$ gives

$$
 \mathcal M=(D^{m-2}g)^{[4]}\circ(D^mY)^{[2]}
 \colon Z\to G^p(R)\subseteq G^{p+1}(R).
$$

The intermediate carrier is $G^p(I)$. The final inclusion follows from $R\subseteq G(R)$ and monotonicity.

## Why one successful entry is enough

The open equations of 441 give

$$
 f y z=D^m y(\mathcal M z),\qquad
 x_1 y z=f(f y)\big((D^{m-1}r)^{[2]}z\big).
$$

If $y^{[K]}:R\to J$, then $D^m y:G^{p+1}(R)\to Z$ by $p+1$ paired lifts. Hence $f y\in E(Z)$. Every member of $E(Z)$ meets the original entry condition because $R\subseteq Z\subseteq J$. Thus $f(f y)\in E(Z)$ as well. Finally $D r$ preserves $G(J)$ by rigidity, so $D^{m-1}r$ preserves Z. The equation for $x_1$ proves $x_1 y\in E(Z)$. The same entry condition now holds again. Induction proves the theorem, and $E(Z)\subseteq A$ follows from $L\subseteq Z$.

## A concrete boundary

Take a free rigid variable r, $k=\lambda x.x$, $\Delta=\lambda x.x x$ and $\Omega=\Delta\Delta$. Define

~~~text
s = λu i. i Δ Δ
e = λw. w s
t = λz. e
w = λz. r (z r k)

t = 0000011000000101100001101000011010
~~~

Both t and w are β-normal. The constant t preserves H, so it belongs to V. For $z\in c_i\subseteq E(L)$, $z r\in L=A\to R$ and $k\in A$. Hence $w z$ is rigid, giving $w\in M_i$. But

$$
 (t r)w\ \to^*\ r((s r) k)\ \to^*\ r(\Omega).
$$

The final term has no full normal form because its only redex reproduces it. By confluence $t r\notin M_i\to H$. Since $r\in M_i\to H$, both compatibility tests fail. **Compatibility is strictly stronger than membership in V.** We have no counterexample to the unrestricted residual test. A natural next target is the particular orbit $w_t^{[K]}R\subseteq J$, which asks less than preservation on the whole carrier.

## Replay

[ForestInsert.lean](../Church/ForestInsert.lean) checks the conditional theorems under the same [algebra assumptions](../Church/ForestAlgebra.lean) as 443. The lambda interpretation, the derivation from the source and the separation argument are handwritten. [phase49.py](../phase49.py) checks the source, signs, syntax and exact six contractions to $r(\Omega)$, including the outer rigid head.

~~~sh
lake build Church.ForestInsert
printf '%s\n' 'import Church.ForestInsert' 'open Church.ForestReset.Algebra' \
  '#check at24Insert' '#print axioms mixed' '#print axioms firstResidual' \
  '#print axioms at24Insert' | lake env lean --stdin
python3 -BO phase49.py
python3 -BO -m unittest test_phase49 test_focus49 test_reset49 test_ladder49 test_semantic
~~~
