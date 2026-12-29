# 442. Two tests instead of a universal input type

The arrow theorem of [441](441-arrow.md) proves that $X(A_1)$ sends an endomorphism of A to an endomorphism of $E(L)$. Can we just repeat it? **No. A 25-bit normal form defeats this proposal.** We can restrict the proof obligations to the inputs that actually arrive. This handles a provably larger class and leaves one explicit family of tests for the next iterate.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

We study full β-normalization without η. Weak-head termination of this 49-bit source is known. Its full answer and the nested case $A_2$ remain open.

## A small adversary

Use $H,R,L,A$ from 441. Let $\Delta=\lambda z.z z$, $\Omega=\Delta\Delta$ and take

~~~text
0000010110100111000011010
y = λa b. b b (a Δ)
~~~

This is a closed β-normal form in A. Indeed $L\subseteq A$ implies $\Delta\in A$ since $t t\in R$ for $t\in L$. Then $t\Delta\in R$ for $t\in L$, proving the claim about y. However for a fresh r,

$$
 y(y r)\ \to^*\ \lambda b.b b\big(\Omega(r\Delta)\big).
$$

The three contractions first open the outer y, then the inner y, then apply the inner result to $\Delta$.

**Why this matters in the actual context.** Use distinct bare rigid variables for N, v and x in [441](441-arrow.md), and put $X'=X(A_N(v))$. Unfolding $X' x y$ exposes $f(f y)$ under the head calculation, with $f=C(A_N(v))$. Reducing the inner $f y$ exposes $D^m y$. The precomposition law, used under lambdas, exposes $y^{[2^m]}z$ on a bound variable z. Each box doubles the multiplicity on the next fresh argument. The innermost two copies yield a literal $\Omega$.

A divergent subterm alone would prove nothing in general. Here every binder of B, composition, y and the blocks with bare rigid parameters uses its argument. Such terms remain non-erasing after a β step, by substitution. Once a closed occurrence of $\Omega$ is marked, a step at the mark reproduces it. A step above it either carries it along or copies it at least once. Reductions elsewhere leave it intact. Hence this reduct has no full normal form, and confluence gives the same conclusion for $X' x y$. In particular $X' x\notin E(A)$ even when x is a fresh variable. This says nothing about weak-head divergence.

[The search](../focus49.py) enumerates closed non-erasing β-normal forms containing a literal $\Delta$ by BLC length through 25. It tries up to twelve leftmost contractions on $y(y r)$ with a syntax budget, then independently replays the paths and checks the marked subterm. Candidate 53 gave the display above. This is a bounded search result with no unrestricted minimality claim.

## Which arguments are actually used?

Fix even $m=2h+2\ge4$, $K=2^m$, rigid N and Good(v). Use $Y=Y(v)$, $U=(D Y)^{[K]}$, $g=N\circ P$, $b=D^2Y$ and $X'=X(A_N(v))$. As in 441, V is the union of endomorphisms of all carriers. Say that x passes when

$$
 x^{[K]}(U a)\in A
 \qquad\text{for all }a\in R\cup\{D^m t\mid t\in V\}.
 \tag{1}
$$

Every $x\in E(A)$ passes, since $U a\in A$ by 441. We prove that **every x passing (1) satisfies $X' x\in E^2(L)$**.

The previous proof typed the action of x separately. Instead combine it with b before assigning types. For $z\in L$ let

$$
 u=b^{[K/2]}\big((D x)^{[K/2]}z\big).
$$

Then $u a=z(x^{[K]}(U a))$. Condition (1) gives a rigid for both test families. The first proves u normalizes by the fresh-variable test. The second proves Good(u). This gives $u\in I$, exactly the input required by $g^{[K]}$.

The crucial lifting fact works for **a pair as a unit**. If $s^{[2j]}\circ t^{[2j]}$ sends $J_1$ to $J_2$, then $(D t)^{[j]}\circ(D s)^{[j]}$ sends $J_2\to q$ to $J_1\to q$ for every common result q. On a further argument the precomposition equation gives the original pair in its original order. Applying the fact twice restores the order of the lifted pair. No type for the intermediate result is required.

After h pairs of lifts with alternating results H and R, we obtain

$$
 (D^mY)^{[2]}\circ(D^{m-1}x)^{[2]}\colon L\longrightarrow G^h(I),
 \qquad G(s)=(s\to H)\to R .
$$

Follow with $(D^{m-2}g)^{[4]}$ to reach L. In the equation for $X' x y z$ this is precisely the argument supplied to $D^m(f y)$. For $y\in E(L)$, 441 gives $f y\in E(L)$, so $D^m(f y)$ preserves L. This proves the claim.

## A strict gain

Take a fresh r, $k=\lambda w.w$, and

$$
 u=\lambda c.r(c k),\qquad x=\lambda a.r(a\,r\,u).
$$

This x fails the old test. The normalizer $a_0=\lambda s c.c(\lambda w.w\Delta\Delta)$ is in A because it ignores s and returns a normal form. Yet $x a_0\to^*r(r(\Omega))$.

To prove (1), every argument in the first family gives $U a\,r\,u=a(Y^{[2K]}r)u$, which normalizes by 439 and rigidity. For the other family,

$$
 U(D^m t)\,r\,u=Y^{[2K]}r\big((D^{m-1}t)^{[2]}u\big).
$$

By the last-application lemma of [440](440-guard.md), it suffices that the argument preserve $V\to L$. On $w\in V\to L$ it gives

$$
 r\big(w((D^{m-3}t)^{[8]}k)\big).
$$

Choose a carrier preserved by $D^{m-4}t$. Then $D^{m-3}t$ preserves its endomorphisms and k belongs to them. Thus the argument of w is in V. This calculation works for any k preserving **every** carrier. In both families x returns a rigid after one application and continues to return rigids. It passes (1).

The small automatic rule in [focus49.py](../focus49.py) accepts a closed abstraction $\lambda r.\lambda a.r\,q_1\ldots q_j$ with $j>0$. Each q can be a, $a r$, or $a r(\lambda c.r(c k))$ with k the identity or a normal rigid expression headed by r and independent of a and c. The first observation uses $U a'\in A\subseteq H$, the second tests it on $r\in L$, and the third uses the calculation above. The same observations normalize on a rigid input. Since the outer r stores all results, any finite list works. This is a sufficient rule for the enclosed x on rigid r, with a miss leaving the question open.

## The remaining family

Start $x_0=r$, $x_{i+1}=X' x_i$. At level zero (1) holds by rigidity. At a positive level suppose $x_i\in E^2(L)$ has already been proved. Then for rigid a we have $U a\in E(L)$ since $U a\,z=a(Y^{[2K]}z)\in R$ whenever $z\in L$. Repeating $x_i$ therefore keeps this result in $E(L)\subseteq A$. **Only the second family remains**,

$$
 \forall t\in V,\qquad
 x_i^{[K]}\big((D Y)^{[K]}(D^m t)\big)\in A .
 \tag{2}
$$

The Lean theorem **orbit** proves $x_j\in E^2(L)$ assuming (2) for $1\le i<j$. We have no general proof of (2) at $i=1$. Even a proof for all these rigid-seeded iterates would leave the use of X on the other inputs required by the enclosing block. This is a reduction of one proof obligation.

## Replay

[ForestFocused.lean](../Church/ForestFocused.lean) checks the paired lift, the sufficient test, its inclusion of the old class, the single positive tester and the conditional orbit in the [abstract algebra](../Church/ForestAlgebra.lean). The open-term interpretation, the two nonmembership arguments and the extension to multiple observations are handwritten. The executable checks include the literal source, six small box heights and negative controls for the probe recognizer.

~~~sh
lake build Church.ForestFocused
printf '%s\n' 'import Church.ForestFocused' 'open Church.ForestReset.Algebra' \
  '#check focusedX' '#print axioms focusedX' '#print axioms testAccepts' \
  '#print axioms orbit' | lake env lean --stdin
python3 -BO focus49.py
python3 -BO -m unittest test_focus49 test_reset49 test_ladder49 test_semantic
~~~
