# 525. Protect every possible survivor

[Prover](../survive525.py) · [Finite checks](../test_survive525.py) · [The nonerasing rule](520-seal.md)

An eraser can destroy the one occurrence that looked wrong and keep the one that makes a numeral. For example, with $K a b=a$,

$$
 \lambda z y.K\,(z y)\,(z z)=_\beta C_1 .
$$

Finding the bad occurrence $z z$ settles nothing. We can instead ask whether **every route to the head that survives** would give z an argument independent of y. That is sufficient even with arbitrary erasers.

Use $M=C_n=\lambda f x.f^{[n]}x$, full normal-order β reduction and no η. Supply M freely and score only literal numerals. Every successful label of this prover excludes positive scores for all inputs from its indicated cutoff. This bounds the running maximum by a constant including possible earlier hits. It leaves zero and normalization open.

## A huge answer with the wrong final argument

Consider rank **29351155** at 38 bits.

~~~text
00010110000001010111011010011101000110
λm.m (λa b.a a b (a b)) (λa.m)
~~~

Write $T a b=a a b (a b)$. The seed $K M$ discards its argument. Its first update satisfies

$$
 T(K M)b=M b M=b^{[n]}M.
$$

Put $R_p b=b^{[p]}M$. For positive n and p,

$$
 R_p C_t=C_{f_p(t)},\qquad f_p(t)=n^{t^p}\quad(t>0).
$$

Indeed $C_t$ acts on an index v by $v\mapsto v^t$, and we apply it p times starting at n. Now $R_p R_p=R_p^{[p]}M$ has numerical index $h_p=f_p^{[p]}(n)$. Consequently

$$
 T R_p b=C_{h_p} b (R_p b)=b^{[h_p+p]} M .
$$

**Exact result.** At zero the answer is $K C_0$. For $n>0$ the answer is $R_{p_n}$ where $p_1=n$ and $p_{i+1}=p_i+h_{p_i}$. It normalizes everywhere and never scores. At two we already have $p_2=2+2^{256}$ since $f_2(2)=16$ and $f_2(16)=2^{256}$. Yet there is only one initial binder. No matter how long the chain becomes, its final argument is the closed M.

## A grammar that needs no size recurrence

Use a fresh rigid z and later a second variable y. If the answer were $C_k$ with $k>0$, exposing both would give a single operand at head z, **and the operand's normal form would contain y**. The judgments below prevent this observation.

* G is the protected class. Use the ordinary variable, abstraction and application rules of untyped syntax on G, except that **z has no variable rule**. In particular any term containing no z is in G. The free probe y has grade G.
* B means G with a representative having no free variable except possibly z. Call such a representative local. Every $z t$ for local t is B. This is safe even if t itself has no protection at all.
* D consists of local terms that send B to B. Introduce B into D, and z into D. An abstraction whose body gives B on a fresh B assumption can also enter D. Use $D B\to B$ and allow positive composition powers of D.
* E is a class of **closed** expressions. Include I, positive numerals, E applied to E, positive powers of E and the abstractions certified below. Positive powers are $[u]_q=\lambda x.u^{[q]} x$, $q>0$.

Use finite typing derivations throughout. Classes may be assigned by giving a forward β reduct of the appropriate kind. Scope is checked on that representative. For example, having no free variables suffices for B, but a G variable of unknown scope cannot be used as B. The search tracks the three possibilities closed, local and unrestricted.

In the first policy an abstraction enters E when it sends a fresh E to E and sends z to B. Such abstractions and their positive powers have the stronger class S. Use

$$
 S z\to B,\qquad E z\to D.
$$

The second policy admits any closed abstraction sending E to E and D to D. Only those additionally sending z to B, and their powers, get S. Here we may also use $E D\to D$. Both policies use substitution of a supplied derivation for a fresh assumption. Symbols representing an entire class never imply equality of the concrete terms at different occurrences.

The 38-bit example works in the first policy. The seed belongs to S. For arbitrary $a:S$ and $b:E$, $a a b(a b):E$. On the special input z we have $(a a)z:D$ and $a z:B$, giving $(a a)z(a z):B$. Hence T preserves S. This argument discovers why the chain cannot acquire y at its end without calculating its length.

## Why the transfer rules hold under erasure

Here are details about the potentially circular part of the proof. We use [finite weak-head cost](115-spine.md). On a term with such a cost, a head contraction decreases it strictly and every forward β reduction can only decrease or preserve it. Exposing a head prefix costs at most as much as exposing the term with more operands. Whenever we reduce a term that was going to normalize to $z W$ with y in the normal form of W, confluence preserves that observation.

First a closed E with finite weak-head cost has a reduct which is I, a numeral, a certified abstraction, or an explicit power of an E. Induct on the cost and then the size of the finite derivation. In an application expose the left E by induction. I returns its operand, a numeral produces a power, a certified abstraction gives E by substitution, and a power applied to an E expands into an E application tree. Each such computation spends a head contraction before the next induction. If an E is a power and is being observed with at least one argument, its base must itself reach weak head. We can therefore expose that base too. Nested powers combine by multiplication, powers of I and numerals collapse in kind. Formally descend through bases using the cost of the application to a fresh argument. A power consumes a head step and then forces its base with an argument. Replacing that argument by a fresh variable can only shorten its head computation. Thus in an applied E the exposed power may be taken over a certified abstraction.

Now consider a proposed bad observation from a G term with any finite stack of G operands. Induct on its head cost, breaking ties by derivation size. An application puts a G argument on the stack. A lambda consumes one by substitution, or stops with a lambda. A free G variable cannot have head z. A special $z t$ either has extra operands or its sole operand is local. In neither case is the observation possible.

The extra rules have the following reductions in this induction.

1. For a D acting on B, the cases B and z use G application with locality and the special rule respectively. The abstraction and power rules spend a contraction and return B by substitution or finite iteration.
2. In the first policy consider $(e z)b$ with $e:E$ and $b:B$. I or a numeral gives $z b$ or $z^{[q]} b$, which is B. A certified abstraction sends z to B. For its power the innermost application already gives B and all the outer copies are closed, so they preserve B by G application. The same power argument proves $S z:B$ in either policy.
3. In the second policy an E acting on D preserves D. I and numerals use identity and composition powers. Certified abstractions use their D premise. Again any power expands by a head contraction before use of the induction hypothesis.

In each transfer case the actual call being justified consumes a contraction before a recursive body judgment is needed. Ordinary weakening and rebuilding applications use only finite derivations. The induction never assumes a discarded subterm normalizes. In particular it would be unsound to give the first policy unrestricted $E D\to D$ merely from its test at z.

## Experiment

The search uses exact closures, pending powers and three scope classes. For an iteration it tries up to u steps, with $u=1$ or 4, then checks an invariant on an arbitrary member of the chosen class. Observation requires $P M z:G$, so the second probe y is legal. Limits give no judgment. It also tries a β simplification.

Run `python3 -B -m unittest test_survive525`, `python3 -B round521.py -j 4` and `python3 -B controls521.py`. On the [incoming pool](514-operators.md) there are nine successes, seven exclusive to this prover. Disabling transfer loses those seven. All nine used the first policy at cutoff one. The second policy adds no coverage here. The finite controls include the erasing counterexample above and bounded checks on all closed programs through 20 bits. The mathematical argument is separate from these checks.
