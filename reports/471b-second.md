# 471b. Why bare self-application survives the last two calls

**Row 2 of the [57-bit list](../results/orders60.tsv) normalizes and loses to [w218](383-triple.md).** The useful trick is to keep track of which operations can actually come back from an application. One exceptional shape in the natural closure class would break the last step. Its absence is an invariant.

Use full β-normalization without η and unshared BLC syntax. Application is left-associated. Put $C_n=\lambda f z.f^{[n]} z$ with brackets for iteration and $V^k=\lambda z.V^{[k]}z$ for positive composition powers. In the closed classes used below all generators reduce to abstractions, so a first power can keep the generator by β alone.

~~~text
M = λf z.f (f z)
T = λa b c.c (b a) M
L = λu.u (u T)
(λx.x x) L
010001101000011001100000000101100111011100000011100111010
~~~

Define
$$
 K(v)=\lambda y.y\,v\,M,\quad F(v)=T v,\quad
 J=T T,\quad Z=J T T,\quad A=M J T .
$$
Thus $F(v)w=K(w v)$, $J w=K(w T)$, $K(v)T=K(M v)$. Here and below equalities are β-conversions. In particular
$$
 J^{[2]}w=K(K(M(w T))),\qquad Z=K(M J),\qquad A=K(Z).
$$

## The launch

The [checker](../continuation57.py) takes six closed contractions to $\lambda z.z\,B\,M$ with $B=L T T J$. Then 33 head contractions give
$$
 B\to^* A(A M) J G M,\qquad
 G=T J M J J M\to^* A(A M) J M
$$
where the second reduction takes eight steps. Since $A(A M)=Z(Z M) Z M$, put
$$
 X=Z^{[2]}M\, Z\, M,\qquad Y=X J .
$$
The required subterm is simply **$Y(Y M)M$**.

## The old values

Use descriptions up to β-conversion. Let S comprise the even numerals of index at least two and all finite nestings of $K(v)^p,F(v)^p$ on S, for $p\ge1$. S is closed under application and all its values have normal forms. Here is the stage proof, extending [473, row 18](473-third.md).

For readback allow auxiliary normal variable-headed terms and their positive powers starting at the bottom stage, keeping a variable-headed term separate from its first power. Numeral application gives $C_m C_n=C_{n^m}$ or raises an operation to a composition power. Powers multiply exponents. A variable-headed power on an input with a normal form constructs a finite neutral chain. These rules settle the initial stage.

Add $K(v)$ for all old v and positive powers of those generators, then repeat with the enlarged class. Take the union of all finite K stages. Add $F(v)$ for **all** old v and positive powers of these generators, follow with K closure again, and continue for any finite number of F stages.

In either single stage a new generator takes old arguments to old results, since $K(v)w=w v M$ and $F(v)w=K(w v)$, with the old class K-closed at an F step. Iterating proves the same for new powers, and readback follows by using a fresh variable as argument. On a new w, the subexpression $w v$ in either rule is already old, so these results also return to the old class. Finally an old generator on a new argument either raises its exponent, builds a neutral using this readback or uses the same K and F formulas with old v. The resulting K is available even during a K step. Iterate to handle old powers. At unions any two descriptions lie together at some finite stage. The computation on closed S values never needs the auxiliary neutral class. All resulting numeral indices remain even.

**Shape invariant.** In this calculation an application on S never needs to return a bare $F(v)$, with exponent one. A numeral creates a numeral or a power with exponent at least two. An F call returns a K. A K call ends with a smaller application to M. For powers use the final call of the iteration. This is induction on the finite application derivation above. In particular every result is *good*, where good means that the description is not a bare $F(C_n)$.

## Admitting T powers

Let U contain S, the powers $T^m$ for $m\ge2$ and recursively $K(v)^p$ with $v\in U$, $p\ge1$. It is closed under composition powers. The following three facts hold.

1. Every U operation on S gives a good S result.
2. Every nonnumerical S description on U returns to S. Numerals applied to U stay in U.
3. For $s\in S$, $s T$ belongs to U, and belongs to S for nonnumerical s.

For the first two, induct on the number of additional K layers in U. The base S case follows above. A power of T on s gives $F^{[m]}s$ with at least two layers, hence good. For the new $K(v)$ acting on an old w evaluate $w v M$. If w is a numeral, iterate v on M using the preceding level. Otherwise $w v$ is in S by the preceding level, and the final M gives a good result. Positive powers iterate this rule. Once a U operation has the first property, the second follows immediately from the formulas for K and F on this operation, then iteration. The third follows in the same way using $T s=F(s)$, or a power of T of even exponent in the numeral case.

Write $D(v)=K(K(v))$ and $W=S\cup\{D(v):v\in U\}$. In particular $W\subset U$. For $w\in W$ we have $w T\in U$, since $D(v)T=K(M K(v))$. The same holds for $w=K(v)$ with $v\in U$. Thus
$$
 J^{[2]}w=D(M(w T))\in W
$$
for all these inputs. The result always has a D description.

## The last shape test

Z maps W to either a good S result or a D result. Indeed $Z w=w (M J) M$.

* On $C_n$ this is $J^{[2n]}M$, giving a D result by pairing.
* On $K(v)$ with $v\in S$, or with $v=K(u)$ for $u\in U$, the first application gives $J^{[2]}v\,M$, good in S. Extra calls of the same K in the S case stay in S. Apply the last M.
* On $F(v)^p$ the first call gives $K(J^{[2]}v)\in U$. Further calls give S by property 2. In either case the final M gives good S.

Consequently $Z M$ is D and $Z^{[2]} M$ belongs to S. For any $s\in S$, $s Z M$ gives a good S result or a D result. For a numeral, iterate Z on M. For $K(v)^p$ the first call gives $Z v M$ in S. For $F(v)^p$ the first gives $K(Z v)$ in U. In both cases further calls give S, then the final M gives good S. This proves the claimed alternatives for X.

Now $Y=X J$ belongs to S or is a power $J^n$ with n even.

* A numeral X gives the latter outcome. For $X=K(v)^p$ from S, or $X=D(u)$ with $v=K(u)$, the first call gives $J v M=K(v T) M$ in S. Any remaining calls preserve S.
* For $X=F(v)^p$, the first call gives $K(J v)=D(v T)$ in U. At $p\ge2$ the next call returns to S. If $p=1$, goodness forces v to be nonnumerical. Hence $v T$ is itself in S by property 3 and so is $D(v T)$.

When Y is in S, $Y(Y M)M$ is in S by closure. In the other case $Y M$ and $Y(Y M)$ are both D by pairing, and the last M returns to S. This proves full normalization.

## An upper bound for the unshared length

We detail the growth budget to separate termination from the size comparison. Use the functions of [473](473-third.md), $g(x)=x^2$, $P=\Phi_0,\ Q=\Phi_1,\ R=\Phi_2$, on increasing functions at least g for integers from two. In particular $P u(x)=u^{[2^x]}(2)$ and $Q u(x)=(P^{[x]}u)(2)$. Each transformation dominates the preceding one, and $P u\ge u^{[2]}$. On inputs $x\ge8$,
$$
 (P u)(x)\ge u^{[x]}(x),\qquad
 (Q^{[2]}u)(x)\ge(P^{[8(x+1)]}u)(x).
$$
The second estimate also holds replacing P by Q and Q by R. Indeed $R^{[2]}u\ge P(Ru)$. The final call of $R u$ in these $2^x$ calls has input at least $2^{x+1}$, so it supplies at least $8(x+1)+1$ transformations Q from two. The last Q dominates P and suffices to cover increasing the input from two to x since the preceding transformations already exceed x at two.

Measure descriptions by the maximum of 8, the numerical index or power exponent, node count for a neutral, and one plus the payload measure for K or F. Include the exponent of any T power. As in 473 an old bound u on application and readback gives a bound $P^{[8]}u$ at each single K or F stage. The proof there uses at most two old operations or one and an increment on an old argument, one iteration to handle powers, then another such pair for new arguments. Readback uses a fresh variable. An old operation on new arguments needs at most one extra stage for the generator, then one to iterate it. Allowing all old payloads in F changes none of these bounds, as each payload is covered by the input measure. Thus at input x the K closure after any F stage costs at most $Q^{[2]}$ on the old bound, since the two inputs need at most x nested K layers. Starting at $Q g$, allowing the initial K closure and up to x F stages bounds all S operations and readbacks by
$$
 (Q^{[2x+3]}g)(x)\le(R^{[2]}g)(x).
$$

For U the same estimate supplies a simple further budget. Starting with S, allow the T powers, then one additional K layer at a time. At each level first bound U on S, then S on U. A T power adds at most x F layers. For a new K on S use at most two previous operations or an iteration of the preceding operation. Then iterate the new generator. For a nonnumerical S generator on U use one U-on-S operation followed by a single S operation or increment, then iterate. Numerical powers only require multiplying exponents. These fit in eight P transformations per level by the same iteration inequality. With at most x extra K layers plus the T step, $Q^{[2]}(R^{[2]}g)$ suffices. The isolated operation $s T$ requires at most one F construction and the same old application rules. For slack take $u=R^{[4]}g$ throughout, also covering this operation.

Above these bounds there are only finitely many displayed cases and fixed kinds of loops. In particular a J pair on W uses $w T$, multiplication by two and two K constructions. A Z call uses at most one loop of J pairs or a loop of old operations, each with count at most the starting measure. Computing $X$ can iterate Z, then Y and the last expression need only old iterations or J pairs. For explicit slack, use fewer than 100 consecutive operations in each straight portion (each displayed conversion uses fewer than ten), and at most four nested loops of this kind. Start at measure at least 128. One P transformation covers 100 operations, another covers an iteration of that straight portion. Even allowing 100 such loops in sequence at each nesting depth, ten P transformations suffice by alternating these estimates. Allow 32 for the final readback, outer syntax and quadratic conversion of node count to bits as well. This gives
$$
 N\le (P^{[32]}u)(128)\le (R^{[6]}g)(2).
$$
For the last inequality, $R^{[2]}u\ge (Ru)^{[4]}$, and two calls of $Ru$ from two suffice. The second receives an argument exceeding 128 and hence supplies at least 128 Q transformations on u at two, enough to reserve a last P to cover the larger starting argument. The w218 index already dominates $(R^{[8]}g)(2)$ at level six by [466](466-ladder.md), long before its actual level. This proves the comparison.

Run `python3 -BO continuation57.py`. The finite reductions are checked by substitution. The class invariants, closure and uniform budget are handwritten.
