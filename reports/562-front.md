# 562. When a function can never inspect its argument

[The incoming census](561-census.md) · [Programs and ranks](../results/choice561/remaining.csv) · [Checker](../front562.py) · [Lambweh prover guide](https://github.com/rain-1/lambweh/blob/master/reports/provers/README.md)

Among the 131 surviving 40-bit candidates for a shortest enumerator, **77 diverge on every argument**. The same proof search excludes another **69 at 41 bits**. These counts give lower bounds on the number with this property. Three methods suffice, including two short arguments from the closed-term work on Lambweh.

## A program that returns a lambda before it starts looping

Consider the 40-bit source of rank 119801239, using the zero-based ranks of [561](561-census.md).

~~~text
0100011010000100000111001111000110011010

D = λa.a a
F = λa.(λb c.b (a (λd.c))) (a a)
P = D F
~~~

Use call-by-name weak-head evaluation, stopping at an exposed lambda or at a free atom with any pending arguments. Equivalence is ordinary β-conversion without η. Write $K x$ for the eraser $\lambda d.x$ when d is fresh. Then

$$
P\to F F\to^* \lambda c.F F\,(F(K c)).
$$

The source on its own reaches a weak head. With an argument x it reaches $F F\,(F(K x))$. Each new argument is more complicated than the previous one, yet the computation never needs to know what x was. The same head steps repeat with $F(K x)$ in place of x. This proves divergence for every x, including every Church numeral.

The general test is to apply a candidate U to a fresh rigid atom α. If $U\,\alpha$ never reaches a weak head, it can never demand α as operator. Replacing α by any term preserves every finite prefix of the head computation. Thus $U\,C_n$ has no weak head for every $n\ge0$. This excludes even the identity from its range by confluence and head standardization. Here $C_n=\lambda f x.f^{[n]}x$.

## First use the closed source

[Lambweh's guarded weight](https://github.com/rain-1/lambweh/blob/master/reports/provers/02-weight.md) works directly on many sources U, saving the application to α. Assign weight zero to each variable, add one at a lambda and take $\max(0,w(A)-1,w(B)-1)$ at an application $A\,B$. Require every path from the body of a binder to one of its own occurrences to have strictly more applications than intervening lambdas.

If the resulting weight is zero for a closed term, the term diverges at weak head. To prove this, consider a head contraction $(\lambda x.M)N\to M[x:=N]$. The original weight is $\max(w(M),w(N)-1)$. Expand the max expression after substitution, keeping the contribution from every application floor and every leaf. Each copy of N contributes at most $w(N)-1$ because of the strict path inequality. All the remaining contributions are already bounded by $w(M)$. Trailing applications preserve this inequality. Under closed head reduction each substituted argument is closed, so its internal binding paths are unchanged and the guard on every remaining binder persists. A closed term of weight zero cannot be an abstraction or a free head. It must take another step.

If this test fails for $U=A\,B$, we can contract just the outermost disjoint redexes of B in parallel and try again. A judgment on the resulting whole source transfers by β-conversion. Reducing the operand before duplication can matter. For rank 119753770 the expression

~~~text
D (λa.a ((λb c.b (a (λd.c))) a))
~~~

becomes $D\,(\lambda a.a\,(\lambda c.a\,(a\,(\lambda d.c))))$. The latter passes. Trying the full outer redex first would have copied the problematic expression.

## One exchange above a growing stack

The 40-bit case of rank 119807644 is exactly the first example in [Lambweh note 6](https://github.com/rain-1/lambweh/blob/master/reports/06-word-stacks.md). We recognize its argument permutation by executing a small open term.

~~~text
0100011010000101100000010111101011000110

D (λx.x (λy z.x z y) (λu.x))
~~~

Consider $D F$ or $F F$ with $F=\lambda x.x\,(G[x])\,(\lambda u.x)$, where G is an expression in x. Check on fresh x, y and z that $G[x]\,y\,z$ reduces by head steps to either $x\,z\,y$ or $x\,y\,z$. This identity can be instantiated freely. Set $T_0=F$ and $T_{i+1}=G[T_i]$. With two arguments $T_i$ reduces to F with those arguments exchanged or unchanged, by induction. Whether it exchanges is independent of the two arguments.

Each $F T_i$ takes a step to $T_i\,T_{i+1}\,(K T_i)$. If the arguments remain in order, the next demanded prefix is $F T_{i+1}$. In the exchange case we have

$$
F\,(K T_i)\,T_{i+1}
\to^* T_i\,(K(K T_i))\,T_{i+1}
\to^* F\,T_{i+1}\,(K(K T_i)).
$$

The first eraser drops $G[K T_i]$. The second exchange restores the desired order. Every stage uses at least one contraction and works with any further stack. This proves divergence. The checker uses at most eleven head contractions in the open identity test. A longer identity might thus be missed.

## Lazy closure flow with forwarded addresses

For the remaining proofs we adapt the ideas of [Lambweh's flow analysis](https://github.com/rain-1/lambweh/blob/master/reports/provers/04-flow.md). The root is $U\,\alpha$. The analysis seeks an overapproximation of possible weak heads, including the atom itself. It succeeds here only when the root set is empty.

A closure consists of a code subtree and an environment listing addresses for its free indices. Trim the unused tail of the environment. Equal syntax can share the same code. The key design choice is how to allocate addresses for call-by-name operands.

* For a variable operand, forward its current address unchanged. A variable passed through a hundred calls still points to the same suspended argument.
* Otherwise take the operand closure and truncate its environment tree to depth k. At zero keep the root code, replacing every child address by a wildcard. At positive depth retain a further layer of each child from its existing truncated address. Use this finite tree as the address.

An address determines a slot, which stores the full **abstract** closures mapped to that address. The environment entries of each such closure are themselves depth-k addresses. This finite representation may merge different arguments and keeps all of their possible returns.

Start by demanding the root. Maintain sets of returned lambda closures and atom results for every demanded closure and slot. The following rules only add facts.

1. A demanded variable demands its slot and inherits its results. A demanded slot demands every suspended closure recorded there and inherits all its results, including future additions.
2. A lambda returns its closure immediately. The atom returns itself.
3. An application demands its operator. An atom result propagates unchanged. For each returned lambda, bind its argument by the address rules above, recording the suspended operand if necessary. Demand the body in the extended captured environment and propagate every body result back to the application. No operand result is needed just to enter the body.

The code records each dependency once. A new dependency receives old results immediately, and a new result is sent to old dependencies. A newly stored operand in an already demanded slot is linked immediately. A queue of these events makes the analysis reproducible. Stopping at 4,000 events or seeing any root result yields no proof. Only saturation with an empty root succeeds.

**Soundness.** In concrete call-by-name evaluation one may forward a variable binding to its saved argument, since looking up the variable would reach precisely that suspension. Relate concrete closures to abstract ones by giving every concrete binding its chosen address. The represented suspended argument must be recorded in that slot, with a similarly related captured environment. This relation is well founded on finite concrete environments even when abstract slots refer to themselves.

At saturation, induct on any finite concrete return from a demanded related closure. The variable case follows from the slot rule. The lambda and atom cases are immediate. For an application, the operator subderivation supplies its abstract result. If it is a lambda, the application rule has already recorded the operand or forwarded an existing address. Thus the extended environment for the body is related, and the body subderivation supplies the needed return. An atom operator reaches the atom without evaluating the operand. This proves that every concrete weak head has a corresponding result. An empty set therefore proves divergence.

At rank 119801239 above, depth zero suffices. Another source, rank 119830140, first succeeds at depth five in this run.

~~~text
0100011010000101100000011110011000111010
D (λa.a (λb c.a (c (λd.b))) a)
~~~

The depth-five proof saturates in 738 events. Failure at smaller depths is a property of the configured search. It gives no lower bound on proofs in other systems.

## Replay

Run `python3 -B front562.py` with Python 3.10 or later. Each row is charged to its first successful method, in the order shown. The input is [the saved frontier of 561](../results/choice561/remaining.csv).

| First proof | 40 bits | 41 bits |
|---|---:|---:|
| Guarded source | 48 | 36 |
| Guarded after reducing the operand | 10 | 11 |
| Exchange | 1 | 0 |
| Flow at depth 0 | 1 | 9 |
| Flow at depth 1 | 11 | 13 |
| Flow at depth 2 | 4 | 0 |
| Flow at depth 3 | 1 | 0 |
| Flow at depth 4 | 0 | 0 |
| Flow at depth 5 | 1 | 0 |
| **Excluded** | **77** | **69** |
| No proof by these tests | 54 | 301 |

The figures refer to this pass alone. None of the unsuccessful cases is thereby shown to enumerate, terminate or diverge. The proofs are mathematical arguments and reproducible computations without a Lean certificate.
