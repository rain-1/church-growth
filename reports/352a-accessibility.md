# 352a. Why the finite-index descent must end

There is a direct proof that the **whole order on finite-index OT** from [352](352-branches.md) is well founded. It deals with arbitrarily large natural indices. It also gives a terminating, executable definition of the hierarchy used by [the two-copy construction](353-stairs.md).

The surprising part is where to put the induction. In order to certify a principal $D_j b$, first certify its **argument** b in a class of terms where each visible $D_j$ has already been certified. Then eliminate this extra restriction. We do not assume that b is smaller than $D_j b$.

[Lean syntax and branch proofs](../Church/Buchholz.lean) · [Lean well-foundedness and hierarchy](../Church/WellFounded.lean)

## Statement

Use the order, admissibility condition OT and visible arguments $G_j$ of 352. The zero term is the empty list. Terms are finite lists of principals with finite indices. A term in OT is called legal. The strict comparison is lexicographic on lists, and by index then argument on principals.

**Theorem.** No infinite strictly decreasing sequence of legal terms exists. For a countable legal term, meaning one below $D_1 0$, taking the predecessor or any branch from 352 therefore terminates. The recursive hierarchy with successor $F_{a+1}(x)=F_a^{[x]}(x)$, base $F_0(x)=x+1$ and limits $F_a(x)=F_{a[x]}(x)$ defines total functions. The result uses integer iteration and syntactic descent. The application to full β-normalization without η of the Church programs is a separate simulation question.

## A class of previously certified principals

For a predicate U on syntax, say that t is accessible relative to U if all $s<t$ satisfying U are themselves accessible relative to U, using the inductive accessibility predicate. The term t need not itself satisfy U. Shrinking U preserves accessibility. If two predicates agree on the relevant predecessors of t, one may also transfer accessibility at t. Both facts follow by induction on the accessibility proof.

Call U a stage at j if it contains only legal terms, preserves membership under taking a list tail or the first argument of a list whose first index is at least j, and its leading principals with index below j are all accessible relative to U.

Form a smaller class V inside U. Scan a list and inspect each principal. Ignore everything inside a principal with index below j. At index j, require that this principal is accessible relative to **U**. Recurse on arguments whenever the index is at least j. Then V is a stage at $j+1$, by shrinking accessibility from U to V.

**The step back.** Suppose every V term is accessible relative to V. For every $b\in V$ we prove that $D_j b$ is accessible relative to U. Induct on the V-accessibility of b. Consider any $t\in U$ with $t<D_j b$. Every member of $G_j(t)$ is below b. Indeed, each summand either has lower index, in which case we ignore its argument, or has index j with argument $e<b$. The OT condition at that summand gives $G_j(e)<e$.

We show $t\in V$ by scanning its finite syntax from the inside out. At a visible $D_j e$ the scan of e has already succeeded, so $e\in V$. Since $e<b$, the induction hypothesis certifies $D_j e$ relative to U. Thus every required test succeeds. All U predecessors of $D_j b$ lie in V. Their V-accessibility transfers to U since every still smaller U term passes the same test. This proves accessibility of $D_j b$.

Now scan any U term, with no restriction on its size. Once the argument e passes the V scan, $D_j e$ is accessible relative to U by the preceding paragraph. By structural induction the two classes coincide. The assumed accessibility of every V term therefore gives accessibility of every U term.

## Why only finitely many stages are needed

If all leading indices at a stage m are below m, its leading principals are already accessible. A list is accessible if its leading principal and tail are accessible. To see this, induct on accessibility of its tail. A smaller list either loses to the leading principal or shares the head and has strictly smaller tail. Closure of the stage under tails handles the latter case. Induction on list length finishes this stage.

Consequently, if every term at a stage j is below $D_m0$ with $m\ge j$, advance the stage to m. All terms there remain below $D_m0$. Apply the preceding argument and then the step back $m-j$ times.

Finally use strong induction on j to certify **all** principals $D_j b$ relative to OT. Choose $m>j$ large enough that $b<D_m0$. Take

$$
 U=\{t\in\mathrm{OT}:t<D_m0,\quad G_j(t)<D_m0\}.
$$

This is a stage at j. The previously certified lower indices cover its last requirement. Closure under visible arguments uses the recursive definition of $G_j$. Thus every U term is accessible relative to U. Every legal predecessor of $D_j b$ lies in U by the same visible-argument bound used above, giving accessibility relative to OT. Any finite list lies below some $D_m0$, completing the proof.

## Checking the result

With the project toolchain, build the module and inspect the dependencies of the proofs.

~~~sh
lake build Church.WellFounded
~~~

~~~lean
import Church.WellFounded
open Church.Buchholz
#print axioms ot_wf
#print axioms step_limit
#print axioms CountableOT.F_bounds
#eval CountableOT.F ⟨plusOne (plusOne Term.nil),
  by exact .cons .nil (below_nil _ _) (.cons .nil (below_nil _ _) .nil trivial)
       (Or.inr rfl), Less.index (by decide)⟩ 4
~~~

The small evaluation gives 64. The hierarchy equations hold for all naturals, and Lean proves that every nonzero row at least doubles its argument from 2 onward. The proof of well-foundedness is syntactic. Identifying this order type with a particular set-theoretic ordinal remains a distinct mathematical step.
