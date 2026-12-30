# 526. Square times in an erasing self-application

Rank **24667229**, the second 38-bit survivor after [520](520-seal.md), normalizes everywhere and never scores. We can write its entire normal form without executing the program.

~~~text
00010001101001100001100110000111000110
λm.(λa.a a) (m (λa.a (a (λb.a (λc.b)))))
~~~

Use full normal-order β reduction without η. Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost and score k only for a literal $C_k$. Brackets denote iteration. Write $I x=x$, $K x y=x$, $P_d x=K^{[d]}x$, and $[A]_j=\lambda z.A^{[j]}z$. Thus $P_0=I$ and $P_1=K$.

## How a countdown makes a square

Let $F x=x(x(\lambda b.x(K b)))$ and $Q_i=[F]_i$. The answer is $Q_n Q_n$. Every $F(K u)$ reduces to u. One application of the eraser discards **all** the instructions that F was going to manufacture. For $i\ge1$ this gives

$$
 \lambda b.Q_i(K b)=Q_{i-1},\qquad
 F Q_i=F^{[2i]}Q_{i-1}.
$$

With r calls left on $Q_i$ we spend one and add $2i$ calls on $Q_{i-1}$. Starting at $(r,i)=(n,n)$, the second counter runs down to zero, leaving exactly $n+\sum_{i=1}^n(2i-1)=n(n+1)$ calls on I.

Now $F I=P_1$. For $d>0$,

$$
 F P_d=K^{[2d]}P_{d+1}.
$$

The next $2d$ calls erase one wrapper each. Thus $P_d$ occurs after exactly $d^2$ calls on I because the distance to the next visit is $2d+1$. The actual computation stops n steps after the visit to $P_n$. At zero the result is I, and at every positive n it is

$$
 \boxed{K^{[n+1]}P_{n+1}
  = \lambda u_1\ldots u_{n+1}\,x\,v_1\ldots v_{n+1}.x .}
$$

There are $2n+3$ binders and the middle one survives. Compare [the triangular times of 515](515-factory.md). Here a second copy of the operator changes the gaps between consecutive visits.

## A class closed under application, even when some calls diverge

[The automatic prover](../square526.py) uses a weaker conclusion for a much larger family. Any successful program has a computable bound on its running maximum of numerical hits. The construction permits genuine weak-head divergence.

Call the following values L, or pure. Take positive numerals, I, the $P_d$, and any of these beneath finitely many K wrappers. They normalize and are effectively closed under application and positive composition powers. In fact a wrapper peels, a projection adds wrappers, and $C_i$ sends $C_j$ to $C_{j^i}$ and $P_d$ to $P_{id}$. A positive power of a constant function fixes that function.

Use any finite collection of steps of the two forms

$$
 F x=x^{[p]}(\lambda b.x^{[q]}(K^{[s]} b)),\qquad
 F x=x^{[p]}c,\quad c\in L ,
$$

where $p\ge1$, $q\ge1$, $s\ge0$. Allow also $x^{[p]} x$ for $q=1,s=0$. On a closed lambda x the explicit expansion $\lambda b.x b$ reduces to a copy of that lambda by β alone. Keep the unexpanded form when x is a variable. In either form $F(K u)=u$. Each step preserves L. For the first form, on I the inner lambda gives $P_s$, on a projection $P_d$ it gives $P_{qd+s}$, and on a positive numeral $C_v$ it gives $P_s$ if $s>0$ or $C_{v^q}$ otherwise. The remaining applications are pure.

Adjoin $Q_i(G)=[G]_i$ for all such steps G and all $i>0$, together with their finite K wrappers. Call this enlarged class H. Its representatives normalize. A step takes a variable-headed term with normalizing children to another such term, even if it supplies a lambda mentioning the previous term. Thus a power on a fresh variable has a normal form. Steps themselves count as first powers by β. H is closed under positive composition powers by multiplying counts or using the L laws.

**Claim.** Given two H representatives, we can compute another H representative for their application, with permission to replace a closed subterm proved divergent at weak head by I. The replacement is explained below.

A wrapped operator, I, a numeral and a projection are immediate. For a power acting on anything, repeat its step. On L the step stays in L. On a wrapper it peels one. On $Q_i(G)$ the constant-payload case gives $G^{[pi]}c\in L$. For the other case,

$$
 F Q_i(G)=G^{[pi]}
 \begin{cases}
 P_{s-iq}&iq\le s,\\
 Q_{iq-s}(G)&iq>s .
 \end{cases}
$$

Indeed $G^{[iq]}(K^{[s]} b)$ first peels wrappers. This formula applies even if F and G have different parameters. The only possible outstanding problem has become iteration of **G on its own powers**.

If G has constant payload this immediately goes to L. Otherwise use p,q,s for G's own parameters and follow the integer update $i'=qi-s$.

* If $i'\le0$, finish on a projection.
* If $0<i'<i$, descend on the positive integer i, recording the finite number of pending calls.
* If $i'\ge i$, the index never decreases thereafter since the update is monotone. Each demanded $G Q_i(G)$ contracts at the head and reduces to $G^{[pi]}Q_{i'}(G)$. At least one G is present, and every outer G demands its operand. By the [head-step lemma](115-spine.md) a least finite weak-head cost among these calls is impossible. Replace this divergent call by I.

This is an effective operation on H. The third case includes $(\lambda a.a a)(\lambda a.a a)$. It is important to allow a later context to discard even this particular computation.

## Why substitution of I is safe for the record

If a closed subterm has no weak head normal form, full normal order cannot inspect its head during a terminating normalization. Otherwise it would have to complete that weak-head computation before continuing. Mark all copies of the subterm. Until inspected, each copy moves, is duplicated, or is erased as a whole. In a normalizing calculation all must eventually disappear. Replacing them by I permits the same contractions outside the marked copies and gives the identical final normal form. This works under binders because the marked subterms are closed. It also works in **every further context**. Thus a finite sequence of these replacements and β conversions preserves any existing normal form in the forward direction. It can create a new normal form where none existed.

This explains the choice of a computable bound. Construct a normalizing representative. If the original computation has a numerical answer, the representative has that same answer. If the representative happens to score, we cannot in general conclude the source scored. The hand proof of the square clock made no such replacements.

## Discovery and checks

The compiler reads a body from the outside inward. It recognizes x or nested positive numerical powers of x as a block. It counts a nonempty run of these blocks on the outside, then recognizes a pure payload, another operator block, or the inner lambda with its own blocks ending in a projection. Counts may be computed from older parameters but may not refer to x or b. All uses for an actual input are on closed representatives. The algorithm also tries β simplification, explicit closures, constant functions and iteration invariants on numerals, L and H. A power can run up to u initial steps for $u=1$ or 4 before the search requires preservation on an arbitrary member of the chosen class. The input cutoff guarantees these steps exist.

A label `clocku-j` means the solver found H after j extra copies of M. Every positive score k would become $n^k\ge k$ per probe for $n\ge2$. Hence on the tail from $\max(2,u)$ the representative's numerical index, using zero on a miss, bounds any positive hit. A finite initial segment is absorbed into a constant. Search failure gives no classification.

The solver accepts **15, 24, 53 and 147** programs independently at sizes 38–41, with 108 exclusive successes in [521](521-erasure.md). Run `python3 -B -m unittest test_square526` and `python3 -B round521.py -j 4`. The [checks](../test_square526.py) include the initial normal forms, the square visits through $6^2$, variable-headed reductions for both signs of the index change, forced and discarded loops and refusal of the universal construction. The general theorems are handwritten.
