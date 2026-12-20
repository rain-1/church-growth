# A direct proof of the optimized Goodstein fold

There is a caveat midway through [Tromp's goodstein.lam](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/goodstein.lam). An optimization discards arguments on the promise that they will be supplied again unchanged. We can bypass that promise. Here is a direct proof for the **last, executable definitions**, compared with the tree recursion of [Goodstein.hs](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/Goodstein.hs).

**Claim.** With full β-normalization and no η, the main term terminates on every literal Church numeral. It returns $I=\lambda x.x$ at zero and a literal Church numeral at every positive input. Replacing just the final fold's initial I by $C_1$ makes it strictly numerical everywhere. We also obtain the two-unit difference from the companion Hardy calculation.

## Why the branches matter

Use well-founded trees $0,S(a),L(i\mapsto a_i)$, with one branch for each natural number at a limit. Write $a+b$ for replacing the zero leaves of b by a. Define W by

$$
W(0)=S(0),\quad W(S(a))=L(i\mapsto i\text{ copies of }W(a)),\quad
W(L(a_i))=L(i\mapsto W(a_i)).
$$

Zero copies means the zero tree. Add each new copy on the right. These operations preserve well-foundedness by structural induction, using ordinary finite induction at each i. This is the tree representation of the power of ω used in the original definition, where the successor case multiplies by ω on the right. Choosing a different sequence with the same supremum can change the numerical output.

Fix successor and limit handlers s and l. Regard a folded tree a as a **function of the zero case**, $D_a(z)$. Thus $D_0(z)=z$, $D_{S(a)}(z)=s(D_a(z))$ and $D_{L(a_i)}(z)$ calls l with the function taking i to $D_{a_i}(z)$. The branch equation is required on Church indices. Induction gives

$$D_{a+b}(z)=D_b(D_a(z)).$$

This proves the final `add`. Now set $P_a(z)=D_{W(a)}(z)$. From the displayed sum identity we get

$$
P_0(z)=s(z),\qquad
P_{S(a)}(z)=l(i\mapsto P_a^{[i]}(z)),\qquad
P_{L(a_i)}(z)=l(i\mapsto P_{a_i}(z)).
$$

These are exactly the three arguments of the final `expw` fold. The zero case passes s itself. The successor handler receives a function x and returns a function of z whose branch i is `i x z`. The limit handler receives a family f of functions and its branch i is `f i z`. This derives the optimized code directly at a function-valued carrier.

The reasoning uses a branchwise interpretation of the folds. In detail, relate concrete λ-terms to carrier values, closing the relation under β conversion. A successor handler must take related inputs to related outputs. A limit handler must do so whenever its family argument gives related outputs on every literal $C_i$. At a function carrier, test on related arguments. The three equations then give the induction for **any such relation**. For `expw` use the function relation on the original carrier, and for its successor case use i applications of a relation-preserving map. This avoids assuming that two arbitrary untyped functions agreeing on Church numerals are interchangeable in all contexts. It also avoids normalizing an infinite family under a binder.

## Why the list lookup is always in range

Let $B(0)=0$ and $B(2^j+r)=W(B(j))+B(r)$ for $0\le r<2^j$. This recursively replaces each hereditary binary power by the corresponding W tree.

After j updates the list contains $B(0),\ldots,B(2^j-1)$ and the selector takes entry j, starting at zero. This holds initially for the singleton list. The code appends a copy with $W(B(j))$ added on the left of each entry. The defining equation of B proves the next list invariant. Composing the selector with tail advances it by one. The inequality $j<2^j$ justifies every head operation. Here the Church list folds implement ordinary finite operations. In particular the tail fold passes its first handler the head and the rest folded with the original cons handler, then selects the latter. The unused empty-head fallback is never demanded.

The input numeral applies the continuation transformer j times for input j. Each layer updates the selector and doubles the list before handing them inward. At the end the identity continuation applies the selector to the list. Hence `base2` produces the tree $B(j)$.

## Termination and the exact boundary

For an initial counter $m\ge1$ put

$$
G_0(m)=m,\quad G_{S(a)}(m)=G_a(m+1),\quad
G_{L(a_i)}(m)=G_{a_{m+2}}(m).
$$

The result index is $G_{B(j)}(1)$. Induct on the tree with the claim quantified over **all** m. Each step enters a child, even when the counter increases. The branch selector is always a literal numeral since the code applies successor twice. The counter can start at I, which acts as one on two arguments. One application of the source successor to I yields the literal $C_2$, and each further successor preserves literal form. At a zero leaf the current counter is returned unchanged. These β-conversions give a finite normal form without expanding all limit branches.

For positive j we still need the path to encounter a successor. Every W tree leads to a successor when following strictly positive branch indices until the first successor. Prove this by induction. At a successor exponent, a positive number of copies leaves a final copy with that property, unaffected by replacing its zero leaves. At a limit exponent apply induction to the selected child. The base W tree is already a successor. The property passes to $B(j)$ for positive j by its binary decomposition, using the right summand when positive. Thus $G_{B(j)}(1)\ge2$ for j positive. At j zero the result is I, which has four bits. Its η expansion $C_1$ would have eleven.

For the companion fold H, the limit index is the current counter instead of that counter plus two. Induction gives $H_a(m+2)=G_a(m)+2$ at the index level, since the two evaluations choose precisely the same child. The source starts H at three.

## Replay and scope

[The source replay](../ait_replay.py) checks inputs 0 through 3, obtaining **I, 2, 4, 6**. For example $B(2)=W(S(0))$ selects three copies of one, increasing the counter from one to four. See [the import instructions](165-ait.md) to reproduce them. We establish the tree recurrence, the agreement of the final folds and numerical totality on the stated domain. The connection to a separately specified Goodstein sequence would additionally require proving the change-of-base simulation with its chosen indexing. We make no claim of contextual equivalence for arbitrary untyped arguments in the intermediate optimization passes.
