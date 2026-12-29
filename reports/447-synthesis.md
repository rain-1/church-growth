# 447. Inferring the missing observation from the arrow stack

The proof of [446](446-orbit.md) needs a second way to observe a function. Can a prover recover it? **Within a specified family of recursive types, yes.** The way to find it is to strip the arrows used by the next application and inspect what that application will ask for.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

We study full β-normalization without η. In wrapper 136 the target here is the family of iterates of $X(A_1)$ on a rigid input at $m=24$. Use $m=2p+2$, $p\ge3$. The theorem for the selected schedule is proved in [ForestOrbit.lean](../Church/ForestOrbit.lean). This note concerns what the search can discover and the exact limits of the search.

## The blind spot

The previous [search](../gate49.py) fixed the first two results to H,R and the last two to H,R. That was sufficient to get the second iterate. No amount of extra search inside that space could have produced H,H at the beginning. We were treating part of a previous proof as a constraint on all future proofs.

[phase_search49.py](../phase_search49.py) starts with **every position free** over the ordered alphabet $R\subseteq L\subseteq O\subseteq A\subseteq H$ of 446. It uses the two-state swap found by [phase49.py](../phase49.py), then solves for the arrow results. This is a template for an internal proof obligation. Recognizing this decomposition directly from arbitrary BLC is still manual.

## The inference rule

Let $[s;w]$ mean starting with s and taking successive arrows into the letters of word w. Write $G(s)=[s;HR]$ and $\Pi(M)=[M;r_1\ldots r_{2p}]$. The wiring of the phases is $M_i=c_i\to a_i$ and $c_i=\Pi(M_{1-i})\to L$. Thus the observation with final result t is

$$
 M_i\to t=[M_{1-i};r_1\ldots r_{2p},L,a_i,t].
$$

Remove the $2p$ arrows used by the lifted application. The remaining type is

$$
 ((M_{1-i}\to r_1)\to r_2)\to r_3 .
$$

Read this as a request. The inner map should accept a probe on $M_{1-i}\to r_1$, should return a value in $r_2$, and the consuming guard should permit $r_3$. This derives the candidate observation by walking the type, with the opposite phase determined by the wiring.

The solver checks the following local comparisons. Here M is the opposite operator, U the outer test from 445 and J the intersection of both phase endomorphisms. U and J are used in **separate** comparisons.

| Obligation | Structural check |
|---|---|
| Domain ceiling | $G^{p-2}((U\to L)\to O)\subseteq\Pi(M)$ under $U\subseteq G(M)$ |
| Return | $G^p(J)\subseteq\Pi(M)\to L$ under $J\subseteq M\to H$ |
| Reset of X | $r_{2p}\subseteq R$ |
| Last application | $(M\to H)\subseteq(M\to r_1)$ |
| Renewal of the observation | $H\subseteq r_2$ |
| Weaker guard | $r_3\subseteq L$ |

The renewal check deliberately remembers only that the observer returns a normalizer. A more precise rule could use the particular type it returns. Likewise the reset rule uses the convenient sufficient test of ending in R. Neither restriction is a necessity theorem for lambda calculus.

## Why this search is small

Compare arrows by reversing the domain inequality and keeping the result inequality. At U and J use their stated upper bounds. At each result position the other side is a fixed letter. Each nontrivial inequality therefore gives a lower or upper bound on **one** slot. Intersect the allowed sets per slot. There are no constraints linking different slots in this template. Consequently every combination of survivors passes the checks and the number of schedules is the product of the domain sizes.

In particular the ceiling comparison reduces, after the common outside pairs, to comparing $(U\to L)\to O$ with the first four arrows of $\Pi$. The first two results permit $G(M)$ as an input to the comparison. The third must be at most L and the fourth at least O. The last application forces $r_1=H$, renewal forces $r_2=H$, and reset forces the final R. Comparing the remaining pairs with HR adds no constraints because H and R are the endpoints of the chain, with the domain inequalities reversed. The return comparison reduces to $J\subseteq M\to H$. Thus the solution is

~~~text
H  H  {R,L}  {O,A,H}  (any of five letters at each remaining interior slot)  R
~~~

There are $6\cdot5^{2p-5}$ assignments satisfying these checks. The nearest to the uniform HR pattern in summed chain distance is uniquely HHLO followed by $p-2$ HR pairs. This recovers the family used in Lean. Asking instead for a rigid guard selects HHRO. The previous HRLO pattern fails just the renewal test.

## Measured controls

| Height m | Raw assignments | Passing local checks | Check performed |
|---:|---:|---:|---|
| 8 | 15,625 | 30 | Exhaustive and symbolic |
| 10 | 390,625 | 750 | Exhaustive and symbolic |
| 24 | 2,384,185,791,015,625 | 4,577,636,718,750 | Symbolic count, concrete replay of selected word |

The exhaustive checks compare membership **assignment by assignment** with a direct arrow comparison. Both implementations share the obligation generator. They can detect a mistake in constraint propagation while agreeing on a mistaken specification. The separate Lean proof of the chosen family addresses that risk for the main result. The large count measures freedom in the local comparisons. It does not count distinct semantic solutions, machine-checked proofs or resolved programs.

The search also has a useful failure mode. If an obligation joins two unknown slots or requires an unsupported comparison, it should stop instead of multiplying independent counts. The current algorithm is for unary constraints. A good next experiment is to keep equalities between slots, then solve the remaining finite constraints with explicit witnesses. This would let two different levels share some results and choose others independently.

## Replay

~~~sh
python3 -BO phase_search49.py
python3 -BO -m unittest test_phase_search49 test_phase49
lake build Church.ForestOrbit
~~~

The tests replay the inferred observation and schedule across $3\le p\le64$, check the solution count formula there and perturb each obligation. The command-line experiment also exhausts height 10. Heights beyond the source are checks of the general family. They do not enumerate larger wrapper programs.
