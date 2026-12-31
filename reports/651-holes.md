# 651. One missing input can make a record comparison harder

[The original size order](24-strata.md) · [One-unit races](168-last-loss.md) · [The strict and unrestricted comparisons](555-complexity.md) · [Finite replay](../holes651.py)

Take a closed BLC program P. Apply it to the free Church numeral $C_n=\lambda f x.f^{[n]}x$. Use full normal-order β reduction including under binders without η. Write

$$
s_P(n)=\big|\operatorname{NF}_\beta(P\,C_n)\big|_{\rm BLC}.
$$

Every normal form earns its **unshared** size. An input without a full normal form is a *hole*. Admit P if it has finitely many holes. This is the original eventual size order of [report 24](24-strata.md). There are two ways to ask whether P eventually wins.

* **At the same input**, compare $s_P(n)$ with $s_Q(n)$ for every sufficiently large n.
* **At the same cutoff**, first take $R_P(n)=\max(\{-1\}\cup\{s_P(j):j\le n,\ s_P(j)\text{ defined}\})$, and likewise for Q. Compare the records for every sufficiently large n.

A win is strict. Ties count against the proposed winner. We study uniform decisions on finite programs of **unbounded** length. These classifications have no direct implication for the time to solve a specific 37-bit example.

The two orders already differ in the [29-bit atlas](24-strata.md#why-there-are-two-kinds-of-strata). Law 154 has size $5n^{n^n}+6$ on positive even inputs and $5n+6$ on odd inputs. Law 156 has size $5n+8$. They trade places forever pointwise. On running maxima the preceding even input suffices to beat 156 at every sufficiently large odd cutoff as well.

## What changes with the scoring rule?

The two output conventions often yield the same computability classification. Testing the syntax of a finished answer is decidable. Conversely all our hardness constructions can return literal numerals on every successful input. Their BLC sizes $5j+6$ preserve the order of the indices j. The conventions can still produce very different winners at fixed source lengths. [Three small examples](27-numerals.md) show how completely size can conceal numeral status.

| Decision on program descriptions | Complexity |
|---|---|
| A specified input has a normal form | $\Sigma^0_1$-complete |
| At least one input lacks a normal form | $\Sigma^0_2$-complete |
| All inputs have normal forms | $\Pi^0_2$-complete |
| All sufficiently large inputs have normal forms | $\Sigma^0_3$-complete |
| Both programs promised eventually total, compare sizes at the same input | $\Sigma^0_2$-complete on the promise |
| Require eventual totality of both and either kind of eventual victory | $\Sigma^0_3$-complete |
| No domain constraint, compare running records | $\Sigma^0_3$-complete |
| Promised at most k holes on the left, right arbitrary, compare running records | $D_{2k+1}(\Sigma^0_2)$-complete on the promise |

Here k is any fixed nonnegative integer. The last row is the main result. The hardness holds even with the identity fixed on the right, and holes confined to odd inputs. A promise means that an upper-bound predicate must agree on every allowed pair. Reductions must land inside the promise even on negative instances.

For background see [Gasarch on the arithmetical hierarchy and cofinite domains](https://www.cs.umd.edu/~gasarch/COURSES/858/S13/650notes.pdf#page=8) and the [finite difference hierarchy](https://pmc.ncbi.nlm.nih.gov/articles/PMC9902436/). We give the arguments for the comparisons below.

### Why checking eligibility is different from using it

Let $H(P,n,t)$ mean that $P\,C_n$ has reached normal form by step t. This is a decidable bounded simulation. For eventual totality we ask

$$
\exists B\ \forall n\ge B\ \exists t\ H(P,n,t).
$$

The final time t can depend on n. An existential quantifier over a single finite computation no longer suffices. For hardness, guard a fixed answer by waiting until n enters an arbitrary computably enumerable set. The guard forces the search at the head and diverges when no witness exists. [Report 555](555-complexity.md#why-cofiniteness-is-complete) gives the cofiniteness reduction and [168](168-last-loss.md#what-counts-as-a-missing-input) gives the totality and missing-input reductions. For the single-input row, waiting on any specified halting computation gives hardness.

If both programs are promised eventually total, eventual pointwise victory says there is a cutoff after which **no finite simulation witnesses two finished answers with the left size at most the right**. On the promise this is exact, since a still later cutoff can discard any holes. This gives $\Sigma^0_2$. For hardness take any predicate $\exists a\,\forall b\,L(x,a,b)$ with a computable test. At stage t choose the least $a\le t$ passing all tests $b\le t$, or $t+1$ if none passes. The candidate eventually stops changing exactly when the predicate holds. Return $C_{t+1}$ when the selections at t and $t+1$ agree, and $C_t$ otherwise. Against the identity this gives precisely the desired pointwise comparison. The same construction works for records since every earlier output has index at most t.

If acceptance also requires eventual totality, intersect the eligibility conditions with the comparison. For records use the [unrestricted formula of 555](555-complexity.md#arbitrary-programs) with size in place of index. For hardness let the left wait for membership of its input n in the enumerable set and then return $C_{n+1}$ against the identity. Cofiniteness suffices and is necessary even for unrestricted record victory, since no earlier answer can beat $C_n$.

## How a single hole changes a comparison

Imagine a computable schedule of events, with an event at zero. At an event n, P waits for the next event t and returns $C_t$. At other inputs it returns $C_n$. The opponent is $I=\lambda x.x$.

* Infinitely many events give a total P. At each cutoff n the last event at or before n returns the index of the first event strictly after n. Thus P always leads.
* Finitely many events leave **exactly one hole**, at the last event. From then on the records tie.

We can make every event even, so pointwise strict victory is impossible in both cases. To encode totality of an arbitrary machine, start at event zero and at successive even stages give the next unconfirmed input an increasing simulation budget. Emit an event and advance the input whenever this succeeds. There are infinitely many events exactly for a total machine. Thus record comparison with at most one possible hole is already $\Pi^0_2$-hard. It is also $\Sigma^0_2$-hard by the total construction above.

**A consequence for compilers.** Every eventually total program individually agrees on a tail with some total program. Hardcode any finite threshold and use a constant answer below it. But no effective procedure can always perform this repair from the program alone, even if it is promised at most one hole. Such a procedure could be allowed to change any finite set of sizes. Applying it to the event construction would preserve the record comparison against I, since the right record tends to infinity and eventually exceeds every changed value. The comparison on repaired total programs would then put totality in $\Sigma^0_2$, a contradiction. Even a procedure guaranteed to finish only on promised programs would suffice for the contradiction by existentially including its finite compilation trace.

## The exact cost of k possible holes

Use $D_m(\Sigma^0_2)$ for sets given by m nested $\Sigma^0_2$ conditions $A_1\supseteq\cdots\supseteq A_m$, accepting when the number of true conditions is odd. Thus $D_1$ is $\Sigma^0_2$, and $D_3$ has form $A_1\setminus(A_2\setminus A_3)$. This is a finite difference level over $\Sigma^0_2$, distinct from the notation $\Sigma^0_3$.

### Upper bound

Let $r_P(n,s)$ be the largest size observed through input n within s steps per input, default $-1$. Let $u_P(n,s)$ count unfinished inputs in that rectangle. Put

$$
\begin{aligned}
H_i&=\{\text{P has at least i holes}\},\\
J_i&=\{\exists B\ \forall n\ge B\ \forall s\
(u_P(n,s)\le i\ \Rightarrow\ r_P(n,s)>r_Q(n,s))\}.
\end{aligned}
$$

Both are $\Sigma^0_2$. For $H_i$ guess i distinct inputs and universally check failure to finish by every stage. We always have $H_{i+1}\subseteq J_i$, by vacuity after i+1 permanent holes. If P has **exactly d** holes, $J_d$ is exact. Beyond the final hole the antecedent certifies that every successful left calculation has finished. The right record can still grow, but at each fixed cutoff it eventually stabilizes. Hence the nested chain

$$
J_0,\ H_1,\ H_1\cap J_1,\ H_2,\ H_2\cap J_2,\ \ldots,\ H_k,\ H_k\cap J_k
$$

has an odd true prefix precisely for victory, on the stated promise. This also explains why knowing the **exact count** of holes brings us back to $\Sigma^0_2$.

Knowing a **bound on their positions** suffices as well. If all left inputs from a supplied B finish, guess a time $s_0$ by which all successful inputs below B have finished. In the definition of $J_0$, require only completion on $[B,n]$ and quantify over $s\ge s_0$, still measuring the records over the whole prefix. A good guess exists for a winning pair. No guess can hide a genuine late loss forever. The total construction against I gives the matching $\Sigma^0_2$ hardness. For a known exact count d one can similarly delete the first d left answers in that construction.

### Lower bound

Take nested conditions $A_1,\ldots,A_{2k+1}$ on an instance x. We build one program on the left. The right is I. The construction separates two kinds of evidence.

1. For each even condition $A_{2i}$ make a computable list of candidates, **exactly one permanently valid if the condition holds**. For $\exists a\,\forall b\,L(x,a,b)$, encode a and the least refutation for every smaller candidate. Require canonical codes, verify that finite information, then test a against all b. Failure is detectable at a finite stage. Interleave all the lists in one sequence numbered $0,1,\ldots$, including infinitely many dummy candidates that fail. There are exactly d permanently valid candidates if d even conditions hold.
2. For each odd condition $A_{2i+1}$ use a computable binary test $T(i,j)$ that eventually stays true as j increases exactly when that condition holds. The least-candidate stability test above does this. Define the test arbitrarily for $i>k$.

The following stages define a partial numerical function. A live candidate owns an odd input, called its slot. Start with an empty list and the next candidate number zero. At stage s do the following in order.

1. Among the previously live candidates, find the earliest one refuted by stage s, if any. Cancel it and every later live candidate. **Every slot cancelled now returns $C_{2s}$.** Resume the scan just past the refuted candidate, allowing the cancelled suffix to be tried again in new slots.
2. Let i be the surviving count. Let j be the number of preceding visits to this count at this point in the stage. On input $2s$ return $C_{2s+2}$ if $T(i,j)$ holds and $C_{2s}$ otherwise.
3. Give the next candidate slot $2s+1$ and advance the scan. Even an already refuted candidate waits until at least stage $s+1$ for cancellation.

To compute an even input, simulate through its stage. On an odd input keep simulating until the slot is cancelled. A slot never cancelled diverges. No branch asks whether an active candidate will survive. The construction is uniform in x and uses the ordinary search and Church arithmetic of [555](555-complexity.md#requiring-both-programs-to-be-strict).

**Why the slots work.** For any fixed candidate p, only smaller candidates can cause it to be tried again. By induction on p there are only finitely many such cancellations. The scan passes every fixed position eventually, since on any bounded initial segment only finitely many backward moves occur. Every permanently valid candidate therefore eventually occupies a permanent slot. Every false one is eventually cancelled. There are exactly d holes.

After the d permanent slots have settled, infinitely many stages have exactly d survivors at step 2. Indeed, while extra candidates remain, the oldest extra one must eventually be refuted, and removing it clears the entire remaining suffix. At stages with more than d survivors there is an older odd slot that will be cancelled at some $t>s$. Its answer $C_{2t}$ beats both cutoffs $2s$ and $2s+1$. The record is defined by which inputs earn answers, however late those answers arrive.

At stages with exactly d survivors, every earlier even answer has index at most $2s$. Earlier odd slots either diverge or have been cancelled by s. The even cutoff is won exactly when its test passes. A pass also covers the next odd cutoff. Visits to d use consecutive j values, so infinitely many failed tests cannot be skipped by the timing of cancellations.

It follows that the left record eventually wins exactly when $A_{2d+1}$ holds. By nesting that is exactly an odd true prefix. This proves hardness, with at most k holes on every instance.

## Finitely many holes with no bound given

There is a precise statement even when k is unknown. Across **computable families of pairs satisfying the finite-left-holes promise on every instance**, the sets of winning instances are exactly $\Delta^0_3$, meaning both $\Sigma^0_3$ and $\Pi^0_3$.

For the upper bound use $\exists d\,(H_d\land\neg H_{d+1}\land J_d)$, taking $H_0$ as true. Replacing $J_d$ by its negation gives a $\Sigma^0_3$ description of the opposite answer on the promise.

For the converse, represent membership and nonmembership by two $\Sigma^0_3$ formulas $\exists a\,\forall b\,\exists c\,L(x,a,b,c)$, tagging a by side. With a halting oracle, at stage t choose the least tagged candidate up to t passing every test $b\le t$. Each witness search is a halting question. Output its side, defaulting to zero. Starting from zero this bit changes only finitely many times, since the least genuine tagged witness eventually stays selected.

Let $A_i$ mean there have been at least i changes at some finite stage. These conditions are uniformly $\Sigma^0_2$. Guess a finite oracle transcript and halting witnesses for all positive replies, then universally check the negative replies. They are nested, have a finite true prefix on every x, and its parity is the target bit. Run the previous construction with all columns interleaved. The proof only needs finitely many true even columns on each instance. The resulting program uses no oracle.

**A qualification about promises.** This does not give a single $\Delta^0_3$ predicate correct on all promised pairs. If such a predicate D existed, enumerate partial computable maps $f_e$ to pairs. Form the set of e for which $f_e(e)$ returns a pair rejected by D. This set is $\Delta^0_3$ by using the finite return trace with either side of D, and allowing nontermination in the complement. By the converse it has a total computable reduction $f_j$ to promised pairs. At j the answer would have to disagree with itself. This is why the statement specifies computable families.

## What to keep in the census

For size growth, store the start of the proved normalizing tail whenever available. This is valuable even without settling the prefix. Keep the pointwise order and record order separate. For unbounded scores, finite changes wash out of the running record, yet finding the point after which they wash out can still carry extra computational information. For bounded scores an early large value can remain the record forever.

~~~sh
python3 -B holes651.py
python3 -B -m unittest -v test_holes651
~~~

[The replay](../holes651.py) checks 2,048 finite refutation schedules. [The tests](../test_holes651.py) also cover late payments, reissuing a true candidate after cancellation, an infinite supply of delayed refutations and the parity of the upper-bound chain. They implement the slot construction at the numerical level. They do not compile arbitrary predicates to BLC or certify the infinite proofs in Lean. No claim of priority or change to a fixed-bit championship follows.
