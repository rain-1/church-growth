# 516. What a freshly manufactured operator promises

[The prover](../alternate516.py) resolves **84 of the 422** remaining 38-bit programs, including the first four, without any special rules for individual terms. It guesses a property of the **function returned by a step**. In the easiest numerical example each new function appends a different number of arguments to its predecessor. In a divergence proof each new function inherits a bad call from its predecessor.

Use $M=C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. Score k for a literal $C_k$ in full normal-order β-normal form, without η. Keep the highest score so far, starting at $-1$. A success proves a computable bound on this record. The automatic proof is uniform from $n=18$. Several hand calculations below go further.

## The operator changes at every step

Rank 77813894 at 40 bits is `0001100101011000000101100001101101101010`. Its result is $M(X_n M)$ with

$$
X_0=M,\qquad X_{i+1}\,b=b\,(\lambda c.c\,b)\,X_i.
$$

Try the induction hypothesis that $X_i$ takes a numeral to a numeral. At $b=C_x$ of positive index, the next operator supplies **x consecutive copies** of b to $X_i$. Use the hypothesis on the first. Each subsequent application is between two numerals. This proves the guess, with the base given by $C_p C_q=C_{q^p}$ for positive p,q.

For $n\ge1$ put $P_x(y)=x^y$ and let $g_i(x)$ be the index of $X_i C_x$. Then
$$
g_0(x)=x^n,\qquad g_{i+1}(x)=P_x^{[x-1]}(g_i(x)).
$$

Thus the score is $\big(P_n^{[n(n-1)]}(n^n)\big)^n$. At two the successive indices are 4, 16, 65,536, with the final square scoring **4,294,967,296**. The prover discovers the action on numerals. The precise formula is a hand refinement.

## A pair that diverges on every positive even input

The two 38-bit programs below are built out of $B a b=b\,M\,a$ and $G a=a(B a)$.

| Rank | BLC | Result on M |
|---:|---|---|
| 25747462 | `00010001100111010000110000101101110110` | $G(M G)$ |
| 25789625 | `00010001011101010000110000101101110110` | $M G G$ |

Both give a numeral at **every positive odd input**. Neither has a full normal form at a positive even input. At zero they give $B I$ and G respectively, both nonnumerical.

Fix $n>0$ and write $q=n^n$. Use N for any positive numeral with index of the parity of n, and P for a positive composition power of G with exponent of that parity. Different occurrences need not agree. For $C_v$ in N, $G C_v$ is an operator $R_v$ appending the pair $M,C_v$ exactly v times. It sends N to N. Also $R_v G$ is numerical, since $G M=R_n$ and the next argument is numerical. Finally $G R_v$ is numerical. Indeed the first two arguments of $(B R_v)[M,C_v]^v$ produce $(M M)R_v C_v=R_v^{[q]}C_v$, where $[M,C_v]^v$ denotes repeated right arguments. Remaining arguments preserve numericality.

In particular P applied to M gives N at even n and an R at odd n. Use the swap
$$
(B a)(B b)=b^{[q]} a,\qquad
G(B a)=(B a)^{[q]}a.
$$

Consider $V=B P$. On N it returns another P by exponent multiplication. On another $P'$ it returns $(P'M)P$. At even n this is a P. At odd n it is numerical since $R_v P$ starts by applying P to M and the resulting R to $C_v$. Thus $G(B P)=V^{[q]}P$ gives a P at even n and N at odd n.

Now $G P=P(B P)$. At odd n the first G in that power gives N, and the even number of remaining calls alternates between N and R to finish in N. At even n the first G gives a new $P'$, and at least one G is left. We have found **another $G P'$ inside a reduct of $G P$**, always with positive even exponent. This repeats forever. The exponent can increase each time. This is an infinite β reduction in the non-erasing calculus, which precludes a full normal form by [224](224-relay.md).

This settles the first program. For the second, $G G=(B G)^{[q]} G$. Here $(B G)G=R_n G$ gives N. On N, $B G$ gives P, and on P it gives $(P M)G$, numerical at odd n and a P at even n. Thus $G G$ gives N at odd n and P at even n. The remaining $n-1$ calls preserve the required alternation or enter the divergent $G P$.

## The first four survivors after report 513

* **22418887.** The inner step $a\mapsto a(\lambda b.b\,a\,b\,a)$ fails on the second update from M for $n\ge2$ by [299](299-neighbours.md).
* **22421516.** Write $H_a b=b b a$, and take $a\mapsto a M H_a$ from M. The first state is $P=H_M^{[q]}$. The operator $H_M$ preserves positive numerals, so $P M$ is numerical. The second state is a power of $H_P$ of exponent at least two for $n\ge3$. At the third step we encounter $H_P(H_P M)$. Here $H_P M$ is a positive power W of $H_M$. Now $H_P W$ contains $W W$, which exposes $H_M W=W W M$. This gives an infinite reduction.
* **22510852 and 22510853.** The steps $X_{i+1}b=b X_i b X_i$ and $X_{i+1}b=X_i b b X_i$ start from M. The failures of $X_i M$ from heights five and four respectively were proved by hand in [299](299-neighbours.md). Once a bad height is found, the next application on M contains $X_i M$ after expansion. For the first step this follows from $M X_i M=X_i^{[n]}M$.

Each program wraps the inner result in an outer M. For positive n all binders are used, so an infinite reduction survives inside this larger term. All four programs can still expose a lambda. The solver rediscovers the relevant loops from their raw syntax.

## The proof search

Run each parity separately. Abstract references name **classes**, and equal references never imply equal concrete terms. States are finite trees with shared subtrees. In an ordinary successful evaluation the concrete term has a β reduct in the indicated class. Substitution and contraction under lambdas are allowed. The basic classes are as follows.

* N denotes literal numerals of index at least 16 and the selected parity. The unconstrained class accepts anything.
* A closure is the body of a lambda and the classes of its captured variables. Enter it by evaluating the body with the new argument class at the front of the environment. Unused environment slots can always be forgotten.
* A power of A denotes $\lambda z.a^{[p]}z$ with $a\in A$ and p of the same size and parity as in N. A numerical operator applied to A produces this power. Specialize a numerical operand by exponentiation, a power by multiplying counts, and a constant function by the identity of every positive power with that function. All three are directed β reductions, and the arithmetic preserves the size and parity conditions.
* When a power acts on a seed, evaluate the first ten transitions. A repeated class proves a cycle of classes, since each transition is valid for **every** representative. Periods one and two select the answer from parity. A longer detected cycle yields the unconstrained class. If there is no repeat, store the delayed expression $a^{[p]}s$ with the step class A and the ten prefix classes at positions zero through nine. The invariant records that each $a^{[i]}s$ reduces into its saved class. No transition is claimed beyond the saved prefix.

A closure may capture a power, another closure or an entire delayed expression. This makes the language of manufactured operators recursive. All representations built in a finite search are finite.

### Two induced application rules

Suppose a delayed expression is supplied an argument of class Y. Introduce a symbolic operator L. The memo key includes the hypothesis being tried, so each trial can reuse judgments only under the same hypothesis. Never launch inner induction trials during such a simulation.

1. **Numerical action.** For $Y=N$ grant only $L N\longrightarrow^* N$, meaning that L works on every member of N. Try to prove $(a L)N$ numerical for every a in A. Find any saved prefix whose application to N produces N by ordinary proof search. This base and the simulated step give the result by induction on the remaining count. A failed trial or a loop in a proposed numerical base is not a divergence certificate.
2. **Inherited failure.** Give L no behavior, and stop successfully if evaluation of $(a L)y$ reaches the call $L y'$ for an argument still in Y. Applications to other classes return the unconstrained class. There is now a reduction to a term containing that call. In a power calculation the simulation may have reached it inside the first ten calls, which are present for every actual exponent. This is a uniform predecessor rule for all terms L, including terms that have not yet been evaluated. Search the stored prefix classes for an application to Y with an infinite reduction. If found at i, use the predecessor rule $p-i$ times to reach $a^{[i]}s$ on some argument in Y. Reduce the operator to its recorded representative, then use the infinite reduction.

In the second case the simulation may generate a different argument at every descent. Preserving its class suffices. For example reducing $L(N N)$ to $L N'$ changes the numeral and reuses the same induction. The solver caches only completed value judgments. Failure to close an induction returns the unconstrained class.

### Why a pending call can close a proof

An application key consists of the operator and operand classes and the trial context. Only an explicit closure, numeral or power is eligible as an operator of a cyclic key. Numerical, speculative and actual evaluation contexts are kept distinct. An ordinary repeated **pending** key indicates a return to the same pair of classes along a chain of subterms and directed reductions. Every such key has a genuine head contraction before any recursive calls. In particular a power acting on an operand exposes all p applications, of which the procedure can inspect the first ten. The delayed class itself never supplies a cyclic key.

More explicitly, a successful intermediate value derivation gives a reduct for every instance by induction on that finite derivation. During evaluation of an application either child is a subterm, and after those finite reductions the call on their values is a reduct. A return inside a closure body follows a β contraction. A return through an inherited failure follows the finite predecessor argument above, even if the saved prefix was computed symbolically. Thus a repeated pending key gives every instance a **positive** reduction to a term containing another instance. Repeat to obtain an infinite reduction. A speculative trial that encounters a pending key instead of discharging its designated hypothesis cannot use that loop to close the outside calculation.

Use this argument as a negative verdict only if all binders in the tested source use their argument. The positive input numeral and all probes also have this property. In this fragment any infinite reduction rules out full normalization by the [non-erasing lemma](224-relay.md). With erasers the procedure may still use ordinary positive value proofs. In particular a loop in an erased argument never certifies divergence.

### Reading out the conclusion

The checker can append up to four more M arguments. If a resulting value has class N, its index is computable by normalization. An original positive score k would have grown by $k\mapsto n^k$ at each probe, so the final index bounds k. A non-erasing infinite reduction after these probes rules out that score.

For a second negative test use a first argument chosen from M, I, $\lambda x.x I$, $\lambda x.x M$ and $\lambda x.x x$, followed by up to three I or M arguments. Each path from a literal positive numeral normalizes. Iterating either appender on a fresh variable yields a finite neutral spine. Iterating self-application produces a finite neutral tree. Once the first I or M has been supplied, each step stays in I and the positive numerals, closed under application. A diverging probe therefore rules out a positive hit, while leaving weak-head termination of the unprobed source open.

The search also tries β simplification and optionally adjusts a single loop outside inner binders. A clock Q is any application tree of M. Replace $Q F s$ by $F s$ when F is identity or constant. When the seed contains an eraser try two steps explicitly, simplify, then use a **fresh numerical variable** at the position of Q for the remaining count. Its actual index is the old index minus two, still at least 16 with the same parity for inputs from 18. Check non-erasure anew after the replacement. These are β-equivalent rewrites on the stated tail. A finite prefix can be absorbed in a constant in the computable upper bound, even if its maximum is unknown.

## Measured effects and controls

Run `python3 -B alternate516.py` on the tracked [input lists](../results/round507/). The last four columns count successful rows lost by disabling each individual feature while retaining the other rules. Losses can overlap. The original symbolic budget is 1,200 evaluation and application entries per trial. Exhaustion gives no proof.

| Bits | Accepted | No inherited failure | No numerical induction | No probes | No clock adjustment |
|---:|---:|---:|---:|---:|---:|
| 38 | 84 | 59 | 1 | 7 | 3 |
| 39 | 120 | 59 | 9 | 16 | 20 |
| 40 | 418 | 200 | 36 | 33 | 38 |
| 41 | 770 | 308 | 42 | 94 | 52 |
| Total | 1,392 | 626 | 88 | 150 | 113 |

Rank 35194016 at 38 bits needs **both** induced rules within this search. Numerical action enables a later divergence proof. The totals are standalone counts and can overlap other provers.

Run `python3 -B -m unittest test_alternate516` for [small checks](../test_alternate516.py). These include the parity pair, an erasing counterexample, the universal construction as a negative control and a bounded comparison with an independent evaluator on small sources through 20 bits. Timed-out comparisons are ignored. The proofs here are mathematical arguments supported by executable checks, without formal verification.
