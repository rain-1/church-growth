# 523. Pass the stack through the iterator

[Prover](../force523.py) · [Independent finite checks](../test_force523.py) · [Previous demand calculus](517-demand.md)

The question is which arguments survive a long iteration. Suppose the outer copy of an operator h, given an unknown value z and some pending arguments, forces z with a *new* stack of arguments. Repeat this experiment with the new stack. If the stack classes cycle, the search can jump over almost every copy of h before deciding what z actually is.

Supply a closed term P with $M=C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. Score k only if $P M$ reaches a literal $C_k$ in full normal-order β reduction, without η. Keep the highest score so far, starting at $-1$. **Each success proves a computable upper bound on this record.** The automatic proof works on the tail $n\ge20$. The following two hand calculations give sharper answers at every input.

## A machine that grows its return address

At 38 bits rank **34795798** is

~~~text
01000110100000010111000011001110110110
(λm.m m) (λm a.m (λb.b (a a)) m)
~~~

Write $F m a=m\,(\lambda b.b(a a))\,m$, $W=F F$, and $R_u b=b u$. **The program diverges at weak head on every input, including zero.** There is no need to inspect under an output lambda. The first six contractions give a useful general identity.

$$
 W p\to^* F R_{p p} F \to^* R_{p p} R_W R_{p p}
 \to^* (p p) W R_{p p}.
$$

For positive n the initial call $W M$ therefore reaches $W^{[n^n]}R_{C_{n^n}}$. This produces a new operator with a computed numeral captured inside. Since $R_u R_u=u u$, a call at the new operator obeys

$$
 W R_{C_s}\longrightarrow^* W^{[s^s]} R_{C_{s^s}},\qquad s\ge1.
$$

Why must the innermost call survive? In the first identity p itself occurs at the head. More directly, once a term headed by W is given an argument, the return forces that argument with at least one further operand. Peel off the outer copies this way. The calculation must reach $W R_{C_{s^s}}$ with some suffix, which may have grown arbitrarily long. If any call $W R_{C_s}$ with a suffix had finite weak-head cost, choose one of least such cost. The first head contraction spends one step. The remaining forward reductions cannot increase finite cost by [the head-step lemma](115-spine.md). The next call contradicts minimality.

At zero $M M=I$, so $W M$ reaches $W R_I$. Since $R_I R_I=I$, the latter returns to itself after head progress. This proves the zero case separately.

**A family with extra operands.** Replace $a a$ inside F by $H(a)=a\,a\,d_1(a)\ldots d_s(a)$, with $s\ge1$. Let each d be an application tree over its argument and fixed positive numerals. Require $d_1$ to be the argument itself or a fixed positive numeral. With these new F and W the same six steps give

$$
 W p\to^* H(p)\,H(F)\,R_{H(p)}.
$$

For a positive numeral p, $H(p)$ is a positive numeral by closure. Hence the next demanded call is headed by $H(F)=W\,d_1(F)\ldots d_s(F)$. If $d_1$ is constant the argument is again a positive numeral. Otherwise the new call begins $W F$, whose six-step return already begins with $H(F)=W F\ldots$. The same least-cost argument proves weak-head divergence throughout the positive tail. This extension is by hand and allows arbitrarily many generated operands.

This example needs two features in the implemented search. The closure $\lambda b.b(p p)$ captures the **computed field** $p p$. Capturing only p leaves the same calculation nested ever more deeply. The stack rule also keeps a short exact prefix of calls next to the seed. Forgetting even the first two copies of W makes this proof disappear at the tested limits.

## An argument swap hidden under three powers

At 41 bits rank **138517920** is

~~~text
00011001100110010110000000010111101011010
λm.m (m (m (m (λa b c.a c b) m)))
~~~

Let $J a b c=a c b$. A pair of J actions on an operator simply passes its next two arguments in their original order. Thus on a literal M with two binders, $M J M$ gives M for even n and $J M$ for odd n. This uses only β reduction, since the two binders being reconstructed are already present.

* At zero the whole program gives I.
* At positive even n the remaining three applications of M on the left each raise the current index to its nth power. The score is $n^{n^3}$. For example at two it is 256.
* At odd n put $B=J M$. The result is $\lambda z.B^{[n^3]}z$. Since $B z=\lambda y.y^{[n]}z$, this normalizes with the second variable at the head, taking an argument. No numeral has that form.

Thus the program normalizes everywhere and scores on exactly the positive evens. The implementation uses one proof on each parity, a computable numerical bound on the evens and a rigid head mismatch on the odds.

## The rules the prover checks

Fix parity and $n\ge20$. The numeral class N contains positive Church numerals of the chosen parity and index at least 20. A power of h represents $\lambda z.h^{[q]}z$ for q of that same parity and lower bound. Keep unevaluated applications, lambda code paired with captured classes, opaque values, and distinguished rigid variables. A class judgment allows forward β reduction to a representative. Each occurrence of a class permits independent choices, including its numerical index.

1. **Read closures.** Extract a maximal subtree independent of every binder between its position and the outer boundary of a new closure. Lower its free indices across just those absent binders, evaluate it symbolically in the older environment, and capture the resulting field. Replace it in the code by the corresponding environment reference. Substitution recovers the original subtree up to the field's forward reductions. The builder contracts identities, evaluates numerical applications and can spend three levels of local β simplification. It may leave an application suspended.
2. **Follow just the head.** Push a suspended operand, or pop an operand into a known lambda and read the body. Project subtrees to opaque values at depth nine. Keep at most twelve pending arguments followed, if needed, by a marker standing for an arbitrary suffix. Reaching an opaque head or needing an argument hidden by the marker gives no proof. Consequently a loop in a discarded operand supplies no evidence.
3. **Transport a stack.** For a power applied to seed b with pending stack S, introduce a fresh variable z and follow $h z S$ with nested transport disabled. If this exposes $z S'$, forget every residual z in the arguments of $S'$ by replacing it with an opaque value. For every u, substitution proves that $h u S$ reaches $u S'$ in the indicated classes. The pending stack can be reduced to five known positions and an arbitrary suffix. A transition that would inspect the suffix is rejected. A loop proved before z is reached survives every substitution for z, so it proves divergence of this observation.
4. **Iterate the transfer.** Search up to fifteen stack states for a period of one or two. After $q-2$ transitions the endpoint follows from parity, since $q-2\ge18$. Continue with the exact two innermost calls $h(h b)$ on the resulting stack. More generally the option `prefix` retains zero through four calls. If transfer fails, keep only the three outermost calls on a completely unknown argument. This weaker rule uses only positivity of the remaining count.
5. **Certify a loop.** Record a state only before contracting an applied closure or power. A return to the same head class with a stack extending the old known prefix proves weak-head divergence. Indeed the intervening transitions apply to every representative of the old classes. Any extra operands can be carried as an untouched suffix throughout the same forward reductions. The final state is eligible to start again. Each lap consumes at least one genuine head contraction. A least finite head cost is therefore impossible. This also justifies loop detection during the fresh-variable experiment. Neither the repeated name of an unevaluated argument nor the exhaustion of a search budget counts as a loop.

### Finite argument routing

For $C_p C_j=C_{j^p}$ and $C_p(\lambda z.g^{[j]}z)=\lambda z.g^{[pj]}z$, the new counts preserve the parity and cutoff. A positive power of a constant function gives that constant function. A positive power of I gives I.

There is one more exact rule. Consider a closed operator

$$
 L a x_1\ldots x_r=a\,x_{j_1}\ldots x_{j_r}.
$$

Allow omissions and repeated indices. The list J of indices describes which inputs are copied and which are erased. By β substitution $C_p L$ is the operator with list $J^{[p]}$. These maps compose even when they lose arguments. The prover searches ten states from the identity for a period dividing two. If the resulting list is the identity on one or two positions, applying the corresponding operator to a literal numeral returns that numeral by β. There is no general η shortcut. J in the 41-bit example is the two-slot swap.

### Reading a score bound

First chase $P M f x$ for fresh f and x. A positive score requires a chain of unary f heads ending in a bare x after normalization. A forced loop, a lambda, an applied x or f at the wrong arity anywhere inspected along the chain precludes that score. The checker examines up to twelve positions. It abstains on an unknown tail.

Next try the unprobed answer and up to three further M operands. Each such probe on a positive literal score k would give $C_{n^k}$, whose index bounds k. A loop, I or a [guarded abstraction](503-guarded-tables.md) precludes that positive hit. The same guard works for positive powers by the power lemma there. Only the version allowing erasure is used, with all older fields treated as closed. Reaching N gives a computable bound by normalizing the probed answer. Combine the two parity bounds, take the bounded maximum through the current input and absorb all earlier scores in one finite constant. The proof does not require computing that constant.

## Experimental reach and limits

Run `python3 -B force523.py 38 39 40 41` and `python3 -B -m unittest test_force523`. The inputs are the [four residual lists after 520](../results/round514/). The last three columns count successes lost by disabling each individual feature. Losses can overlap.

| Bits | Accepted | No stack transfer | No routing | Capture only variables |
|---:|---:|---:|---:|---:|
| 38 | 2 | 2 | 0 | 1 |
| 39 | 5 | 1 | 0 | 0 |
| 40 | 8 | 2 | 0 | 0 |
| 41 | 74 | 15 | 27 | 0 |
| Total | 89 | 20 | 27 | 1 |

These are independent successes and can overlap other provers. The tests replay the six contractions, compare short routing lists to full β computation, check discarded loops and compare negative answers on small programs against bounded observations. The general proofs are mathematical. The 1,400-unit symbolic budget, stack projections, parity restriction and finite search make this procedure incomplete. An unanswered program remains open to other methods.
