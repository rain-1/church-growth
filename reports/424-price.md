# 424. Two ways to count a 128-digit normal form

**Wrapper 45 normalizes below Melo.** The exact bit size of its full β-normal form is

~~~text
46617016545265847588963909519052556329086759184497430511233287888036162448261255717822317145433253057743861579246416979959796762
~~~

This note numbers just the wrapper rows of [open49.tsv](../results/open49.tsv), starting at one. Use the unshared BLC syntax tree without η.

~~~text
0100011010000110011000000111000010101111011010110
(λu.u u) (λx.x (x F))
F a b = a (λc.a b c b)
~~~

The earlier Lambweh sweep already detected termination by factoring applications. Its normalized answer was missing from our size comparison. The [factored call bound](413-bridge.md) would already settle the comparison, since only 250 abstract calls suffice. Can we recover **every bit** of the answer?

## Keeping a price on a neutral

Use [Lambweh's hoisting compiler](https://github.com/rain-1/lambweh/blob/02892ad/return_bounds.py). For each binder move the maximal independent expressions into capture slots. A fresh closed combinator takes those arguments and then the original parameter. Expanding it and contracting the capture applications recovers the original term. Store a partially supplied combinator as its name and its supplied operands. When saturated, evaluate the body with those operands substituted. This evaluator evaluates both sides of each application. Completing it suffices to exhibit a β-normal form. A cutoff or an infinite eager evaluation cannot prove divergence.

A neutral is a rigid variable with zero or more normalized operands. To normalize a closure, apply it to a new neutral and normalize the result, then put the binder back. To apply a neutral, normalize the operand and append it to the spine. No future operation will inspect that spine. Thus two pieces of information suffice to price it.

Number enclosing binders by their levels starting at zero. At depth d the variable of level l costs $d-l+1$ bits. Maintain a base B and a histogram h of occurrences bound **outside** the represented normal form. Its bit length at depth d is

$$
 B+d\sum_l h_l .
$$

* A variable of level l starts at $B=1-l$ with one occurrence at l.
* For application add the bases plus two, and add the histograms.
* For a binder introduced at depth d let $S=\sum_l h_l$ and $c=h_d$ in the body. Remove entry d and set the new base to $B+2+S+dc$.

The last line follows by equating $2+B+(d+1)S$ with the new base plus $d(S-c)$. This calculation absorbs the newly bound variable forever. It keeps all still-free variables sensitive to future shifts. At the closed root the histogram must be empty. The [implementation](../price49.py) keys its caches by the actual priced values and the current depth. It used 9,446 uncached applications and 2,065 uncached readbacks.

## A second count without histograms

The second evaluator builds a shared output graph with one node per allocated variable, abstraction or application. A variable points logically to the unique binder which introduced it. There are **51,338 allocated nodes** including any unreachable ones. A single shared node can appear at many depths in the unshared tree. Caching its bit length at the first depth seen would be wrong.

For each node v compute $p_v$, the number of paths from the root, and $s_v$, the sum of the binder depths of those paths. Start at $(1,0)$. An application passes the pair to each child, counting both edges if they coincide. A binder passes $(p_v,s_v+p_v)$ to its body. Sum the contributions from all parents. Creation order makes the graph acyclic when binder ownership links are excluded.

Every application or binder costs $2p_v$. If x names a reachable variable node owned by binder b, its contribution is

$$
 s_x+p_x-\frac{p_x}{p_b}s_b .
$$

Every occurrence of x is below b by scope. Every path to b therefore has exactly the same number of continuations to x, namely $p_x/p_b$. This proves integrality and explains the correction term. Using the binder's depth at the moment it was created can be wrong if the whole binder is later copied deeper. The test case $\lambda x y.x\,I$ costs thirteen bits and exercises precisely this issue when I is read back early.

Both algorithms give the integer above. Both also agree with literal normal-order readback on the 360 closed sources of at most 17 bits. They share the compiler and use different representations for the result. These are executable checks with a handwritten justification. The value is far below the [lower bound for Melo](413-bridge.md).

~~~sh
python3 -BO price49.py ../lambweh
~~~

Use [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7). [426](426-wrapper.md) gives the full comparison.
