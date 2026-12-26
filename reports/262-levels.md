# Checking a whole system of moving levels

The [level prover](../tower_round42.py) certifies 34 of the programs entering [round five](263-round5.md). It generalizes [moving reversal heights](203-reversal.md) to application trees with arbitrary duplication, numeral arithmetic and unused binders. Instead of assuming that every positive operator lowers height, it checks a dependency graph generated from the actual calls.

Use full β-normalization without η, $M=C_n=\lambda f x.f^{[n]}x$, $I x=x$, $K x y=x$. Brackets denote composition powers. Verify inputs zero and one separately for universal claims. At $n\ge2$ read a tower $X_0=S$, $X_{i+1}b=E(X_i,b,M)$ with numerical clocks controlling its height. Parse the seed, E and suffix into applications, variables, I and constant wrappers. The procedure can refuse an expression anywhere.

## Example with a moving pair

Row 200 has $G a b=b M a$, $X_i=G^{[i]}M$. Then

$$X_n(G^{[n]})M=(G^{[n]}M)X_{n-1}M=X_n X_{n-1} M.$$

This identity eliminates a higher-order operand. It also works when M in both seed positions is replaced by the same S and the clocks agree. The prover checks the identity syntactically before building a table. For this row it proves numericality through **132 simultaneous application equations** across the input classes. This counts generated obligations, including separate residue cases. It gives an upper bound on this proof's work, with no minimality claim.

## Semantics of a table row

A block $(h,p,j)$ has j constant wrappers. At its core, height zero denotes $C_p$, positive h denotes $X_h^{[p]}$, and a separate marker denotes I. The actual seed is evaluated when descending from height one. Store p exactly below 12 and otherwise by $12+(p\bmod12)$. [Positive multiplication and exponentiation](256-residue.md) preserve these codes.

An application removes a wrapper from a constant operator. I returns its operand. A numeral fixes constants and I, raises a numeral's index to the operator's index, and multiplies a positive level's composition count. For a positive operator unfold E with its child and the current operand, repeating p times. At a large count accept a repeated abstract state only with transient at most 12 and period dividing 12. Each completed traversal works on every concrete member of the input class, so the resulting path covers every count with the given code.

Without moving indices these are ordinary finite derivations. Incomplete recursive calls never populate the cache. With moving indices the following additional argument permits induction.

1. For each of the 22 input codes try a step d dividing 12. A product of homogeneous clock indices determines a height code. Below 12 use the exact height. Otherwise allow every height $12+(h\bmod d)+dt$ for $t\ge0$. This overapproximates the true height. All moving indices in a call use the same t.
2. A pair of blocks specifies a row. Its moving maximum m is the largest intercept of a moving height. Fixed indices do not enter this measure. Normalize m to the unique representative in $[12,12+d)$ with the same residue by adding a common multiple of d to the moving indices. Reject downward translations. Evaluate every omitted initial instance directly and require agreement with the translated answer.
3. At a canonical row, samples at $t=0,1$ propose a fixed output or a positive height that grows by d per step, with other fields fixed. No conclusion follows from those samples alone. Unfold the equation symbolically, enqueue all required auxiliary rows and require exact agreement with the proposal. A moving child must stay positive and any moving answer must stay within the incoming moving maximum.
4. Every symbolic subcall must have moving maximum no greater than the caller's, before translation. At equality the row is already canonical. Record an edge to it and demand acyclicity of all these edges. A fixed subcall uses the ordinary evaluator.

For soundness induct on the actual maximum of the moving indices, then in dependency order at equal maximum. Translating a smaller call to a canonical row just changes the parameter that names the **same actual heights**. Instances below the canonical start were already checked directly. Every symbolic call used in the unfolding is therefore justified, even when both operands retain a moving index. A successful universal suffix must have height zero with no wrappers. A negative witness must instead certify a positive number of wrappers over a numeral. Any failed induction, resource limit or uncovered class gives no corresponding proof.

## A late failure with a three-state explanation

Row 310 has $X_0=I$, $X_{i+1}b=b X_i(K b)$ and output $X_{n^n} M M$ for $n\ge2$. The prover finds a counterexample at seven. In fact **the exact failures are $7,13,19,\ldots$**. Every input has a full normal form.

For positive i, $X_i(K M)=K(K M)$ and $X_i(K(K M))=M$. Write $X_i M=K^{[e_i]}M$. At level one $e_1=1$. The next level applies $X_i$ exactly n times to $K M$. The three states are the depths 0, 1, 2 with transitions

$$0\mapsto e_i,\qquad1\mapsto2,\qquad2\mapsto0.$$

When $e_i=1$ the three-cycle gives next depth 1, 2 or 0 according as n has residue 0, 1 or 2 modulo three. Depth 0 stays 0 as n is at least two. At depth 2 the next depth is 2 for odd n and 0 for even n. Thus from level three on, depth 2 occurs exactly for $n\equiv1\pmod6$. The final M leaves $K M$ in that case, with three initial binders. At depths 0 and 1 it gives respectively $M M$ and M. Inputs zero and one return their own numerals by direct evaluation.

Run `python3 -m unittest test_round5_42.RoundFive.test_induction test_round5_42.RoundFive.test_wrappers` to check the moving pair, a deliberately wrong proposal and the entire 22-code classification of row 310. The checker only needs one witness for the ledger.
