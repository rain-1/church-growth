# 557. A one-variable obstruction to synthesizing a basis

[Exact census](../fold557.py) · [The 90-bit enumerator](552-fold.md) · [The second obstruction](558-basis.md) · [Analytic budget argument](559-budget.md) · [How a numeral bypasses the test](560-supply.md)

A search for shorter enumerators can discard many pairs of actions **for every possible instruction length**. The first test requires only the syntax of the operands. In the normal-action census it rejects 435,724 of 464,143 pairs before any path search. Combined with three other tests and a short argument about the shapes that survive, it excludes the entire census for one compilation strategy.

## What is being excluded?

Consider the family

~~~text
I       = λx.x
F g t x = g (g t L(x)) R(x)
U n     = n F I n n
~~~

L and R are expressions in the one placeholder x. They have no other free variables. For example, [the current 90-bit construction](552-fold.md) uses $L(x)=x\,S\,K$ and $R(x)=\lambda a.a\,x$. We charge ordinary BLC bits for the expanded source. Give U a free Church numeral $C_n=\lambda f x.f^{[n]}x$. Use full normal-order β reduction without η. Only a literal $C_j$ scores j.

A word w applies the two actions in order by capture-avoiding substitution. Write the resulting expression on a free x as $V_w(x)$. The strategy we test asks for three words inducing the following β identities.

| Instruction | Result on x |
|---|---|
| Push S | $x\,S$ with $S=\lambda f g z.f\,z\,(g\,z)$ |
| Push K | $x\,K$ with $K=\lambda a b.a$ |
| Application | $\lambda a b.x\,(a\,b)$ |

These words would suffice to push **any** SK tree as a single argument. Indeed application followed by the pushes for two subtrees gives x applied to their application. Starting at I then yields the tree. This also supplies a term reducing to $\lambda a b k.k\,a\,b$ by ordinary bracket abstraction without η.

**Claim.** If both action expressions are β-normal, no member of this family of at most 79 bits has all three instructions, even allowing arbitrary finite lengths for the words. A direct budget argument in [559](559-budget.md) treats the more general search.

This leaves room for a different compiler, use of the numeral as a resource, or a program using several interacting leaves. The tests concern these open identities. They do not classify all 79-bit programs or show a lower bound of 80 bits for universality.

## The operand lemma

In every application $M\,N$, call N the operand. Count free variables of N **as a term in its own right**, including variables bound outside it. Let class $\mathcal A$ consist of terms in which every operand has at most one distinct free variable.

For example, $K$ belongs to $\mathcal A$. So does $\lambda x.x\,x$, despite the repeated x. S fails because its operand $g\,z$ has two free variables. For the same reason every $C_j$ with $j\ge2$ fails. Its outermost application in the body has the operand $f^{[j-1]}x$.

**Lemma.** Every β reduct of a member of $\mathcal A$ is still in $\mathcal A$.

*Proof.* Rename binders to avoid all capture and consider a contraction $(\lambda u.M)N\to M[u:=N]$. The redex itself tells us $|\mathrm{FV}(N)|\le1$. An operand inside M affected by substitution had u free and therefore had **no other free variable**. After substitution its free variables come from N alone. All operands inside the inserted copies of N retain their property. Operands containing the whole redex can only lose free variables. These cases cover all surviving applications. Induct on the reduction length.

This yields a general exclusion rule. In a proposed action ignore the placeholder x when counting free variables of each operand. If every count is at most one and the initial state is a **closed** member of $\mathcal A$, substituting that state gives another closed member of $\mathcal A$. Substitution contributes no free variables to the surrounding operands. Induct on the word.

Now suppose there were a word for $x\,S$. Substitute I for x. The result is β-convertible to S and therefore reduces to S by confluence, since S is normal. This contradicts the lemma. The application instruction also fails. For it, use the closed seed $\lambda u v.v\,u$. It belongs to $\mathcal A$ and yields $\lambda a b v.v\,(a\,b)$, whose operand $a\,b$ fails the test.

This argument also works for an encoded state if the proposed initializer and final decoding operations preserve $\mathcal A$. The actual initial numeral in the full fold generally lies outside $\mathcal A$, so the restriction on the seed matters.

## Three further necessary conditions

1. **Erasure.** Some ordinary binder must be unused. If all binders are used, each closed path starting at I has this property too. A β contraction retains every supplied argument at least once, so it cannot make a surviving used binder unused. This rules out K.
2. **Copying.** Some ordinary binder must be used at least twice. Otherwise each path starting at I is affine. A contraction inserts its argument at most once and preserves affineness. This rules out S. Repeating the placeholder x alone need not violate affineness, since one inserts copies of a closed term with separate binders.
3. **Three variables in scope.** By the [two-variable obstruction](558-basis.md), obtaining the pair $\lambda a b k.k\,a\,b$ requires a subterm with at least three distinct free variables supplied by ordinary binders. Apply that result to the path after starting at I. A closed substitution for x cannot contribute to this count. The checker inspects applications since neither a single variable nor an abstraction can introduce a larger count than the maximum already present at variables and applications.

The first two conditions and the scope test are necessary for the full three-instruction strategy. An action can contribute a needed feature without ever implementing the desired operation on its own.

## Enumerating the normal actions

The fixed part of U costs 45 bits. Thus $|L|+|R|\le34$. We can drop actions independent of x, since using such an action loses the free x permanently. An identity action or two identical actions leave only powers of one transformation. Those powers commute, whereas the two pushes do not. In the two orders x would receive the distinct normal forms $x\,K\,S$ and $x\,S\,K$. The same commutation argument excludes any pair in which only one action can occur in successful words.

The minimum remaining action length is five, attained by $\lambda a.x$. Order the actions by length and then lexicographically, since the instruction question is invariant under exchanging the letters. The [checker](../fold557.py) generates normal expressions by exact cost and binder depth. A neutral term is a variable or a neutral term applied to a normal one. A normal term is neutral or an abstraction over a normal term. The two forms of application and abstraction cost two bits plus their children. Index j costs $j+2$ with the innermost binder at index zero.

Two bit sets at each subterm record which free indices occur and which occur more than once. At depth d the placeholder is index d. Mask it out for the operand and scope tests. An abstraction inspects index zero for erasure or copying, then shifts the other indices down. At an application, union the supports and count occurrences on both sides when computing the repeated indices.

| Cumulative test | Pairs remaining |
|---|---:|
| Unordered, distinct, nonidentity actions using x | 464,143 |
| Operand with at least two ordinary free variables | 28,419 |
| Also erasure | 22,138 |
| Also copying | 18,350 |
| Also scope of at least three | 516 |

Of those last 516, the source costs are 77 bits for 62, 78 bits for 148, and 79 bits for 306. The checker verifies the following shapes for every survivor.

* One action is always $L(x)=\lambda a.x$.
* For 292 pairs the other action is an abstraction. Every nonempty path then has a leading binder, which β reduction cannot remove. It cannot be convertible to $x\,K$.
* For 224 pairs the other action is $R(x)=x\,T$ for one closed T. Every word reduces to some number of leading unused binders around x applied to a list of copies of T. Indeed L adds a binder. R either removes one unused binder or appends a copy of T. To realize a push the list must have length one and there must be no binders. T cannot be convertible to both K and S.

This finishes the exclusion with no empirical claim about longer words.

## Reproduce

~~~sh
python3 -B fold557.py
~~~

The script uses Python 3.10 or later and the standard library. The counts and final shapes are finite exhaustive checks. The unbounded exclusion uses the proofs above and the scope lemma in [558](558-basis.md). No Lean certificate is claimed.
