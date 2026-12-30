# 520. Passing an argument through an unknown operator

The first survivor of [the five-way experiment](514-operators.md) is 38-bit rank **24666856**.

~~~text
00010001101001100000010101110111010110
λm.(λa.a a) (m (λa b.a m b a))
~~~

Let $M=C_n=\lambda f x.f^{[n]}x$, $A a b=a\,M\,b\,a$ and $Q=M A$. The answer is $Q Q$. Use full normal-order β reduction without η. Only a literal $C_k$ scores k.

**This program never scores.** Its running maximum is constantly $-1$. At zero the result is I. The positive-input argument below does not decide which of those inputs have a full normal form.

The obstacle is visible after a single substitution. Suppose we have built $A u$. Exposing it to a fresh z gives

$$
 (A u)z=(u M)\,z\,u.
$$

There is no way to tell from this line alone what will happen to z. The operator $u M$ is freshly manufactured and may itself contain another copy of u. We will prove a rule for a whole grammar E. **Every E applied to z and then to a closed argument protects z from becoming the first variable of a numeral.** This is enough to justify the very production that created $A u$.

## What counts as protection?

Work in the nonerasing fragment where every binder uses its argument. It is closed under β reduction. By [the nonerasing lemma](224-relay.md) a term in this fragment that normalizes is strongly normalizing. In particular it has a finite maximum reduction length, by finite branching.

Call a term protected if it contains a rigid subterm headed by the fresh variable z with at least two operands, or a subterm $z W$ with free variables of W contained in $\{z\}$. In the second case the operand is sealed against younger binders. Under β reduction such an occurrence persists, possibly copied. No binder can erase it, the rigid head cannot contract, and reducing a sealed operand cannot introduce new free variables. Neither pattern can occur in $\lambda y.z^{[k]}y$ for any $k\ge0$. The implementation also accepts the unary chains ending in a lambda or in z from [503](503-guarded-tables.md). Their head shapes give the same obstruction.

## A finite derivation grammar

Write $[T]_p=\lambda x.T^{[p]}x$ for a positive power. All terms below are nonerasing. Use ordinary typing contexts with fresh expression variables, and close the judgments under **backwards** β reduction within this fragment. Thus a term that reduces to a certified representative may use its classification.

* E includes positive numerals, I, variables assumed in E, applications of E to E, positive powers of E and the subclass S.
* S includes positive powers of S. Introduce $\lambda z.B$ into S by deriving $B:E$ with z assumed in E. Require in addition either a direct protection in B, or a subterm $a\,z\,w$ in B with $a:E$ derived in the older context. Here a mentions neither z nor any younger variable, and w mentions no younger variable. Other free variables are supplied by the older context and will have closed values. The test can occur inside younger lambdas.

Use only **finite** derivations. There is no recursive assumption that a particular operator is in S. Substituting a closed derivation for an expression variable preserves the rules, by induction. The age restrictions ensure that this substitution cannot put a younger binder into a sealed argument. The same holds for instantiation of an S assumption by a closed S derivation.

**Canonical forms for E.** A strongly normalizing closed E reduces to I, a positive numeral, a certified S abstraction, or a positive power of such an abstraction. Use induction on maximum reduction length and then derivation size. Backward reduction is immediate. For a power, classify the operand first. Powers of I give I, powers of a numeral are numerical by composition, and nested powers multiply their indices. For an application, classify its left child first.

* I returns the operand. A numeral creates a power of the operand.
* An S abstraction contracts to an E by substitution. A power of S contracts to an application tree in E.

Each branch has spent a contraction and the new term is eligible for induction. This proves the claim without requiring that all E terms normalize. In particular the grammar can include self-application.

**Transfer lemma.** For closed E and fresh z, if $E z w$ is strongly normalizing with $\mathrm{FV}(w)\subseteq\{z\}$, it has a protected reduct. The same holds for $S z$ without the last operand. Induct on maximum reduction length. Use the canonical forms above. For I and positive numerals we get $z w$ or $z^{[p]}w$, with a sealed innermost application. For an S abstraction contract the first redex. Either the direct obstruction is now present, or the body contains another eligible call $a z w'$ from the transfer condition. Its maximum length is strictly smaller because it is a subterm after that contraction. A power of an S abstraction exposes an innermost copy acting on z after a contraction, again at smaller cost. These cases prove both assertions. The decrease is what makes the recursive use of the transfer rule sound.

If a closed S normalized to $C_k$, its application to z would normalize to $\lambda y.z^{[k]}y$, hence be strongly normalizing. The second assertion and confluence give a contradiction. This excludes zero too.

## Solving the first case

For $n>0$, M belongs to E. With u assumed in E, $u M:E$ by application. The abstraction $A u=\lambda b.(u M)b u$ has an E body for $b:E$. Transfer gives $A u:S$. A itself is in S too, since its first parameter is visibly applied to the closed M. Thus $Q=[A]_n:S$. Finally $Q Q=A^{[n]}Q$ belongs to S because every step takes an E to S. This argument works with any nonempty list of positive numeral parameters in place of the first M inside A.

## Search and measurements

[seal520.py](../seal520.py) performs this reasoning with closures, numerical counts, explicit powers, I, E, S and an unconstrained class. It checks an abstraction by substituting the **whole** E class for its binder. It forgets environments only at unused positions. The transfer test follows binding indices and rechecks the older operator in the older context. Application of two abstract expressions can always fall back to E. When processing a power the checker tries up to u initial steps, then proves closure of one class on a fresh member. Counts are at least $u=1$ or $u=4$ as recorded in the proof label. A finite memoized derivation suffices. Recursion limits and exhausted budgets yield no proof. A β simplification may be tried before the nonerasing check. The argument then applies to that reduct and confluence transfers the conclusion.

On the 5,106 survivors of the five-way run this gives [17 more proofs](../results/round514/proofs520.csv), all at cutoff one. Fifteen disappear if the transfer rule is disabled. The three 38-bit successes include two programs whose self-application comes **before** the external Church input. A syntactic matcher for $Q Q$ would miss those.

Run `python3 -B seal520.py` and `python3 -B -m unittest test_seal520`. [The finite tests](../test_seal520.py) check the parameterized family, a younger-variable counterexample, an erasing counterexample, the universal construction and bounded numerical observations through 20 bits. Failure to see an answer within a limit supplies no evidence. The all-input result is a mathematical proof with an executable search, without Lean verification.
