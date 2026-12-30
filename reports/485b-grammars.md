# 485b. A grammar that survives arbitrary positive powers

The [projection study](485-candidates.md) used a closed family of terms that cannot be positive numerals. We can let the program itself supply the grammar's generators. The important test is how an operator behaves on **one fresh variable**. It must leave an obstruction that survives arbitrary iteration.

Let $C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. A program P is applied to $C_n$ and fully normalized by normal-order β reduction without η. Only a literal $C_k$ contributes k to the running maximum. The [prover](../candidates35_grammar.py) gives the following implication for any closed P.

> If `grammar(P)` succeeds, then for every $n\ge2$, $P\,C_n$ cannot normalize to any $C_k$ with $k>0$.

Thus the record can only come from the two fixed small inputs or be zero. In particular it is eventually below L. This result leaves open divergence, nonnumerical normal forms and numerical zero.

## What survives copying

For a fresh variable z, the normal form of $C_k z$ is $\lambda y.z^{[k]}y$. Observe two ways to fail.

* All free occurrences of z might be inside a protected pattern. These patterns, with arbitrary operands, are
  $z\,a\,b\ldots$, $z\,z$, $z\,(\lambda u.a)$ and $z\,p$ where p is already such a pattern. No pattern occurs in the required normal form. We allow zero free occurrences.
* If the result has a leading $\lambda y$, all occurrences of y in its body may likewise be protected relative to y. In the required normal form the only occurrence of y is bare.

Protection holds through arbitrary β reduction. No redex at the rigid variable spine can consume any of these shapes. Subterms may change, and the surrounding context may erase or copy a whole pattern. A binder is renamed as needed to avoid capture.

For closed T, call a reduct of $T z$ an obstruction if it has one of the following forms.

1. All z occurrences are protected.
2. The head is z with any number of operands, including zero.
3. It is $\lambda y.Q$ with all y occurrences protected in Q.
4. It has at least two leading lambdas.
5. It is $\lambda y.Q$ with Q headed by y at any arity.
6. It is $\lambda y.z\,a_1\ldots a_j$ with $j\ge2$.

The last shape also satisfies the first test, but listing it makes the high-arity case easy to recognize. Each test is stable under further reduction and incompatible with a positive answer.

**Power lemma.** If $T z$ has any obstruction, so does $T^{[r]}z$ for every $r\ge1$.

For the first test reduce the innermost application $T z$. All free z occurrences in the whole expression are now protected. For the second, each copy forwards control to its operand and appends zero or more arguments. This still gives head z. For tests 3 through 5, reduce the **outermost** copy, substituting the preceding iterate for z in the displayed shape. These tests are preserved because the preceding iterate is free of the new y. This proves the lemma including the redundant last test.

## Grammar and inference rules

Use two syntactic judgments, N for numerals of index at least two and G for the new grammar. The program input m has judgment N. Bound variables introduced when checking an abstraction have judgment G. We may also use any literal $C_i$, $i\ge2$, as an N axiom when reasoning after substituting for m.

* Application permits $N\,N:N$, $N\,G:G$, $G\,G:G$.
* A root redex $(\lambda x.A)B$ can inherit either judgment from its contractum, regardless of the judgment of B.
* In $E\,T\,X$ with E of judgment N, suppose T has judgment G or is a literal abstraction with body of judgment G under its argument of judgment G. If any of $X,T X,T(T X)$ has judgment G, then the whole application has judgment G. After entering G, each further call stays in G by application or the root redex rule.
* To introduce $\lambda z.A:G$ first require $A:G$ under $z:G$. Then check **one** of the following additional conditions.
  1. A meets one of the six obstruction tests for z by syntax.
  2. $A=E\,(z\,a_1\ldots a_j)$, where $E:N$ and $j\ge1$.
  3. $A=E\,(\lambda y.Q)$, where $E:N$ and Q is headed by y at any arity.

In condition 2 an index i of E exposes $\lambda y.(z\,a_1\ldots a_j)^{[i]}y$ with head z at arity $j+1\ge2$ in its body. In condition 3 each call to the abstraction forwards control to its argument. Thus its i-fold power has a body headed by the fresh input to that power.

The rules describe **derivations**. Arbitrary nonnumerical operators need not be closed under application. For example $K\,C_1$ and I are not numerals but $(K\,C_1)I$ is one, with $K a b=a$ and $I a=a$.

## Why the recursive test is sound

Judgments are stable under substitution of a term with the prescribed judgment. This is induction on the derivation. In the abstraction rule, substitution for an outer variable cannot alter a required bound-variable head, violate protection or erase a literal leading lambda. In the root redex rule use commutation of capture-avoiding substitution with contraction. An N derivation reduces to an actual $C_i$ with $i\ge2$ after assigning an admissible input to m. This follows by the N rules and $C_i C_j\to^* C_{j^i}$.

We prove the stronger statement that if T is closed of judgment G and $T z$ reaches weak head normal form, then $T z$ has an obstruction. Induct on the number of deterministic weak head contractions of $T z$. We use the [head-step lemma](115-spine.md) that a contraction anywhere cannot increase this count and a head contraction strictly lowers it.

Strip all final applications $G\,G:G$ from the proof, leaving a head proof and a list of closed G operands followed by the distinguished fresh z.

* For a root redex perform its contraction. The proof of the contractum with the same list of operands gives the induction hypothesis.
* For a graded abstraction with at least one G operand, perform the head contraction. Substitution gives a G proof with the remaining operands. With no G operands, applying the abstraction to z gives an obstruction by its extra condition.
* For the rule about $E\,U\,X$, reduce E to a numeral $C_i$ and expose $U^{[i]}X$. At least one actual head contraction occurs. Since $i\ge2$, the entry test and the rule for further calls give a G derivation of the new expression. Retain the remaining operands and apply the induction hypothesis.
* For $E\,U$ from $N\,G:G$ with a G operand X, the same expansion works immediately from X. Without such an operand, $E\,U\,z$ reduces to $U^{[i]}z$ with a strict decrease in the head count. The head count for $U z$ is no larger than for $U^{[i]}z$. Indeed substituting the previous iterate for a fresh variable preserves every head step until a lambda or the fresh head is exposed. Therefore the induction hypothesis applies to $U z$. The power lemma finishes this case.

There are no remaining G axioms in a closed head proof. If $T$ were to normalize to $C_k$ for $k>0$, then $T z$ would have a normal form and in particular a finite weak head calculation. By confluence its obstruction would have to reduce to $\lambda y.z^{[k]}y$, which is impossible.

## Three small programs

Write $M=C_n$, $D a=a a$.

* **35-bit rank 4036911** computes $M D\,(\lambda a b c d.c(d d))$. In the innermost body each d is protected by $d d$. This certifies both the d binder and the c binder. The other binders ignore their inputs. Repeated self-application therefore stays in G.
* **35-bit rank 3874181** computes $D\,(\lambda a.M(a(K a)(K a)))$. The inner operator passes abstraction condition 2. Its power has head a at arity three, even when the exponent is enormous.
* **35-bit rank 5037335** computes $M\,(\lambda a.a(a B))\,M$ with $B=\lambda b c.c(c b)$. The seed itself is numerical. The first call gives $M(M B)$ of judgment G, so the remaining updates stay in G. The obstruction is supplied by the head c under the second binder of B.

## Finite replay

Run `python3 candidates35_grammar.py --list` to check each source against its BLC rank and print the accepted rows of [round 482](../results/round482/open.csv).

| Bits | Tested | Accepted |
|---:|---:|---:|
| 35 | 92 | 45 |
| 36 | 400 | 125 |
| 37 | 796 | 224 |

These are standalone counts. Two successes at 35 bits, 4037259 and 5036679, overlap [485](485-candidates.md). Other provers can overlap too. The search limits nested shortcut use to four levels and declines on recursion exhaustion. It is incomplete.

As an implementation check, the script also tries ordinary reductions at inputs 2 and 3 of every closed program through 20 bits. Of 3,832 completed checks, 638 returned a positive numeral, all outside G. Another 112 exceeded the small reduction or size limits and contributed no evidence. The proof above is independent of this finite replay.
