# A power that escapes every time it is demanded

[Row 64 at 42 bits](../results/strict42-round3.csv) has rank 314028502 and source `000101100001100111010000111001011011000110`. Its exact numerical domain is

$$
\{0\}\ \cup\ \{n\ge1:3\nmid n\}.
$$

At **three** there is a weak head normal form, but no full normal form. At **six and every larger multiple of three** there is no weak head normal form. This distinction survives even though the same expanding chain is responsible for both failures.

We ask for full β-normalization to a literal Church numeral, up to α-renaming and without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $K x y=x$. Composition powers are bracketed. The program on M is $F^{[n]} A$ where

$$
F a=a(M a),\qquad A x=M(x M(K x)).
$$

Direct reduction gives zero and one at the first two inputs. Assume $n\ge2$.

## The three positions

Let N be any numeral of index at least two. Then

$$
A N=K N,\qquad A(K N)=K(K N),\qquad A(K(K N))=M N.
$$

Indeed positive numerals preserve constants, and a second constant wrapper discards the second argument. The third step therefore restarts with a numeral. Write $B_q=\lambda u.A^{[q]}u$. Then

$$F A=M\big((B_n M)(K B_n)\big).$$

If n is one modulo three, $B_n M=K N$ and the answer to this first update is numerical. If n is two modulo three, it is $K N$ after the update, so the second update returns N. Further updates on a numeral are numerical.

When n is a positive multiple of three, $B_n M$ is a numeral. The first update returns $K B_n$, the second returns $B_n$, and the third gives

$$
B_n(M B_n)=A^{[n]} B_{n^2}.
$$

Thus it matters what A does to **powers of A**.

## Proving an infinite demand, rather than counting a growing subterm

For every positive q divisible by three, $B_q M$ is numerical. Consequently $A B_q=K B_q$. Put $D_q=A(K B_q)$. A single argument X to $D_q$ forces the following computation, with any further arguments still waiting.

$$
D_q X\ \longrightarrow_{\rm wh}^{+}\ B_q(K(K B_q))\,Y
\ \longrightarrow_{\rm wh}\ A^{[q]}(K(K B_q))\,Y .
$$

Here Y is the argument left by the outer Church iterator. In detail let $U=(K B_q)M(K(K B_q))$. The iterator gives $U(U^{[n-1]}X)$, so $Y=U^{[n-1]}X$. The next head contraction of U exposes $B_q$. No property of Y is needed.

Now do some ordinary forward β-reductions inside the last term. The innermost application $A(K(K B_q))$ reduces to $M B_q$, hence to $B_{nq}$. The next A gives $K B_{nq}$. The next gives $D_{nq}$ by its definition. This leaves

$$
A^{[q-3]}D_{nq}\,Y.
$$

Every outer A in $A^{[r]}D_{nq}$, when applied to at least one argument, exposes the previous level as head operator with M as its first argument. After finitely many weak-head steps the new demand is $D_{nq}$ with a **nonempty** argument stack. The new index is again divisible by three.

Why are the reductions inside the term legitimate in a divergence proof? Use the following elementary fact about weak-head evaluation. If a term reaches WHNF in k weak-head contractions, any β-reduct reaches WHNF in at most k. For the one-step statement induct on k, extending to a finite sequence at each k by repetition. A reduct of a WHNF is still a WHNF. Otherwise contracting the head redex itself spends a step. An internal reduction leaves that redex intact, and after the head step its residuals can be performed in the old head successor, possibly zero or several times because substitution erases or copies. Apply the induction hypothesis there.

Suppose some demanded $D_q$ reached WHNF. Choose one with the least finite weak-head length among **all** such q and all nonempty stacks. The mandatory head prefix strictly spends steps. The internal simplifications cannot increase the remaining length. We have produced a shorter terminating demand of the same kind, a contradiction.

For a separate argument that this prevents even full normalization, the resulting term has no weak head normal form by standardization. In particular supplying a fresh variable to a term with a β-normal form would still permit normalization, since substituting a fresh variable cannot create a redex in a normal body.

## What happens at the top

The third update reduces to $A^{[n-2]}D_{n^2}$. With a fresh argument this diverges by the preceding calculation. Without an argument the outer A exposes a lambda, since it returns an application of M to one operand. At $n=3$ this is the final update. Its body cannot normalize. At $n\ge6$ another F supplies an argument and forces the infinite chain. Every subsequent F also demands the previous term as operator, so weak-head divergence persists.

## The automatic test

[escape42.py](../escape42.py) recognizes $F a=a(C_c a)$, $A x=C_b(x T(K x))$, repeated d times. Here T and the clock factors are arbitrary application trees over M, and b, c and d may be products of such indices. At input three all these indices are positive multiples of three. The proof uses the three positions starting at T, then $B_c$, $B_{c^2}$ and the demand $D_q\to D_{bq}$. Two iterators in succession multiply the counts. Thus **three is a uniform negative witness**. The recognizer does not claim that every matched source has the same behavior on zero or one.

```sh
python3 census42_round3.py --lookup 000101100001100111010000111001011011000110
python3 -m unittest test_round42.Round.test_witnesses
```

The mathematical proof is handwritten. The executable check verifies the source family. Exhausting an evaluator budget supplies no divergence evidence.
