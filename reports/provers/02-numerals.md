# 2 · Two binders and a unary spine

[Guide](README.md) · [Strict reader](../../numerals.py) · [Numericality ledger](../27-numerals.md) · [The exchange lemma](../28-exchange.md) · [First failure at five](../30-six-inputs.md)

**Question.** Does every F Cₙ normalize to the literal Church numeral Cₖ = λf x.fᵏ x for some k ≥ 0? Each numeral has two binders costing four bits, a final x costing two, and k occurrences of f at index one, each costing three plus two for application. Its size is 5k+6. This is a useful necessary test. For example, λf x.x f has size **11**, exactly that of C₁, but exchanges the two variables.

## Concrete recognition without printing the result

Use a call-by-name closure, argument stack and count of exposed binders.

1. Descend the operator of an application with its operand and environment pushed. Follow a bound variable into the saved closure. With an argument waiting, a lambda consumes it.
2. With no waiting arguments, open the first two lambdas with distinct rigid symbols f and x. Reject a third unapplied lambda.
3. At depth two accept a bare x with no arguments. At f require exactly one operand, pop it and continue on that operand. All other rigid observations reject.

This is a descent through the only possible grammar of a numeral. An early mismatch excludes every numeral even if an unvisited branch diverges. Exhausting the default 5,000 transitions returns unknown. Identity I illustrates the need to check the second lambda. I f immediately exposes rigid f. Although I f x reduces to f x, I itself is not C₁.

## Turn the recognizer into an induction

The abstract reader represents zero Z, all positive numerals P, identity, lambda closures, positive composition powers, rigid f, bare x, a nonempty f-chain ending at x, and other rigid expressions. Within an isolated probe only f applied to bare x or to a chain extends the word. Other rigid applications lose the grammar. Never start a second probe while the first one's symbols are in scope.

Z applied to anything gives I. P applied to P, Z or I gives the corresponding class back. For Z, every positive iteration of the constant function C₀ returns I under the new binder. In general store the positive iterate of the operand. To consume a power on X compute its first image Y. Accept Y if Y = X or if another application to the **class** Y lands in Y. This is [positive induction](01-totality.md) with a more precise output grammar.

To recognize a closure or power as a numeral, first expose a lambda and supply rigid f. Require a second lambda before supplying x. A bare x gives Z and a nonempty chain gives P. The machine may fold such a result inside another evaluation. Each successful fold replaces an expression by a class containing every possible result. Lack of a successful universal fold ordinarily gives no conclusion.

An explicit symbolic iteration may use a lower bound. If n ≥ h then nⁿ ≥ hʰ on the positive tail. Peel up to five guaranteed initial applications while leaving at least one, then apply the generic induction. A transient can therefore run through several different classes before reaching its invariant. The abstract reader caps application work at 800.

## Assemble a quantifier over every input

The original `strict` driver checks any supplied exact sizes for a bad residue, tests 0 and 1 concretely and tries a specialized exchange obstruction at 3. It first tries abstract evaluation on an arbitrary positive numeral. If that fails it symbolically reduces the expression on n ≥ 2. A phase-dependent simplification triggers twelve residue runs. Require acceptance of **all** branches. A second attempt at minimum 8 first checks 2 through 7 individually. Every gap in the prefix needs its own successful proof.

Here is why a short experimental prefix can deceive. Write Z = C₀, K a b = a, V = K Z and S a = a V. For M = Cₙ consider

    (M M) S M M.

For n positive the iteration length is p = nⁿ. Starting at M, S reaches V, then Z, then I, then V again. Applying the final M sends the three phases to Z, I and M respectively. Failure occurs exactly at p ≡ 2 modulo 3. The residues of n modulo 3 give 0, 1 or (−1)ⁿ, so this is precisely n ≡ 5 modulo 6. At zero direct reduction gives Z. Every input normalizes, and infinitely many outputs have the wrong shape.

```python
import blc, numerals

F = blc.parse("00010101011010000110000000101010")
assert numerals.concrete(F, 5) is None  # the 5,000-transition budget runs out
assert [numerals.concrete(F, n, 100000) for n in range(6)] == [True]*5 + [False]
assert numerals.concrete((0,), 0) is True       # I C₀
assert numerals.concrete(((0,),), 1) is False  # (λn.I) C₁
```

In the [29-bit study](../28-exchange.md) size alone rejected 274,323 total programs. Another 29,021 needed a concrete shape test and two needed symbolic cancellation. The six-input cutoff through 32 bits was established by exhaustive universal proofs and counterexamples. A [43-bit program](../92-122.md) makes it to 122 before its first wrong answer.
