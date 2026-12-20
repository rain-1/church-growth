# 10 · Read a numerical recurrence out of a lambda term

[Guide](README.md) · [Extractor](../../indices.py) · [Specialized identities](../../arithmetic.py) · [Historical formulas](../29-indices.md)

**Goal.** Given a program F, construct an arithmetic expression e(n) and justify F Cₙ =β C indexed by e(n) over a stated tail. On the through-32-bit frontier this interpreter extracted 2,244 of 2,284 missing recurrences. Structural identities supplied the other 40. Proving the equation and ordering its growth are separate tasks.

## An example where the first step conceals the difference

For M = Cₙ, n ≥ 2 and state X = Cₓ, application computes an exponent in reverse operand order. Hence

    X (X M)      has index  (n^x)^x = n^(x²)
    X (M X)      has index  (x^n)^x = x^(nx)
    M (X X)      has index  (x^x)^n = x^(nx).

Starting at x = n all three updates agree. The second and third agree forever. For x > n ≥ 3 the first beats the second since log(t)/t decreases for t ≥ 3. Multiplying log(n)/n > log(x)/x by nx² gives the required logarithmic inequality. Both updates increase in x, so a strict lead persists. This compares the n-fold loops without computing the second large term.

## The output language

An expression is an integer, input n, a uniquely bound index variable, an arithmetic operation or the node

    iter(k, seed, v → B)

whose value is obtained by applying v ↦ B exactly k times to seed. A nested B may read n and variables bound by outer loops. Use fresh serial numbers, then rename bound variables in traversal order when rendering. Multiplication and addition remove trivial factors and summands. Flatten (aᵇ)ᶜ to a^(bc). Only introduce subtraction when the remaining count is known positive.

## Evaluate with exact symbolic indices

Read the application of F to a formal input numeral. Variables read environment slots, lambdas capture their body and environment, and applications invoke the following abstract rules.

* Distinguish identity, zero and positive numerals. Identity returns the operand. Zero applied to anything gives identity. A positive count k applied to a numeral of index b returns index bᵏ, including b = 0. For a known iteration multiply counts. A rigid function letter becomes a map applying that letter k times. Otherwise save the count and operator.
* To apply a closure, read its body in the extended environment. To recognize one as a numeral, use a fresh letter and then a distinct seed with count zero. Require a lambda-shaped second stage. The correct letter adds its multiplicity to the chain count. A chain ending at the seed of this probe proves the index. A one-argument test can instead identify a power of an outer probe's letter acting on the fresh seed.
* Limit probe nesting to three. Every probe has its own identity. Confusing two probes could turn an outer capture into an apparently valid inner numeral. An unsuccessful recognition keeps the original closure.

## Infer the loop by one generic step

For a saved positive iteration on a positive numerical seed, invent a fresh **arbitrary positive** integer v. Apply the operator to Cᵥ. If this gives a positive numerical expression B(v), emit the iterator above. Induction on the count justifies it at any fixed n. Every step again satisfies the hypothesis, regardless of how quickly v grows.

When B = v leave the seed alone. A B independent of v is the answer after one positive step. For a independent of v the compiler also recognizes

| Update | k-fold answer from s |
|---|---|
| v+a | s+ka |
| v·a | s·aᵏ |
| vᵃ | s raised to aᵏ |

When symbolic induction fails, compute the first actual image. Try equality with the seed or a fixed point at that image. If a conservative lower-bound calculation guarantees k ≥ 2, peel one application and retry on the shortened iteration. The bound calculation saturates at six. Exhaustion of the 2,600 application budget, unsupported syntax or a nonnumerical final value leaves extraction unresolved.

```python
import blc, indices, numerals

F = blc.parse("00010110000110011011010")
expr = indices.extract(F)
print(indices.render(expr))
assert indices.evaluate(expr, 2) == 2**256
assert all(numerals.concrete(F, n) for n in (0, 1))
```

At n = 2 the first state after the seed is 16. The next is 2²⁵⁶. The ordinary arithmetic replay declines very large exponents, bit lengths or counts. It is a small cross-check. The general derivation is the symbolic evaluation and induction. See [the tower comparator](12-towers.md) for what happens when two extracted loops look different but represent the same computation.
