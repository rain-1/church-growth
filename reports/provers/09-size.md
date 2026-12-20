# 9 · Counting a normal form by differentiating a geometric sum

[Guide](README.md) · [Symbolic normalizer and size rules](../../symbolic.py) · [Derivation and further recurrences](../25-size-algebra.md) · [Comparison](11-scale.md)

**Goal.** Derive a formula for the unshared BLC size of the full β-normal form of F Cₙ. The output may be an arbitrary normal tree. The surprising part is how to recover the bit cost of crossing binders while copying a subterm exponentially many times.

## Carry an open normal form symbolically

Extend ordinary de Bruijn syntax with a positive numeral Cₑ, the partial iterator Cₑ g and the iteration g^⟨e⟩(x). A bracketed exponent denotes composition count. These are abbreviations for ordinary terms on the chosen input range. Substitution traverses every compressed operand and shifts free indices under binders.

Contract exposed redexes before normalizing their operands where possible. Fold literal numeral spines. Use Cₐ Cᵦ = C indexed by bᵃ, nested iteration with multiplied counts, and the fact that repeatedly applying Cₘ to a positive numeral of index x yields index x raised to mᵉ after e repetitions. Identity and constant functions absorb positive composition powers. Reducing λx.g x to g requires g independent of x and already known to be an abstraction. Expanding one β-step under that lambda supplies the justification.

A repeating symbolic state permits a finite transient and period. For count n, an entry time j no later than the lower bound and period p dividing twelve permit selecting j+((n−j) mod p). A needed residue triggers a split. Keep that same residue throughout the calculation. The standard `formula` path starts at n ≥ 8. Normalization uses a work allowance of 450 new recursive evaluations and a syntax-size guard. It may leave an iteration for the size algebra.

## Count the bits carried by the holes

For each open expression store its size s and, for each free variable, the number of occurrences and the sum of their local depths. Index i contributes i+2 bits. Application adds sizes, two more bits and the two free-variable tables. Abstraction adds two bits, removes the newly bound variable, decrements outer free-variable keys and increases each remaining depth sum by its occurrence count.

Suppose a normal step body E has k occurrences of the parameter, with local depths summing to h. Require k constant, between 1 and 500 in the generic rule. Require substitution to create no new redex. The checker accepts holes used only as operands with no hidden dependence inside a compressed operation. It also permits a neutral seed and a plain, neutral-preserving context. A neutral term has a variable head, so inserting one as an operator keeps the head rigid.

Remove the holes, subtracting 2k+h bits. Removing the parameter binder also decreases each outside index by one. Subtract the number a of those external occurrences. Call the remaining bit cost b. If the seed currently has size s and c occurrences free in it, one application gives

    c′ = k c + a
    s′ = k s + b + h c.

Indeed a copy inserted at depth d costs s+d c. Summing d over holes gives the missing term h c. The depth sum of each particular outer variable follows the second equation with its own count and depth contribution.

## Solve the recurrence symbolically

Set P = kᵉ and G = 1+k+…+k^(e−1). Differentiate formally with respect to k while holding e fixed. Then

    cₑ = P c + G a
    sₑ = P s + G b + h (P′ c + G′ a).

To verify this, use P_next = kP and G_next = kG+1. The product rule adds exactly P c + G a to the derivative part, supplying the previous free count at every step. At k = 1 take P′ = e, G = e, G′ = e(e−1)/2. Otherwise P′ = eP/k, G = (P−1)/(k−1), G′ = (P′−G)/(k−1). Fractions are exact. Apply the same solution to each outer variable's depth sum to permit nested iterations. A closed answer must have no free entries left.

## A one-bit mistake per iteration

Take F = λn q.n (λx z.z x) q. Each step adds a lambda, a z and an application, worth six bits. It also pushes the single free q one binder deeper. The answer including the outer binder is 7n+4. A counter tracking only new constructors would predict 6n+4.

```python
import atlas, scale, symbolic

step = (((0, 1),),)
F = ((((1, step), 0),),)
s = symbolic.formula(F)
assert scale.compare(s, scale.add(scale.times(scale.X, 7), scale.const(4))) == 0
for n in (8, 9, 12):
    assert scale.evaluate(s, n) == atlas.point(F, n, 30000) == 7*n + 4
```

The formula comes from the recurrence. The three finite comparisons check the implementation. A rejected template can still normalize, for instance when an inserted lambda creates a redex that erases most of the copied expression. Those cases require separate identities or a different evaluator.
