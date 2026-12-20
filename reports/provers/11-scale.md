# 11 · Exact eventual comparison by cancellation

[Guide](README.md) · [Sparse algebra](../../scale.py) · [Rational extension](../../strata.py) · [Mathematical argument](../25-size-algebra.md#comparing-symbolic-answers)

**Question.** How can we compare two size formulas when even the number of digits is too large to compute? Here the task is to determine the sign of f(n)−g(n) for all sufficiently large n. This includes exact ties. An effective threshold need not be returned.

## Normalize the arithmetic

Use a sparse sum of monomials with rational coefficients. A monomial is a finite product of n and fixed primes raised to exponents represented recursively in the same language. In the program base key 0 means n. Empty sum means zero and empty product means one.

1. Add by merging equal monomial keys and delete zero coefficients. Subtract by negating coefficients. Multiply by distributing over terms and adding exponents at each shared base.
2. To exponentiate a single monomial, multiply its exponents by the new exponent. Factor a positive integer coefficient into primes and add the corresponding exponents. Pull each constant integer part of a prime exponent back into the rational coefficient.
3. Sort the remaining keys deterministically and intern or cache comparisons. This representation identifies 4ⁿ and 2^(2n) before any limiting argument.

The implementation bounds sparse sums at 50 terms, factorized coefficients at 10,000 and absolute constant prime shifts at 500. It can decline an expression. In particular distributing an arbitrary variable power over an addition would be invalid.

## Compare products through their logarithmic ratio

For monomials A,B collect the differences of their exponents by lower-level monomial h. Then

    log(A/B) = Σ_h h(n) [a_h log n + Σ_p b_hp log p].

Visit h from greatest to least, recursively using this same comparison. At a row with nonzero a_h, its sign wins because log n eventually exceeds every constant. Otherwise compare the positive rational product of p raised to b_hp with 1 by integer arithmetic. The checker requires integral prime coefficients of absolute value at most 100,000 for this step. If the product is one, proceed to the next row.

Why can lower rows be ignored? At the bottom distinct integer powers of n separate by at least a factor n. Inductively the ratio of a larger exponent monomial to a smaller one outgrows log n on the supported expressions. Therefore even a lower row carrying log n cannot cancel a nonzero constant on the leading row. Constant prime powers have already moved into coefficients. The first nonzero logarithmic row thus makes the monomial ratio tend to zero or infinity. Subtract the original sums, collect identical terms, and take the sign of the coefficient at the largest surviving monomial. If no term survives, the two expressions agree.

For example, compare 4ⁿ+n¹⁰⁰ with 2^(2n)+3ⁿ. The leading exponentials cancel exactly. The second expression then wins eventually, despite the large polynomial in the first.

## A deliberately narrow extension involving e

Some branches contain B = (n+1)ⁿ linearly. Write P = nⁿ and express a branch as a rational expression plus B times another rational expression. Clear denominators already known positive on the tail. Group the resulting ordinary monomials using B = P(1+1/n)ⁿ. The leading coefficient now has form

    a + b(1+1/n)ⁿ   →   a + b e.

The code checks the signs at 2.718 and 2.719 using exact integer scaling. The factorial series through 6 gives 1957/720 > 2.718. Starting at 1/7! subsequent terms shrink by a factor at most 1/8, so the remaining sum is at most 8/(7·7!), keeping the total below 2.719. Agreement of the two nonzero signs proves the eventual sign. Disagreement or zero leaves the comparison open.

```python
import scale as s, strata

n, c, p = s.X, s.const, s.power
a = s.add(p(c(4), n), p(n, c(100)))
b = s.add(p(c(2), s.times(n, 2)), p(c(3), n))
assert s.compare(p(c(4), n), p(c(2), s.times(n, 2))) == 0
assert s.compare(a, b) == -1
# Compare (n+1)^n with 3 n^n in the rational extension.
zero, one = c(0), c(1)
assert strata.compare((zero, one, one, one),
                      (s.times(strata.P, 3), one, zero, one)) == -1
```

## What the comparator assumes

The algebra is used on the restricted exponents produced by the size compiler. It does not justify arbitrary nested real powers. Special negative base keys in the implementation refer to named faster functions. Their ordering is supplied by [separate inequalities](../26-ackermann.md). They may be used only in the external positions where those inequalities apply. For a periodic law, compare matching residues separately. For a record comparison, also account for [earlier inputs](15-records.md).
