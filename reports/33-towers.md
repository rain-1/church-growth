# When two exponential loops are the same computation

Consider the 32-bit program `00010110000001110010111011101010`. On the Church input Cₙ its output index for n ≥ 2 is the result of starting at n and iterating

    A(x) = x n^x

n times. We count the bits of the unshared full β-normal form without η. A Church numeral Cₖ scores 5k+6. The [arithmetic interpreter](29-indices.md) supplies the index expression. The question here is where to put that number in the eventual order.

Write E(x)=n^x, F(x)=x^x and G=F iterated n times from n. Superscripts on maps below mean iteration. The crucial identity is

    E(A(x)) = n^(x n^x) = (n^x)^(n^x) = F(E(x)).

Since E(n)=F(n), induction gives E(Aⁿ(n))=F(G). Taking a logarithm gives the **exact** answer

    Aⁿ(n) = G logₙ G.

This puts it strictly between nG and Gⁿ (ordinary power), including room for the small additive decorations in the old atlas. The loop is [law 5974](../results/order32/laws.csv) in this edition. The algorithm found the identity by trying E as a change of variable.

## A reusable comparison procedure

[towers.py](../towers.py) works on the family

    finish(step^k(seed)).

A step or finish is a product and power tree in n and x, with x the current value. The seeds here are fixed-height powers of n, including 1. After one step they are at least n. The count k is a hereditary polynomial in base n plus an integer offset. The checked fragment has positive integer expressions, bases at least n for variable exponents, and monomial bases when raising to a power. We use three sufficient tests. An unsuccessful test gives no verdict.

The [edge ledger](../results/order32/orbits.csv) contains **712** adjacent comparisons among 713 entries, including aliases and reference points. Old branch IDs in this file denote their underlying indices before the 5k+6 conversion. The initial sort uses a trial synchronized count of 12. Every edge then needs one of the following proofs. Transitivity suffices to compare the whole chain.

| Successful test | Strict | Equal |
|---|---:|---:|
| Different rates of adding exponential layers | 23 | 0 |
| Preserved power inequality | 353 | 0 |
| Change of variable with aligned tails | 66 | 270 |

### Exact arithmetic without expanding a tower

Store sums of integer multiples of n^e recursively, sharing identical exponents. Collect equal keys, distribute multiplication, and replace (n^a)^b by n^(ab). For fixed n tending to infinity the highest differing exponent decides the eventual sign. Indeed distinct ordered integer exponents differ by at least one eventually, so the winning monomial has a factor of at least n over each smaller one. The number of terms and coefficients in each symbolic comparison are fixed. This proves the rule recursively. Clocks may have signed coefficients.

For symbolic states put X=n^z, where z outruns every fixed-height expression in n. Formally z=n^ℓ. The distinguished summand ℓ=logₙ z exceeds every fixed-height expression too. In the nonnegative state expressions a monomial whose exponent involves ℓ dominates ℓ itself, and ℓ dominates each fixed monomial. The same leading-term induction therefore applies. The code only adds raw ℓ terms in exponents when multiplying powers of z. It never treats ℓ as an integer or multiplies raw logarithms. For comparing n-powers involving ℓ the gaps in these formal exponents are either fixed integer gaps or grow without bound. Identity of stored expressions is an algebraic identity even before the dominance hypotheses hold.

### Counting layers

Write T₀(x)=x and Tⱼ₊₁(x)=n^Tⱼ(x). Give x height zero, give an independent expression height −∞, use maximum at a product and use max(h(a),1+h(b)) at a^b. For a dependent tree P of height h and x ≥ n there is a fixed-height cost c=c(n) with

    Tₕ(x) ≤ P(x) ≤ Tₕ(x^c).

For the lower bound follow a path realizing h. For the upper bound give x cost 1 and independent subtrees their own values. Add costs at products and powers with dependent exponent. Multiply costs at powers with independent exponent. To verify this, products of Tⱼ(x^a) and Tⱼ(x^b) fit inside Tⱼ(x^(a+b)), by induction on j. At a dependent exponent take log base n first. The logarithm of the base fits at height h−1, as does the exponent. An independent power uses Tⱼ(w)^b ≤ Tⱼ(w^b) for w large and integer b ≥ 1. This proves the envelope by structural induction.

Put D=T₅(n). The checker requires c²<D for every step and finish. For y ≥ D and h ≥ 1 we have

    P(y)^D ≤ Tₕ(y^c)^D ≤ Tₕ(y^D).

At the first level this uses D y^c ≤ y^D. Each higher level preserves a factor D of slack. Thus one initial power reserve pays for **all** later positive-height steps. In particular, t repetitions of a step of height h from y ≥ D are bounded above by T indexed by ht on y^D, even after raising the result to D. The lower bound drops the reserve. For a height-zero finish use P(y) ≤ y^D directly.

The first step is checked to lie between n and T₁₂(n). After a bounded prefix the state exceeds D and is still fixed-height. The envelope now bounds the answer between towers at n of heights hk−O(1) and hk+O(1). The shift and finish change the constant only. Define speed to be h times the count with its constant removed. Unequal speeds in this algebra differ by an unbounded amount, so the larger speed eventually wins.

### Preserving a lead at equal speed

Factor each nonconstant count into its coefficient gcd times a common primitive clock. Equal speeds imply the same primitive clock and the same total height per synchronized unit. Let r be step height times count offset plus finish height. Put a=max(r₁−r₂,0) and b=max(r₂−r₁,0).

At 12 synchronized units the checker computes symbolic states X,Y, both at least D. To prove the first wins it suffices to prove

    Tₐ(X) > Tᵦ(Y^D)^D.

The remaining heights, including finishes, are j+a and j+b for some j ≥ 0 once the input is large. Apply Tⱼ to the inequality and use the lower envelope on the first tail and the upper envelope on the second. In particular the second tail fits below T indexed by j+b on Y^D even with a height-zero finish. Equivalently the stronger inequality survives each whole synchronized unit by the power-reserve bound. The finite prefix yields an induction valid for unbounded counts.

### Discovering a change of variable

For the remaining pairs try maps φ built from the two steps, small powers, products and powers of n. Search a few integer shifts. With synchronized updates A,B check

    Yⱼ = φ(Xᵢ)              at a particular symbolic prefix
    B(φ(X)) = φ(A(X))       as a formal identity.

This proves Y at j+t equals φ of X at i+t for every t ≥ 0. The ledger records direction, j−i and φ. The base uses min(i,j)=6. Reserve r=4+max(i,j) units, substitute the formal state at i+(clock−r), and apply the remaining r−i and r−j units with their offsets and finishes. The state satisfies the growth hypothesis on z by the lower envelope. Compare the resulting expressions exactly. For equalities the code also checks the finitely many synchronized counts from 8 through r−1 directly as symbolic identities. The primitive clocks in this inventory are at least n from input eight.

For example let A(x)=n^(x^n), B(y)=n^(ny) and φ(x)=x^n. Then B(φ(x))=φ(A(x)). Consequently

    A^k(n) = n^(B^(k−1)(n^n))   for every k ≥ 1.

The 24-bit `000101100001011101011010` and 30-bit `000101011000011001110110001010` implement opposite sides at k=n. They share law 6023. The same proof works for any positive repetition count.

## Checks and scope

Run `python3 integrate.py` and `python3 -m unittest test_integrate` on goblin with [the 32-bit ledgers](../results/32). The tests also substitute clocks outside the inventory. [Note 34](34-order.md) gives the remaining comparisons, explicit special families and the numerical hierarchy. The algebraic proofs here require mathematical review. The prover is incomplete outside this inventory. Neither a successful sort of finite samples nor a failed search for a change of variable settles a comparison.
