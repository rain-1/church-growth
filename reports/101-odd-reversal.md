# An odd power of a reversal stack fails the strict reader

Use full β-normalization without η, M = Cₙ, Z = C₀ and R = λa b.b a. Write X₀ = S for an odd Church numeral of index at least three, and Xᵢ₊₁ = R Xᵢ. Powers denote iteration. This corrects the explanation of the round 6 test. Its level is a **lower bound**, and two R's on the same side do not cancel.

## The odd return theorem

If T is another such odd numeral, Xᵢ² T reduces to an odd numeral of index at least three for every i ≥ 1.

For i = 1, each step applies the current numeral to S. In general R a (R b) reduces to a b. Thus Xⱼ Xⱼ = S S. For T = Cₖ and i ≥ 2 we have

    Xᵢ T = Xᵢ₋₁^k
    Xᵢ² T = Xᵢ₋₁^(k−1) (S S).

Since k−1 is even, use the result for i−1 repeatedly. This proves the theorem by induction on height. The numeral after each pair may have a different index.

In particular any positive odd power of Xᵢ applied to T leaves an odd power of Xᵢ₋₁ when i ≥ 2. And every positive power of Xᵢ for i ≥ 1 fails the strict numeral test. Apply it to a fresh f. The head is f with one or more arguments Xᵢ₋₁. A numeral on f must expose a lambda.

## The rule

[odd41.py](../odd41.py) works for every odd n ≥ 3. Level zero denotes an odd numeral of index ≥ 3. A positive level d guarantees a positive odd power of Xᵢ for some i ≥ d. An undefined level gives no information.

* M has level zero. Applying one level-zero term to another preserves level zero.
* A chain of k nested level-zero iterators on R makes at least 3ᵏ layers on a level-zero seed. This follows by multiplication of the positive odd iteration counts.
* A level-zero iterator on a positive level preserves the lower bound. It multiplies two odd exponents.
* A level d ≥ 2 on a level-zero argument gives level d−1 by the theorem.

The final Z test also rejects Xᵢ^p Z for i ≥ 2 and odd p. For p = 1 this is I. The next two iterations produce Xᵢ₋₁ and S S. If p ≥ 5, an odd number of steps remains on the numeral S S. Thus for p = 3 or p ≥ 5 a positive-level power survives.

## Example and check

Case 7, `00010101010101101010000001101101001101010`, has body Xₕ (M M) M with S = M and h = n^(n^n). Its output at n = 3 still has level at least one. The witness 3 need not be the first failure. This proves nonnumericality, with no inference of divergence.

Run `python3 -m unittest test_round6.Examples.test_examples` and `python3 round6.py`. Six rejections in [round 6](../results/round6.csv) use this rule. The related [finite evaluator](../dag38.py) can use exact paired cancellation when both depths are known. With an unknown prefix it retains only a guaranteed suffix above an opaque seed. [Note 107](107-return.md) extends the return theorem to even inputs.
