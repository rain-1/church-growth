# Duplication before normalization

Here Cₙ = λf x.fⁿ x, n ≥ 0. A defined output has a full β-normal form, without η. Sizes count its unshared BLC bits. The [52-case ledger](../results/proofs27.csv) records ten applications of the first theorem and eight of the second. Both prove infinite families. The [checker](../closure.py) works on arbitrary positive inputs and the census checks zero separately.

## Expand first, then count

Consider the step S x y = x (y (x x)). The old value x occurs three times, even in self-application. Still, Cᵣ S normalizes for every r.

More generally, let S = λx.B be closed. Suppose every lambda **inside B** binds at most one occurrence of its variable. There is no restriction on the number of free occurrences of x in B. Then Cᵣ S has a full normal form.

To prove this, open the seed binder with a fresh q. Put A₀=q and form Aᵢ₊₁ by capture-avoiding substitution of Aᵢ for x in B. These are finite terms, and Cᵣ S reduces to λq.Aᵣ by expanding the iterator and contracting each step before simplifying the remaining redexes. Every binder inside Aᵢ is affine by induction. The inserted copies come with separate binders and their only possible free variable is q. The outer q itself can occur many times.

Now contract redexes inside Aᵣ. Each contraction inserts the argument at most once, preserves affinity and strictly decreases tree size. Thus this phase terminates. The prover only inspects B. It never has to construct the potentially exponential expansion.

The restriction matters. In the [two forks](10-forks.md), the new binder y is itself duplicated. Those programs first fail at two.

## An algebra for a different kind of duplication

Now allow repeated uses of y, even y y. Let a neutral normal form be a variable applied to zero or more normal arguments. Consider these values up to β-normalization.

* Positive Church numerals and identity I.
* Neutral normal forms R and their powers λz.Rᵏ z for k ≥ 1, with z fresh.
* Any of the above wrapped in finitely many unused binders, written K X = λz.X.

This class is closed under application. A wrapped operator drops one binder. I returns its operand. A neutral operator adds a normal argument. A neutral power iterates a neutral head on a normal argument, giving a neutral result. A positive numeral applied to another exponentiates, applied to I gives I, and applied to a constant function gives that constant function. Applied to R it gives a power, and applied to a power it multiplies the exponent by the numeral. These cases exhaust the grammar.

For S x y = E, build E from y, positive numeral expressions, I, application, constant wrapping and calls x V with V already in the grammar. The old value x need only **map the class into itself**. A fresh q has this property. Structural induction on E proves that S x inherits it. To normalize S x itself, take y fresh and normalize the body. Hence Cᵣ S normalizes for every positive r. For example,

    λn.n (λx y.n (x (y y)))

passes this test even though its inner binder is nonlinear. The test forbids arbitrary use of x as an operand. The map property alone would not justify x x.

## A size law from the same algebra

The 27-bit program `000001011100001011010110110` is

    λn q.n (λx.x x q) n.

Starting at a positive numeral and iterating x ↦ x x q preserves the class above. At zero the answer is λq.C₀ of size 8. At positive n put p=n^n. The first step gives A=λz.qᵖ z of size 5p+4 inside the q binder. Each q now has index one. Input one therefore scores 11 including the outer binder.

The second step A A q gives (qᵖ A) q. Outside A the variable q now has index zero, so this costs 4p+(5p+4)+4 = 9p+8 bits. This term has a variable head. Every later step simply copies the preceding normal form twice and adds two applications and q, sending size s to 2s+6. Including the outer binder the exact score for n ≥ 2 is

    (9 n^n + 14) 2^(n−2) − 4.

At four this gives 9,268 bits, beyond the default evaluator's state budget. The larger-budget test independently checks inputs zero through four.

## Check and limits

Run `python3 -m unittest test_closure` and `python3 replay27.py` on goblin. The formula is in [study.py](../study.py). These are sufficient normalization tests. Expanding first supplies one terminating strategy and makes no claim about every reduction order of the original term.
