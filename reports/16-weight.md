# Counting the applications that survive erasure

Consider `0001000110100001011101000110`.

    λn.δ (λx.n x (K x))
    δ x = x x
    K x y = x

Inputs are Cₙ = λf z.fⁿ z. We require full β-normalization without η. This program returns normal forms of 9 and 11 BLC bits at zero and one. At every larger input it never even reaches weak head normal form.

## A weight for an erasing computation

Fix m ≥ 2. Write F x = xᵐ (K x), where the superscript means iteration. We must decide F F. A naive count of F occurrences includes copies about to be erased. Instead use the grammar

    P ::= F | P P | P (K P)

with weight

    w(F)       = 1
    w(P Q)     = w(P) + w(Q)
    w(P (K Q)) = w(P) + w(Q) − 1.

Regard F and K as named macros. All weights are positive. A product with weight at least two has a head F with a pending argument. Follow its left spine to the first redex.

* With a plain operand Q, F Q reduces to Qᵐ (K Q). Its new weight is (m+1)w(Q)−1. The increase over 1+w(Q) is m w(Q)−2 ≥ 0.
* With a wrapped operand K Q, F (K Q) reduces by head steps to Q, because the outer K Q discards the rest of the iteration. The old weight was already w(Q).

Pending arguments add the same amount before and after either transition. The grammar is preserved. Starting at weight two, the head machine always has another transition. Both macros take finitely many positive head steps in the original calculus. Neither returns a bare lambda en route. This proves genuine head divergence.

At zero F x = K x, so F F returns K F. At one F x = x (K x) and F F reduces to F. These boundary cases explain why an inequality needs m ≥ 2.

## Two nearby programs

The same input-dependent F also gives F δ = δᵐ (K δ). For positive m the innermost δ (K δ) reduces to δ, leaving δ^(m−1) δ. From two onward this contains Ω = δ δ in a nonerasing term, so [λI](07-collisions.md) rules out a normal form. The first two inputs normalize.

For the third stack-return row let T x = x (K x) and U = Cₘ T. The program returns T U, which reduces to U (K U). This is exactly the invariant state in [note 14](14-cycle.md), giving head divergence at m ≥ 2. At zero T I normalizes and at one T T normalizes.

## A second grammar for ordinary stacks

The stack-product checker admits binary products of duplicators λx.E, where E is any application tree of at least two x leaves, or x x I. It permits a trailing I on any product already containing a binary junction. A leaf applied only to I is excluded.

In any such composite, the head leaf has a genuine product as first argument. Substitution for x creates a product with at least two factors and possibly an extra trailing I. All outer pending arguments remain legal. Hence an endless sequence of head contractions precedes any external input. This includes both the programs that ignore their input and closed products later applied to C₀.

One further case is δ A for A x = x (x I x). If Y reduces by head steps to A then A Y exposes Y (Y I Y), hence A (Y I Y). The new operand reduces through A I Y to Y and then A. Starting at A A this repeats forever.

## Check and scope

The [ledger](../results/proofs28.csv) names three stack-return, ten stack-product and one identity-return certificates. Run `python3 replay27.py results/initial28.csv` and `python3 -m unittest test_words` on goblin. [traps.py](../traps.py) recognizes the stack grammar recursively. For the weight proof it matches the displayed iterator template, with m supplied by the input. It does not synthesize weights automatically.
