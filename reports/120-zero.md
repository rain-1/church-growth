# An exact growth law with only zero left open

*Update. [Note 126](126-zero.md) proves weak head divergence at zero.*

The 43-bit program at rank 770617622 is

    0100011010000001010111001110011100011011010
    F = (λx.x x) G
    G a b = a (a (a (K b))) a b
    K u v = u.

**Theorem.** On every positive Church input M = Cₙ, F M has the full β-normal form C_(n^n), without η. Its unshared BLC output size is therefore 5 nⁿ + 6 bits. The running maximum restricted to positive inputs has this same formula.

## A constant preserved by the transformer

Expand F M to G G M. With superscripts for iteration,

    F M = G³ (K M) G M.

For every b, the expression G (K M) b reduces to M (K M) b. Any positive number of iterations of a constant function gives that same constant function, so this is M. In fact G (K M) β-reduces to K M under its binder. Thus all three steps leave the starting constant unchanged. The two remaining arguments give M M, exactly C_(n^n).

## What happens at zero?

Put Z = C₀ and D x = x x. Now G (K Z) reduces to I, and G I reduces to D. Consequently

    F Z = G D G Z = (G G) (G G) D G Z = F F D G Z.

The apparently inert constant has become a self-application. This equality alone gives no verdict on the new expression. Even if F Z normalizes, its shape would still need to be checked.

The [arrow checker](114-arrows.md) found the tail while scanning the joint frontier. It succeeded for n ≥ 2 and a direct check gave the numeral one, but the zero-input check did not succeed. The program stays [open](../results/remaining44.csv) in the strict census. Its eventual running maximum over defined outputs is already determined, since any fixed finite value at zero is eventually overtaken. No placement in the strict atlas is claimed.

Run `python3 -m unittest test_round12.Mathematics.test_positive_tail` to check the source, the simplification, the automated tail proof and the distinction from a strict verdict. The exact index and zero-input reduction above are hand derivations.
