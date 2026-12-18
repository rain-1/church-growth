# A counterexample at five that squares can never hit

Take the 38-bit program C354, `00010101011001100000010111010110101010`. On M=Cₙ it computes

    T₀ = M
    Tᵢ₊₁ b = Tᵢ b Tᵢ
    answer = T_{n²} M M.

Use full β-normalization without η. Two nested n-fold iterators on the same constructor multiply the depth. [At depth n](37-stacks.md) there was a counterexample at five. This time **every input gives a Church numeral**. Here is the stronger result for arbitrary positive depths i and n≥2.

| Parity of n | Exactly when Tᵢ M M is nonnumerical |
|---|---|
| even | i ≥ 5 and i ≡ 1 mod 4 |
| odd | i = 5 |

An even square is a multiple of four and no square is five. Zero and one pass by direct reduction. The proof was found by [levels38.py](../levels38.py). It also recognizes 23 other open cases in the third pass. This is a theorem about outputs. A nonnumerical row here still normalizes.

## Why we can do finite arithmetic on functions

The blocks are a numeral of index at least two, a single Tᵢ at positive level, or a composition power of such a Tᵢ of length at least two. Every index and nonsingle length has the parity of n. On the left a numeral raises a numerical index to a power or multiplies a repetition count. Its result has the level of the right argument.

On the left a positive level gives a result **strictly below the maximum** of the two levels. At each new maximum h, first handle Tₕ on all smaller arguments. For h>1 expand to two applications at lower levels. For h=1 and numerical input b the result is b iterated n times on M. A power of Tₕ can repeat the step since it stays below h.

Now handle Tᵢ on an argument of level h for i=1 through h in order. The first application Tᵢ₋₁ b either uses the previous column entry or, at i=1, gives a power of b. In the latter case applying that power to M was covered by the first step. Otherwise both operands of the last application are below h. Repetitions are valid for the same reason. This induction uses finite counts only, however huge.

The checker generalizes the induction to bodies E(b,X,M) in place of X b X, with X at level i−1. An intermediate can retain level h only by ending in b down its right branches. At each application whose right side ends in b, the left must be independent of b. It therefore has level at most i−1. All other applications either have both sides lower or use a top operator on a lower argument. The body itself must end elsewhere. These syntactic checks justify the same induction, without assuming termination of any trial evaluation.

## How the checker finds the period

Keep 0 for numerals. Tag levels 1 through 6 exactly and levels from 7 by 7+(i−7 mod 4), using a negative sign for singles and a positive sign for powers. Build a relation for each pair of tags. Start with the numeral rule. Repeatedly add consequences of expanding one constructor with every possible predecessor tag. In particular 7 can follow 6 or 10. Add powers of length two for even n or three for odd n, then close under two more copies. The finite saturation stops when no entry grows. The preceding induction proves that every actual result is included. Spurious possibilities can cause the test to decline.

Here is the entire output column after the two M operands, ignoring sign.

| level tag | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| even | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| odd | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |

A power of T₁ has one initial binder. On a fresh variable z, T₁ z is z iterated n times on M, and composing it preserves the neutral head. This proves both directions of the table. The table is synthesized by trying successively finer partitions. The program needs no list of exceptional inputs.

Run `python3 -m unittest test_tier38` on goblin to check these columns, the constructor tests and the square-clock decision. The rank and abstraction proofs above are mathematical arguments.
