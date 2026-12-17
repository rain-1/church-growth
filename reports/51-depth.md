# The first failure at eight

This 36-bit program returns a Church numeral on 0 through 7. At 8 it returns a normal form with **one** initial lambda. Every odd input succeeds, and every input has a full β-normal form. The [census](52-census36.md) shows that no program through 36 bits needs a later first witness.

    000101010101100000011011010100011010
    λn.n R n n (K n) n
    R a b = b a       K a b = a

Here and below use Church inputs M=Cₙ, application associates left, no η, and positive powers of functions denote composition. C₀ and C₁ inputs are checked directly. For n≥2 put X₀=M and Xᵢ₊₁=R Xᵢ. Call Cₓ with x≥2 a block at depth zero. A block at positive depth i is a positive power of Xᵢ. Such a block normalizes to one lambda followed by a variable head with operands. Indeed Xᵢ appends its child and composition simply repeats the append. The depth is a property of this representation.

## Two ways to lose a level

A numeral on the left preserves the depth of its operand. It raises the operand's index to a power at depth zero, or multiplies a repetition count at positive depth.

If the left block has positive depth and the maximum depth is d, the result has depth **strictly below d**. Induct on d. A single X₍d₎ applied to a lower block y gives y X₍d−1₎, entirely at lower levels. Repeating that step works for any power on the left and any lower argument. Now a single Xᵢ with 1≤i≤d applied to a depth-d argument y gives y Xᵢ₋₁, just covered. Subsequent copies act on a lower block. This proves the claim and gives a terminating arithmetic evaluator.

[C11 and C40](../results/36/resolutions.csv) both build Xₙ and supply n further copies of M. In C40 the first M supplied to the composition R to the nth power builds Xₙ. Depth can fall by more than one. It cannot run out of arguments before reaching zero. This applies to arbitrary positive numerical seeds of index at least two and matching or longer strings of numerical operands.

For C53, Xₙ M gives n copies of Xₙ₋₁ in composition. The first applied to K M gives M. Thus there are n−1 applications of Xₙ₋₁ from M, followed by **one** application of the resulting block to M. Here are all intermediate depths starting just after K M.

| Input | Depths before final operand | Final depth |
|---:|---|---:|
| 2 | 0 0 | 0 |
| 3 | 0 1 0 | 0 |
| 4 | 0 2 1 0 | 0 |
| 5 | 0 3 0 3 0 | 0 |
| 6 | 0 4 1 0 4 1 | 0 |
| 7 | 0 5 0 5 0 5 0 | 0 |
| 8 | 0 6 5 3 0 6 0 6 | 5 |

[depth36.reversal_trace](../depth36.py) uses the two equations above. It keeps counts below 12 exact and larger counts modulo 12. A large repetition must find an abstract cycle starting by 12 with period dividing 12. See [the congruence proof](43-six.md). This is a finite check of these seven rows. The descent theorem itself uses exact integers and works regardless of whether such a cycle is found. A separate check uses [the general application calculus](../power35.py).

## Why all odd inputs succeed

Assume the seed and operands have odd indices at least three. From any such numeral, an even number of applications of Xᵢ gives another odd numeral. For i=0 this is arithmetic. At positive i the first application gives an odd power of Xᵢ₋₁. Applying Xᵢ again makes that power act on Xᵢ₋₁. The first copy gives Xᵢ₋₁ Xᵢ₋₁ = M M by cancelling pairs of reversals. An even number of copies remain, so induction on i applies. In C53 the count n−1 is even, proving the claim.

This also settles two rejections at three.

* C39 makes three applications of X₃ from M. Its extra λz.a z contracts back to a when a is an abstraction. The result is a power of X₂.
* C36 iterates a ↦ a R a M three times from M. The first step gives X₂ cubed on M, hence W, an odd power of X₁. Write its length as q. W R applies R to q copies of M, giving an odd numeral since q≥3. To see the lower bound, the first two X₂ actions give an odd numeral of index at least three, and that index is q. Thus (W R) W M iterates W on M a positive odd number of times and gives a numeral C_z of odd index z≥3. Now **change seed** to C_z. The last update gives z copies of the new X indexed by z−1 acting on M. Pair off z−1 copies. The last one leaves a positive power at depth z−2.

## Changing one application changes the induction

C47, `000101011000011000010110110100011010`, uses a ↦ a (λb.b a b) from K M, then supplies M. Here there is a different invariant. At rank zero allow I and numerals of index at least two. At positive rank i allow any positive composition power of

    λb.E

where the leaves of E are b and fixed objects of smaller rank. Require E to end in b (follow the right branch of each application). At **every** application disallow both children ending in b. The three bodies b (a a) b, a (b a) b and b a a b also pass this test.

Application preserves the rank of the **right** operand and at rank zero preserves whether that operand is I or a numeral. For a left operand at rank zero use the identity or take a power. For a single constructor at rank i acting on rank j, induct lexicographically on (maximum, sum) of the two ranks. Evaluate the body from the leaves up. Each intermediate rank is that of its last leaf. In each application at least one side ends at a captured rank below i. The other is either below i or has rank j. Either the maximum drops or the sum drops. The whole result has rank j, so a finite repetition of the constructor is valid as well.

Consequently C47 can build a higher rank at every step and still return a numeral when supplied M. Its first update drops K M to M. C54–56 build constructors starting at I. C58 supplies a fixed constructor at every update. The same proof handles all these syntaxes, any positive iteration count and the other constructors accepted by [the structural checker](../depth36.py). For example, with a acting as h on numeral indices, λb.b a b acts as x ↦ h iterated x times from x. Even when application preserves rank it can increase the repetition count dramatically.

Run `python3 -m unittest test_tier36` on goblin. The rank and depth arguments are mathematical inductions. The code checks syntactic hypotheses, numerical prefixes and the finite traces. The full set of even failures of C53 remains open here.
