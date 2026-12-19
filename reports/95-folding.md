# Two first failures hidden at level 256

At the bottom of the [previous frontier](90-census44.md) were two related programs.

    A = 000101010110100000010110011101101101010
    B = 0001010110100101011010000001101101000110

Both normalize everywhere. Both give Church numerals at 0, 1, 2 and 3. **Both first fail at 4**, producing a single abstraction with a variable head. The levels of their surviving blocks are **252 and 255**. Use full β-normalization without η. No assertion about their eventual numericality is needed.

## A calculus with two integers per value

Put M=Cₙ, K a b=a, and h=nⁿ for n≥2. Write X^[p] for a positive composition power.

    A M = Xₕ M                  X₀=M, Xᵢ₊₁ b=b (Xᵢ Xᵢ) Xᵢ
    B M = Xₕ^[h] (K M)          X₀=M, Xᵢ₊₁ b=b Xᵢ

Each program uses its own tower. In B, the first application gives M immediately, leaving Xₕ^[h−1] M. In A, the inner self-application matters. Deleting it would change the computation.

Represent a numeral Cₖ by (0,k), and Xᵢ^[k] by (i,k) for i>0. Applying (0,k) to (j,r) gives (0,rᵏ) if j=0 and (j,rk) otherwise. Applying a single Xᵢ to a block b uses the displayed equation. Applying a power repeats this operation.

**Why the calculation terminates.** At positive left depth with maximum depth d the result has depth below d. Prove this by induction on d. Write Wᵢ for the one or two operands appended by Xᵢ. Each is a block of depth <i, by the induction hypothesis for the self-application. First consider Xᵢ applied to any block below depth d. Appending Wᵢ involves only smaller depths, hence the result stays below d. This works again for each subsequent copy. Now let b have depth d. The first operand of Wᵢ is at lower depth, so b acting on it was covered by the first case. All remaining arguments and copies stay below d. This gives a finite calculation for every input. The X terms also normalize by the same induction under the initial binder. Their positive powers concatenate nonempty argument lists behind a variable and therefore have exactly one initial binder.

## A finite proof of the two failures

[blocks44.py](../blocks44.py) evaluates these equations independently of the general interpreter. It keeps integers below 16 exact and represents larger ones by 16 plus their offset modulo 12. Multiplication and exponentiation respect these classes. For the latter, use moduli 3 and 4 separately. Unit bases need only exponent parity, while nonunits are zero modulo the corresponding prime power after at most two factors. Zero and one are kept exact. For bases at least two the threshold is crossed by exponent four at the latest.

To execute an inexact number k of repetitions, follow the states until a repeated pair occurs. The code requires entry by step 16 and period dividing 12. All exponents represented by k then select the same state. The procedure aborts if this fails. Repetition of an abstract state need not mean equality of the underlying huge integers. It means every represented continuation satisfies the same next bound.

| n | h | A result | B result |
|---:|---:|---:|---:|
| 2 | 4 | (0,16) | (0,16) |
| 3 | 27 | (0,27) | (0,27) |
| 4 | 256 | (252,16) | (255,16) |

The second coordinate is a representative. For example, 16 means at least 16 and congruent to 4 modulo 12. The first coordinate is exact. The two positive depths on the last line settle failure. Zero and one are checked on the actual BLC syntax by direct reduction.

The search found these rejections **before** the two-integer model was built. The general evaluator keeps all iteration counts below 257 exact in this pass. A clock like 4⁴ then gets to build 256 distinct closures without needing to prove that the construction itself has entered a short cycle. Larger arithmetic still uses residues. This pass found 67 distinct rejections at input four, with two more at other thresholds.

## Recognizing a numeral during the calculation

An independent improvement handles a different obstruction. An iteration can build a new function at every step even when all these functions are numerals. Their closure representations need never repeat. [dag38.py](../dag38.py) can now recognize the intermediate numeral before searching for a cycle.

Take a known abstraction g and a fresh rigid letter a. If g a reduces to a, g reduces to I. Otherwise first establish that g a reduces to an abstraction. Give it a second fresh variable z. The only counted results are z and chains aᵏ z. The count is exact below a cutoff and otherwise stored by residue. The letter contributes one only to a valid chain. No recursive probe is allowed while these names are in scope.

The two abstraction checks are essential. I a z also gives a z, but I is not C₁ under β alone. With the binder checks, reducing the bodies on fresh names is precisely reduction underneath two binders. A successful result justifies replacing g by the numerical class. Failure to recognize it merely retains the closure.

For an all-input proof the evaluator checks every exact index below the cutoff and one representative of every remaining residue class. The same congruence and cycle conditions apply with moduli 2, 6 or 12 and cutoffs at least four. A concrete reduction can fill a missing **exact** point only. Across the combined search this produced 797 positive proofs and 101 rejections.

### A smaller cycle inside the new results

The 39-bit `000101010110100000010111000000010101010` first fails at five. Here the exact success set can be read off by hand. Put W=λa b c.c and U x y=x W y. The program returns U^[h] M applied to M for n≥1. Each step appends W before the final argument, by direct β reduction. Since M W=W, successive copies of W give W, K I, I and repeat. Supplying M to those three states gives C₀, I and M respectively. Thus failure occurs precisely at h≡2 modulo 3, equivalently n≡5 modulo 6. At zero the result is numerical by direct reduction. This is another appearance of [the three-state cycle](35-carriers.md), now behind a changing closure.

Run `python3 -m unittest test_round5.Examples` for the two independent calculations and `python3 round5.py` for the saved witnesses and finite-class proofs. The all-input theorem about termination uses induction. The finite computations use checked conditions in Python, without proof-assistant verification.

## Catching a numeral one operation earlier

The next smallest positive example, `00000101010111000011000011101000111011010`, has the form

    F M = λf.M T (K M) M f
    T x = x (λy.x y).

Whenever x reduces to an abstraction λu.E, the function λy.x y reduces by **β alone** to λy.E[u:=y], an α-renaming of the same abstraction. No such simplification is permitted for a rigid variable. This distinction is crucial to the strict numeral problem.

At n=0 the body reduces to M f. At positive n, T (K M) gives M. Each remaining update replaces a numeral of index a by the numeral of index aᵃ. Let a₀=n and aᵢ₊₁=aᵢ^aᵢ. The output is C_(n^aₙ₋₁) for n≥1, since the final application to M raises n to that index. The last binder again gives a β-renaming.

The early version of the checker simplifies λy.E y only when E is independent of y and already known to denote an abstraction. It also tries the fresh-letter test **before** storing a new iterator base. A recognized numeral can then be exponentiated immediately. This second search resolved another 471 positive and 8 negative cases. These counts measure the combination of the two improvements. Run `python3 round5.py` for replay.
