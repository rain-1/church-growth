# The two previous orbits determine the next one

Case 5 in [round 6](../results/round6.csv) was the first remaining 41-bit expression. Its bits are `00010101010101100000011011010100000101010`. Write M = Cₙ, Z = C₀, I = λx.x and R = λa b.b a. Put

    X₀ = M
    Xᵢ₊₁ = R Xᵢ
    F M = Xₙ M Z M M.

**Theorem.** For every n ≥ 0 this has a full β-normal form exactly equal to a Church numeral, with no η rule. In particular it halts under normal order. The proof gives no useful estimate yet of the value of that numeral.

A tempting approach is to keep reducing until a numeral appears. That misses the most useful information. We want to know *when the next numeral appears after the first one*. An orbit of period four can pass through three distinct kinds of nonnumerical function between two visits.

## Why a long string of M arguments empties a stack

Write Yᵢ(p) for the p-fold composition of Xᵢ, with p positive. A superscript on a function means iteration. We work up to β-conversion throughout. In particular Yᵢ(1) equals Xᵢ since Xᵢ is an abstraction.

For now n ≥ 16. Call a numeral large, denoted E, if its index is at least n and has the following residue.

| Input | Residue of every E index |
|---|---|
| odd | 1 modulo 2 |
| even, divisible by 3 | 0 modulo 12 |
| even, coprime to 3 | 4 modulo 12 |

Any nontrivial application tree of M's is large. Indeed Cₐ Cᵦ = C_(b^a), and for even n the bases are even, giving zero modulo four, while an even exponent gives one modulo three for a base coprime to three. Products of two or more indices from M and E have the same property. In particular M M is large.

Let Dₕ consist of M, E and all Yᵢ(p) for 1 ≤ i ≤ h, with p equal to 1, n or a large index. Two facts hold simultaneously.

1. Dₕ is closed under application.
2. Xₕ maps Dₕ into Dₕ₋₁ for h positive.

For h = 0 only the first claim is needed. Given closure at h−1, applying Xₕ to a lower argument v gives v Xₕ₋₁ in Dₕ₋₁. On Yₕ(p) it gives Xₕ iterated p times on Xₕ₋₁, which also stays below h. This proves the second claim. To finish closure, powers of Xₕ now work on every argument. A smaller positive level Xᵢ acting on Yₕ(p) gives Yₕ(p) Xᵢ₋₁, already covered, and any remaining smaller-level iterations use closure below h. A numeral acting on a power simply multiplies the exponent.

Consequently each M supplied to a positive-level power lowers its level at least once. After reaching a numeral, one more M guarantees E. This proves the key reset, for 1 ≤ i ≤ n and s ≥ n,

    Xᵢ Y₁(s) = Y₁(s) Xᵢ₋₁ = Xᵢ₋₁ M ... M = E
                                      s copies

since X₁ z = z M. Here and below an equality to a class asserts membership. Each visit to E may have a different index.

## A machine whose states move with its height

Fix a level i. Start at E and apply Xᵢ repeatedly. Record the classes E, A = Yᵢ₋₁(q), B = Yᵢ₋₂(q), and J = Y₁(q) for large indices q. Let Fᵢ(k) denote the class after k applications starting from any E.

The first row F₁ stays at E. The second alternates E and A because X₂ Y₁(q) resets. For i ≥ 3 the four transitions are

| Current state | Next state | Reason |
|---|---|---|
| E | A | C_q Xᵢ₋₁ is Yᵢ₋₁(q) |
| A | Fᵢ₋₁(q−1) | Xᵢ₋₁ Xᵢ₋₁ = M M by pair cancellation |
| B | Fᵢ₋₂(q−2) | Xᵢ₋₂ Xᵢ₋₁ = M X₁, then the reset |
| J | E | The reset |

For the third line, Xᵢ Yᵢ₋₂(q) first becomes Yᵢ₋₂(q) Xᵢ₋₁. The first of those q applications gives Y₁(n), and the second gives E. In the second line the first application gives M M. Both identities use R a (R b) = a b.

Translate answers back to the current height. A from the previous row means B here, while J stays J. At height three B is J. The code stops on any translation it cannot justify. In particular it never assumes a missing state cannot occur.

The resulting rows list the visits up to, but excluding, the next return to E.

| Input | Row at i ≥ 3 |
|---|---|
| odd | E A |
| divisible by 6 | E A J |
| even, coprime to 3, i = 0 mod 3 | E A J |
| even, coprime to 3, i = 1 mod 3 | E A |
| even, coprime to 3, i = 2 mod 3 | E A B J |

This is a finite induction certificate. Each row length divides the available modulus. Thus q−1 and q−2 select fixed entries, regardless of the unobserved index. Once two consecutive rows repeat, the recurrence repeats forever, since after height three there is no further height-specific branch. [reversal41.py](../reversal41.py) constructs the rows, checks the periods and compares the pair at heights 5 and 6 with 17 and 18.

## Finishing the program

Xₙ M is Yₙ₋₁(n). On Z its first three iterations give I, Xₙ₋₂ and M M. We are now at Fₙ₋₁(n−3), with two M arguments left.

For odd n and multiples of six this is E. For even n coprime to three this is A, hence Yₙ₋₂(q). To apply a power Yᵢ(p) to M, the first two iterations give Fᵢ₋₁(n−1), by the same calculation as the A transition. Translate back, walk to E, then use Fᵢ for the remaining iterations. Only the residues of p and n matter.

* When n = 1 mod 3, i = n−2 is 2 mod 3. Row i−1 has period two. Its odd entry becomes B here. Two more steps give J and E. Now q−4 is zero modulo four, so the first M already gave a numeral.
* When n = 2 mod 3, i is 0 mod 3. The odd entry of row i−1 becomes B or J. Either goes to E in one step since row i−2 has period two and its q−2 entry is E. The remaining q−3 steps give A by the period-three row. The second M is now exactly the preceding period-four calculation at level i−1.

Inputs 0 through 15 are checked separately by the shared evaluator. The theorem covers the entire domain.

## Reproduction and scope

Run `python3 -m unittest test_round10.Mathematics.test_return_times test_round10.Mathematics.test_stack_variants` and `python3 round10.py`. The sample through 159 is a control. The finite recurrence proves the tail. The recognizer handles an application of Xₙ to a homogeneous numeral tree followed by up to four supported arguments, including I, Z and K M. It requires a separate small-input check. The four-argument bound keeps every moving level used by the table above its initial exceptional rows. It is conservative when a translated state falls outside the table.
