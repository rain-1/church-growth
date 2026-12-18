# A 39-bit program that tests the least nondivisor

The [earlier first failure record](51-depth.md) through 38 bits was eight. This program gives Church numerals on **0 through 37**, then fails at 38. It normalizes on every input. Its successes and failures are not eventually periodic.

    000101011001011000000110110001100011010
    λm.m (m R (K m)) (K m) m
    R a b = b a       K a b = a

Apply to M=Cₙ. Use full β-normal forms without η. Failure means the result is not a Church numeral. No growth comparison is involved.

**Exact test.** Inputs 0, 1 and 2 succeed. For n>2 let m be the smallest integer ≥2 that does not divide n−2. The program returns a Church numeral precisely when

    n ≡ −1, 0 or 1   (mod m).

The failures through 500 are 38, 98, 122, 158, 218, 242, 278, 338, 362, 398, 422 and 458. In particular every input 38 mod 60 fails. This gives a lower bound of 38 on the largest first failure through 39 and 40 bits. Unresolved programs could still push it higher.

## From lambda terms to a walk

Check zero and one by β-reduction. Fix n≥2. Put X₀=K M and Xᵢ₊₁=R Xᵢ. The result is Xₙ iterated n times from X₀, applied to M. Write B₀=X₀ and Bⱼ=Xⱼ^[n] for j≥1, with brackets for composition powers. Indeed M X₀=X₀, and M Xⱼ=Bⱼ.

The crucial cancellation is **Xᵢ Xⱼ=M for every pair of indices**, even unequal ones. At zero on the left this is immediate. At zero on the right unfold the left reversal. With both positive cancel two reversals and use induction. Consequently applying Xᵢ for i>0 has this transition table, where Tⱼ denotes the operation of applying Xⱼ.

| Current value | Next value |
|---|---|
| M | Bᵢ₋₁ |
| B₀ | M |
| Bⱼ with j>0 | Tⱼ^[n−1](M) |

The last line follows by applying Bⱼ to Xᵢ₋₁. Its first copy gives M, leaving n−1 copies. **Only the first row depends on i.** Every departure from M is followed by strictly descending subscripts until M returns. To see this, construct the outgoing arrow of Bⱼ in increasing order. Its defining walk starts by visiting Bⱼ₋₁ and can only go lower or restart at M. Thus all table evaluations terminate by induction. The B terms themselves normalize since each positive reversal puts its argument at the head and adds an operand of smaller depth.

## From the walk to one integer

Let Lᵢ be the return time from M to M under Xᵢ, i≥1. We have L₁=2. At the next level the first step reaches Bᵢ, the second reaches the point n−1 steps along the old cycle. Measure the distance from there back to M, taking zero if already there. This gives

    Lᵢ₊₁ = 2 + ((1−n) mod Lᵢ).

Residues are least nonnegative. More generally use height h≥1, apply Xₕ a total of c≥1 times from B₀ and then supply M. Just before that last argument the distance to M is (1−c) mod Lₕ.

**The last argument succeeds at distances 0 and 2, and at distance 1 only for B₀.** At M or B₀ this is immediate. A positive Bⱼ is at distance 1+((1−n) mod Lⱼ). At distance 1 it maps M to Bⱼ₋₁. At distance 2 it maps M to M. At any greater distance it maps M to another B, since Bⱼ M takes exactly one step beyond Bⱼ's outgoing arrow. No B is a numeral. B₀ has three initial binders and every positive B has only one, with a variable head. This proves total normalization.

We need one extra bit of information for independent clocks h and c. On the first cycle B₀ is the predecessor of M. Each new cycle keeps the old predecessor unless its length is 2, when the new B replaces it. Indeed, a nonempty suffix of the old cycle has the same last state. For example n=3, h=c=2 gives B₁ just before the last argument, at distance 1, and fails.

For h=c=n the final distance is Lₙ₊₁−2. At n=2 this is 2. For n>2, the update at k increases k by one exactly when k divides n−2. The sequence therefore climbs from 2 to the least nondivisor m, then jumps to m+1−d where d=(n−2) mod m. It repeats those d consecutive values. As m≤n−1 we have reached this cycle by the time of interest. Since 1≤d<m it too divides n−2, so

    Lₙ₊₁ = m − ((m−n−2) mod d)
          = m − ((m−4) mod d).

The only way to replace B₀ is to reach length 2 again, which occurs precisely when d=m−1 and the height reaches m. This completes the independent-clock procedure in [delay40.py](../delay40.py). On the diagonal when d=m−1 the displayed formula gives Lₙ₊₁=2 for m=2,3 and 4 for m≥4. Neither gives distance 1. Thus **on the diagonal** success is equivalent to Lₙ₊₁≤4.

For m≤4 the test always passes. Otherwise it passes exactly when d>m−4. This is the claimed congruence.

The first possible m≥5 requires 12 dividing n−2. At 14 and 26 the remainders of n−2 modulo 5 are 2 and 4. Both pass. At 38 it is 1. The walk visits B₀, M, B₃₇, B₂, B₁ and returns to B₀ every five steps. After 38 steps it is at B₂. The last M yields B₀=K C₃₈. A single extra binder survives.

## No period, but an exact density algorithm

Given any proposed eventual period p, choose a prime q>max(p,5). Take n−2 divisible by lcm(1,…,q−1) and prescribe its residue modulo q. The moduli are coprime so we can choose arbitrarily large such n. Residue 1 fails and residue q−1 succeeds. Both have the same n modulo p. No eventual period works.

Let Dₘ=lcm(1,…,m). Among the residues n−2 modulo Dₘ with least nondivisor m we have exactly j Dₘ₋₁ for 1≤j<Dₘ/Dₘ₋₁. Count those whose residue modulo m is at most m−4, and divide by Dₘ. Summing through m=t gives a lower bound on the failure density. All uncounted failures have n−2 divisible by Dₜ, of density 1/Dₜ. This proves existence and gives arbitrarily tight rational bounds. At t=31 the density is between 0.02567684237525 and 0.02567684237528.

Run `python3 delay40.py 500` and `python3 -m unittest test_census40` on goblin. The latter checks the actual program syntax and compares the formula with an independent power evaluator and the generic β interpreter. The infinite argument is mathematical, not formalized in a proof assistant.
