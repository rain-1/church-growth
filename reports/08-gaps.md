# A gap that repeats forever

Use full β-normalization on Cₙ = λf x.fⁿ x with n ≥ 0. Scores count unshared BLC bits without η. A recovery is a defined input after an undefined one. An internal gap additionally requires a defined input before the failure.

## Recovery at 31 bits

`0001011000110010001101000011010` is λn.n (λx.n) Ω with Ω = δ δ and δ = λx.x x. Zero returns Ω. Every positive input returns Cₙ because the outermost constant function discards its argument. Any closed head-diverging seed works. The checker accepts seeds certified by a head loop or pump.

## An internal gap at 33 bits

`000101100001011000001100001101010` is λn.n G n where G x = x K δ and K = λa b.a. More generally take Fᵦ Cₙ = Gⁿ Cₙ₊ᵦ for b ≥ 0, using b Church successors on the seed.

At zero the score is 5b+6. At positive n the first step gives K^(n+b) δ. Each further step consumes two unused binders while at least two remain. At the boundary,

    G (K δ) →* δ δ
    G δ     →* K K δ →* K
    G K     →  K K δ →* K.

Further steps on δ δ only add pending arguments to an endless head loop. Thus for r = b+2−n and positive n the exact score is

| Condition | Result | Bits |
|---|---|---|
| r ≥ 0 | K^r δ | 8+2r |
| r negative and odd | head divergence | undefined |
| r negative and even | K | 7 |

The first failure is b+3 and recovery follows at b+4. For b=0 the scores start **6, 10, 8, D, 7, D, 7**. This produces infinitely many isolated holes with a tunable onset.

## Discovery and limits

On goblin run

    python3 gaps.py --bits 33 --upto 4
    python3 atlas.py --program 000101100001011000001100001101010 --upto 10
    python3 -m unittest test_families

[The search](../gaps.py) enumerates λn.n A n, allowing A to mention n. It filters known positive-total and nowhere cases and looks for certified failure followed by measured success. Unknown evaluations do not count. The first command returns the 33-bit string with indices 3 and 4. The second uses the proved formula. The tests compare with direct evaluation for offsets 0 through 6.

[The census](07-collisions.md) excludes recoveries through 25 bits. Thus the minimum lies between 26 and 31 bits for recovery and between 26 and 33 for an internal gap. Neither upper bound is claimed minimal. This search also does not require there to be exactly one hole in the entire domain.
