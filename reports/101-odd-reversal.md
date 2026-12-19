# An odd power of a reversal stack fails the strict reader

The [finite evaluator](../dag38.py) gained a `rev` node that tracks how many times a reversal R has been applied without expanding the stack: R a b = b a, and applying R twice to the same seed cancels (`reverse` in [dag38.py](../dag38.py)). [odd41.py](../odd41.py) uses the exact level of such a stack to reject programs whose output can never be a Church numeral.

Use full β-normalization without η, M=Cₙ, Z=C₀ and R=λa b.b a. Define the **level** of a term by

* level(M)=0;
* level(h x)=3^k if h is a chain of k level-0 heads ending in R and level(x)=0;
* level(a b)=level(b) if level(a)=0, and level(a b)=level(a)−1 if level(a)≥2 and level(b)=0;
* otherwise undefined.

**Claim.** If F=λx.t is closed and level(t)>0, or t=X Z with level(t[0])≥2 (X the outer variable), then F Cₙ is not a Church numeral for the inputs the search certifies — concretely, the strict reader fails. The level counts surviving binders after the reversal stack has collapsed: each R over a level-0 stack triples the remaining count, and an odd power leaves a positive residue that the two-binder numeral test cannot accept.

## Why the level is exact

R reverses an application stack. A stack of k copies of M on top of R applied to a level-0 term produces 3^k applications before the seed is reached; the `rev` node in [dag38.py](../dag38.py) accumulates the count j exactly instead of expanding the tower, and two `rev` nodes with counts j and l cancel by min(j,l). Modes 4–8 of `classify` combine this with the cycle and suffix tests of [notes 95](95-folding.md) and [98](98-suffix.md). The `rejects` test only fires when the level computation is defined, so undefined shapes leave the case open.

## Limitations

The level algebra covers M, R, Z and their applications only. It proves failure of the strict numeral test, not divergence: the same programs may still normalize. The witness input in the ledger is the one the search certified, not necessarily the first failure.

## Example and check

    00010101010101101010000001101101001101010
    F = λa.((((((a a) a) λb c.c b) a) (a a)) a)

is rejected by `odd41.rejects(F)`, certified at input 3 in [the ledger](../results/round6.csv); direct evaluation gives numerals at inputs 0 and 1. Six of the 359 expressions were rejected this way. Run `python3 -m unittest test_round6.Examples.test_examples`.
