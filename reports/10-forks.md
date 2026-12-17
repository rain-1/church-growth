# Two forks and a knot

We ask for a full β-normal form after applying a program to Cₙ = λf x.fⁿ x. Write δ = λx.x x and Ω = δ δ. The following proofs complete size 26. They are implemented in [orbits.py](../orbits.py) and [domains.py](../domains.py).

## Why the side of the loop matters

    00011000000101101001110110   λn.n P    P x y = y y (x x)
    00011000000101110110011010   λn.n Q    Q x y = x x (y y)

Both programs have domain {0,1}. Zero gives identity. One gives a normal form under the seed binder. For either step S, the second iterate on q contains (S q) (S q). Call this subterm L. For P we have L →* L (q q). For Q we have L →* q q L. Both permit endless reduction, even though the second exposes a variable head. Every later iterate contains this same second iterate before reduction. Positive Church numerals and both steps are nonerasing, so the [λI theorem](07-collisions.md) rules out full normalization. Both programs can expose an outer lambda.

## A self-reference that survives positive inputs

    01000110100000011001110110   δ B    B x y = y (x x)

Put Y = B B. Its reduct λy.y Y contains itself under a binder. Its only redex is again Y, so it has no normal form. Yet Y C₀ reduces to I. For n positive, Y Cₙ reduces to λz.Yⁿ z and hence to λz.z Y … Y with n copies. The variable head forces normalization of its arguments, which is impossible. By confluence the original term cannot normalize either. This is the last holdout of the 26-bit run.

## Other certificates

* The checker follows closed, head-diverging subterms through lambdas and arguments of variable heads in a closed body. Once the head is a bound variable, its arguments cannot be discarded. The free input would invalidate this reasoning. For example λn.n (λx.Ω) returns I at zero and diverges under the binder at every positive input. This case has a separate constant-bottom rule.
* Iterating δ on K^j δ, with K x y = x, removes one unused binder per step. At step j the value is δ and at j+1 it is Ω. More steps cannot restore normalization because the iterated δ and Ω are nonerasing.
* The closed-collision rule takes application trees of at least two duplicators λx.E, where E is a binary application tree with at least two leaves, all x. On the left spine the first duplicator consumes a nonempty product and replaces it by at least two copies joined by applications. The whole tree still has at least two leaves. This gives an endless head reduction before any pending input, even zero. We exclude numeral wrappers here because the full-normalization argument of [note 7](07-collisions.md) alone would not justify appending an arbitrary operand.
* Root contraction with a closed operand exposes earlier certificates, including the self-application families of [note 3](03-domains.md).

## Check and limits

Run `python3 atlas.py`, `python3 first_failure.py` and `python3 -m unittest` on goblin. Of 27,465 programs at 26 bits, 27,394 are total, 62 nowhere defined and nine mixed. Four new programs first fail at two. The [ledger](../results/failures.csv) lists all five champions through size 26. All domains through this size are initial segments or all inputs. This raises the minimum possible internal gap to 27 bits. The [33-bit upper bound](08-gaps.md) still stands.
