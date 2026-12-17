# Collisions under powers

For a closed F, take the domain to be the n ≥ 0 for which F Cₙ has a full β-normal form, with Cₙ = λf x.fⁿ x. We prove six 25-bit programs have domain {0} and three more have empty domain. Their BLC strings are the rows marked collision, eta-loop, return and erase-head in [the ledger](../results/failures.csv).

## A grammar that cannot normalize

Fix any positive input. First reduce certified numeral expressions to positive numerals using [exponentiation](06-families.md). Form expressions from leaves by binary application and unary wrapping t ↦ Cₐ t with a positive. Count leaves ignoring the wrappers.

A duplicator is λx.E where E is such an expression with at least two leaves, all x. A product uses arbitrary duplicators as leaves. **Every product with at least two leaves lacks a normal form.**

Choose a deepest binary junction A B. Each side is a single leaf with possible wrappers. If A = Cₐ A′, contract to a copies of A′ nested around B. The innermost A′ B still exists because a is positive. Repeat until its operator is a bare duplicator. Contracting it substitutes B at least twice, giving another product with at least two leaves. Continue indefinitely within these subterms.

All binders in the resulting starting grammar are used, including both binders of every positive numeral. The [nonerasing λI theorem](https://github.com/rain-1/lambweh/blob/c14ede9/reports/34-nonerasing.md) therefore turns this infinite reduction into absence of a full normal form. Confluence transfers that conclusion through preliminary reductions, including δ U → U U for δ = λx.x x. The argument alone makes no WHNF claim. Input zero would destroy the nonerasing hypothesis and is checked independently by normalization in [cutoff](../domains.py).

## Three head loops

Write K = λa b.a. All three loops persist under an arbitrary pending input.

* For F x = x (λy.x y), set E X = λy.X y. After δ F → F F, the head states F (E^j F) reduce to (E^j F) (E^(j+1) F), then to F (E^(j+1) F) by peeling the j binders. Each round takes at least one step.
* For T x = x (x (K x)), start δ T → T T. If Y head-reduces to T, then T Y → Y (Y (K Y)) →* T (Y (K Y)). The new operand head-reduces through T (K Y) and (K Y) ((K Y) (K (K Y))) to Y and hence T. This proves the invariant for every round.
* In δ (λx.x ((λy.x) x)), the unused binder contracts away, exposing δ δ. Confluence rules out full normalization.

The first two are specific templates in [families.py](../families.py). The product rule and erasure apply to infinite families.

## Exhaustive result

Run on goblin from the repository root.

    python3 atlas.py
    python3 study.py
    python3 first_failure.py
    python3 -m unittest test_families

The old positive and nowhere procedures leave 19 rows at size 25, including three with a known failure and 16 unresolved. [Ten positive proofs](06-families.md) and these nine domain proofs finish them. At exactly 25 bits we find 14,307 total, 21 empty and six with domain {0}. Through 25 bits the 33,382 programs have only four domains, namely all inputs, no inputs, {0} and {0,1}. The unique latest first failure remains input two for `000101100001100001101010`. These counts rely on enumeration and Python proof replay.
