# The exceptional zero really diverges

For the 43-bit program `0100011010000001010111001110011100011011010` write

    K u v = u
    G a b = a (a (a (K b))) a b
    F = G G.

[Note 120](120-zero.md) proves that F Cₙ has full β-normal form C_(n^n) for every n ≥ 1 and that F C₀ reduces to F F D G C₀, where D x = x x. **At zero the program diverges at weak head.** Thus its exact domain is the positive naturals, and its running maximum over defined outputs is 5 Nᴺ + 6 bits for every N ≥ 1.

## The small loop inside F F

All equations below use β reduction alone. A reduction to a weak head diverger suffices by the [head length lemma](115-spine.md). Put H = G (K G). Expanding it on any b gives

    H b →* G (K G) b = H b.

These are head contractions. Whenever H reaches operator position with one operand we are done.

Use Kʲ t for j nested constant wrappers. Two useful calculations are

    G (K² t) b →* t b
    G (K³ t) b →* t.

Thus G (K³ G) reduces to K G. Using F x = G³ (K x) G x we get

    F (K² G) →* G H G (K² G)
              →* H³ (K G) H G (K² G).

The last line diverges since its head is an applied H.

## Getting there

For arbitrary x, F x reduces to a term headed by x with first argument K x. Indeed expand G³ (K x) G from the outside. Each G a b puts a at the head with an operand. At the bottom G (K x) b reduces to x (K x) b. In particular F preserves weak head divergence, and F (K u) diverges whenever u does.

Set J = G F. Then J b = F³ (K b) F b. Thus J preserves divergence too, and J (K G) diverges by the calculation of F (K² G). Now G (K² F) reduces to F in the sense needed here. Under its binder the body reduces to F b, and F itself reduces to a lambda, so reducing under that lambda yields the same abstraction on both paths. No η principle is needed. Consequently

    F (K F) = G³ (K² F) G (K F)
            = G J G (K F)
            = J³ (K G) J G (K F).

The last expression diverges. Equivalently, one can keep λb.F b in place of F in J. It behaves identically on every supplied argument. Finally F F has the head prefix F (K F), so F F and hence F C₀ diverge.

## Check

The [guarded application prover](122-guard.md) independently finds two recurring application obligations on the simplified expression at input zero. Run `python3 -m unittest test_round12.Mathematics.test_positive_tail test_round13.Mathematics.test_domains`. The earlier test checks the positive tail and the limits of the original proof. The new one checks the divergence certificate and [complete domain](../results/domains13.csv). This establishes an exact growth law for an eventually numerical program. It remains outside the atlas of programs numerical on every input.
