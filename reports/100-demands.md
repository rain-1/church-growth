# Divergence from recursively defined argument demands

Some 41-bit programs loop forever even though no single state repeats: the argument demanded in each cycle is itself defined by a recursive equation. [forcing41.py](../forcing41.py) proves weak head divergence of F Cₙ with an abstract interpretation that treats such arguments as *bottom*.

Use full β-normalization without η. The machine keeps nodes for subterms with unknown free variables. Three special values appear: `unknown` (any term), `hungry` (a fresh argument demand), and `bottom` (proved divergence). Applying g to x runs the body of g on x. The key clauses:

* `act(hungry, x)` is bottom exactly when `test(x)` holds, i.e. applying x to a hungry argument reaches bottom. So a function that recursively demands a divergent argument is itself bottom.
* In mode 1 a repeated (g, x) pair returns unknown: a bare cycle is not a proof. In mode 0 the prover may *assume* bottom for a repeated pair (coinduction), recording the assumption; if the assumption is later used and the result is not bottom, the run is discarded (`Limit`).
* Mode 2 additionally rejects when both g and x demand their arguments.

`probe` wraps F Cₙ with extra applications of a numeral before testing, which finds loops that only start after the first one or two outputs are consumed.

**Soundness.** Every concrete head reduction from a state denoting a non-bottom value is mimicked by the abstract run, because unknown can stand for any term and bottom is only introduced by the demand test or a verified coinductive assumption. If the run ends at bottom, the head reduction of F Cₙ never reaches an abstraction, so no normal form exists. This is weak head divergence; it says nothing about values under binders.

## Limitations

The budget is a fixed number of abstract steps (15,000), not a timer, but exhaustion simply leaves the case open. The assumption mode can over-approximate and discard its own proof; it never produces a false rejection, because a used assumption that fails raises `Limit`. The probe arguments are 0, 1 or a fixed numeral.

## Example and check

    00010101010110000001011010110101001101010
    F = λa.(((((a λb c.(c c) b) a) a) (a a)) a)

is rejected at input 3 by `forcing41.forces(F, 3, 15000, 1, 0) == True`, and

    00010101100000011001011100110110100011010
    F = λa.(((a λb c.c ((b (c b)) c)) λd.a) a)

is rejected at input 2 only with a probe, `forces(F, 2, 15000, 2, 1)`. Run `python3 -m unittest test_round6.Examples.test_examples`. In [the ledger](../results/round6.csv) this family accounts for 38 of the 91 rejections at 41 bits (37 `demand` plus 1 `demand-probe`).
