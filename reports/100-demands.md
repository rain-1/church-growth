# Divergence from recursively defined argument demands

Some 41-bit programs loop forever even though no single state repeats: the argument demanded in each cycle is itself defined by a recursive equation. [forcing41.py](../forcing41.py) proves weak head divergence of F Cₙ with an abstract interpretation that treats such arguments as *bottom*.

Use weak head reduction to refute full numericality without η. The machine keeps nodes for subterms with unknown free variables. Three special values appear: `unknown` (any term), `hungry` (a fresh argument demand), and `bottom` (proved divergence). Applying g to x runs the body of g on x. The key clauses:

* `act(hungry, x)` is bottom exactly when `test(x)` holds, i.e. applying x to a hungry argument reaches bottom. The hungry class contains functions as well as divergent terms. Only applying two hungry values forces bottom.
* In mode 1 a repeated (g, x) pair returns unknown: a bare cycle is not a proof. In mode 0 the prover may *assume* bottom for a repeated pair (coinduction), recording the assumption; if the assumption is later used and the result is not bottom, the run is discarded (`Limit`).
* Mode 2 additionally rejects when both g and x demand their arguments.

`probe` wraps F Cₙ with three applications of I or three of C₂ before testing, which finds loops that only start after the first one or two outputs are consumed.

## Justifying a recursive demand

Use the finite budgets from [note 106](106-tables.md). Hungry is the single recursive row H on H gives bottom. Other arguments impose no constraint. Bottom itself inhabits H. Thus for instance λx.x x is hungry, even though it has a normal form.

For each interned closure use the finite list of direct body evaluations completed during the proof as its rows. For a row mapping argument class T to result class V and a budget j smaller than the closure budget, application to any T at j must take between one and j+1 head contractions, reaching V with the remaining budget j+1 minus the number used. This simultaneously defines all closure predicates at each finite budget from smaller budgets. As in note 106, prefixing one head step increases the budget by one.

An actual abstraction satisfies its recorded rows by induction on budget. Apply it to the indicated argument and spend one contraction. The recorded body computation is justified at the smaller budget by the application rule, the environment assumptions and the induction hypothesis for newly built closures. Discarded environment slots are unused. A successful test on H proves the H row by a direct body evaluation. The shortcut on two hungry arguments follows from that row. For a recursive call, every assumed bottom pair must actually finish at bottom. Its completed row or the hungry shortcut therefore justifies the use of that pair at every smaller budget. A failed check rejects the entire run.

This proves divergence of exactly the term tested. If a probe was supplied, the original application might still have a WHNF. Every Church numeral accepts both three-I and three-C₂ probes without divergence, so either test still gives a valid rejection.

## Limitations

The budget is a fixed number of abstract steps (15,000), not a timer, but exhaustion simply leaves the case open. The assumption mode can over-approximate and discard its own proof; it never produces a false rejection, because a used assumption that fails raises `Limit`. Probe code zero supplies no arguments.

## Example and check

    00010101010110000001011010110101001101010
    F = λa.(((((a λb c.(c c) b) a) a) (a a)) a)

is rejected at input 3 by `forcing41.forces(F, 3, 15000, 1, 0) == True`, and

    00010101100000011001011100110110100011010
    F = λa.(((a λb c.c ((b (c b)) c)) λd.a) a)

is rejected at input 2 only with a probe, `forces(F, 2, 15000, 2, 1)`. Run `python3 -m unittest test_round6.Examples.test_examples`. In [the ledger](../results/round6.csv) this family accounts for 38 of the 91 rejections at 41 bits (37 `demand` plus 1 `demand-probe`).
