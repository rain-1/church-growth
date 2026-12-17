# A loop can forget most of its stack

Take [C74](../results/36/resolutions.csv), applied to C₀.

    010001101000010101100001110001101010
    (λx.x x) A       A x = x (λy.x (λz.y)) x x

The evaluator sees a growing list of arguments. Looking for the very same term a second time misses the proof. After 24 head contractions with the simplifications below, **only one old operand matters**. Two more head contractions restore that operand and the operator, adding one argument to the stack. This proves divergence even to weak head normal form.

## A measure that allows simplification

Use deterministic leftmost head β steps up to the first lambda on a closed term, with no reduction under that lambda. Let L(t) be their count when finite. If t contracts by one arbitrary β step to u and L(t) is finite, then L(u) exists and is at most L(t).

Induct on L(t). At zero an internal contraction preserves the outer abstraction. If the contraction was the head step the conclusion is immediate. Otherwise write the head redex as (λx.b) a, possibly with further operands. The other step was inside b, a or a further operand. Contract the head first. Contracting the residuals of the other step now gives the same result as doing that step first followed by the head step. In a there may be zero or many residual copies after substitution. Apply the induction hypothesis successively to those finitely many contractions, starting from the shorter head trace. The bound stays strictly below the original length throughout.

This lets us combine head steps with any finite forward β simplifications. Every head step strictly spends one unit of a hypothetical finite budget. Repeated internal simplifications alone would give no such proof.

## The stack criterion

Split applications into an operator and operands, nearest operand first. During a nonempty segment of head steps, record the greatest number d of entry operands actually popped, using the lowest stack height immediately after each pop. Simplification of pending operands is allowed by the lemma. Require the same literal operator at exit, at least the entry stack height and equality of the first d operands with the entry prefix.

Replay the segment above an arbitrary suffix, omitting all rewrites of that suffix. No substitution uses it. The first d operands and operator are restored, so this can go on forever. The budget lemma rules out a finite weak head trace. In particular there is no full β-normal form by normal order standardization.

[head36.py](../head36.py) checks all earlier entry points and uses bounded simplification. A timeout gives no conclusion. The four numbers in the ledger are entry, exit, d and net stack gain. They count the chosen mixed trace, so they need not be step counts of pure head reduction.

| Cases | Input | Entry to exit | Read | Gain |
|---|---:|---:|---:|---:|
| C5 | 1 | 2 to 3 | 1 | 0 |
| C7 | 0 | 2 to 7 | 1 | 0 |
| C68, C69 | 0 | 1 to 2 | 1 | 0 |
| C70 | 0 | 5 to 7 | 1 | 1 |
| C71 | 0 | 1 to 5 | 1 | 1 |
| C72 | 0 | 6 to 7 | 1 | 0 |
| C74 | 0 | 24 to 26 | 1 | 1 |

Run `python3 -m unittest test_tier36.Tier36.test_replay test_tier36.Tier36.test_head` on goblin. The test replays the certificates from the original programs. This criterion is sufficient only.
