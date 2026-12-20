# Divergence now, or after one more argument?

The smallest cluster this method solves consists of cases 105, 106 and 109 of [round 6](../results/round6.csv). Take M = C₂, and use one of the following three constructors.

    a(u) = λb.b u b b
    a(u) = λb.b u (b b)
    a(u) = λb.b (b u b)

Set X₀ = M and Xᵢ₊₁ = Xᵢ a(Xᵢ). Each program at input 2 is X₂ M M. **All three diverge before exposing even their first lambda.** We count weak head β contractions, with no reduction under lambdas. The census asks whether every Church input gives exactly a Church numeral in full β-normal form, without η. A single such divergence refutes that property.

## Why the middle case matters

Write a = a(M) for the middle constructor. Then

    a a = a M (a a)
    a M = M M (M M).

The second line is a large positive Church numeral. So a a can expose a lambda. Demanding that it diverge immediately would rule out the very induction we need. Its useful property is that **every application of it diverges**.

[The prover](../demand_table.py) guesses a table of argument and result classes. Here B means no weak head normal form, L means divergence after any one argument, U allows everything. N contains all numerals of index at least two. A is a class of functions that the program's constructors may inhabit. Q describes two or more iterations of a member of A.

| Function / argument | B | L | N | A | Q | U |
|---|---|---|---|---|---|---|
| B | B | B | B | B | B | B |
| L | B | B | B | B | B | B |
| N | L | L | N | Q | Q | U |
| A | B | B | N | L | L | U |
| Q | B | B | N | B | B | U |
| U | U | U | U | U | U | U |

For u in N **or** Q, check the middle constructor against the A row. On b in N the two operands b u and b b combine to give N. On b in A or Q the left operand in a(M) is N, and the right operand is L or B, so the result is L. In a(u) with u in Q the left operand is itself L or B, giving B, which suffices for L. On B or L the result is B. Thus X₁ is in Q, and X₂ is in B. For the other two constructors replace the two L entries in the A row by B. The very same row checks give X₂ in B.

The input-dependent part of the proof fits into five entries of a single row. The sixth entry is U. The prover computes the Q row by composing the A row with itself, then requires that a third composition leaves it unchanged. It can enumerate a larger space with `wide=True`. The census used four candidate rows.

## Why the circular table is sound

A row can refer to its own class in argument position. Interpreting this as an ordinary inductive datatype would be unjustified. Instead give every assertion a finite observation budget k.

* At budget zero every class contains every closed term. U always does.
* B at budget k means no WHNF in fewer than k head contractions.
* For every other class S, a term g belongs at budget k if for every j < k, every column T and every u in T at budget j, the application g u takes r head contractions to a member of the result class at budget j+1−r, for some 1 ≤ r ≤ j+1. Reaching budget zero suffices.

This is well founded. Membership weakens when the budget decreases. Prefixing one head contraction to a member at budget k gives a member at k+1. For a function row, use the old obligation at j−1 with the same argument weakened by one, and prepend the contraction. At j = 0 the contraction alone suffices. For B it follows by counting steps. Hence B satisfies every row and application of two terms typed at budget k gives the indicated result at budget k, using j = k−1. L at every budget implies divergence on every argument by the U column.

For a lambda to realize a row, check its body at every input class under the corresponding assumption. The initial β step supplies precisely the decrease in budget. Variables and applications then follow by structural induction. The checker may give an unrecognized expression class U. A literal Cₙ with n ≥ 2 satisfies N because the row for N is idempotent and the A row stabilizes after two compositions. More explicitly, on a function of type T the resulting lambda iterates its row n times. For T = B or L the iterated result on any input is B, giving L. For N it gives N, and for A or Q it gives Q. No condition is needed for U.

Outside these checks the evaluator can keep ordinary closures, substitute arguments and use C₂ C₂ = C₄. A closure kept concretely represents a lambda with its environment instantiated. A table tag represents terms satisfying it at every budget. Application of a concrete closure uses β reduction, and application of a tag uses its row. These rules also justify erasing irrelevant information to U. Fuel exhaustion yields no conclusion.

## What was measured

Of 196 new table rejections, 167 establish weak head divergence of the application itself. In 29 the prover supplied one arbitrary argument. A Church numeral would halt on I, so the latter suffice for rejection even when the unprobed term has a WHNF. The implementation also permits two arbitrary arguments, since Cₖ I I normalizes for every k. Witness inputs need not be minimal.

Run `python3 -m unittest test_round10.Mathematics` and `python3 round10.py`. In [round 10](../results/round10.csv) the parameters give the probe count followed by the first five entries of the A row, encoded in column order from B = 0 through U = 5. The proof is mathematical with executable checks. No proof assistant is required or claimed.
