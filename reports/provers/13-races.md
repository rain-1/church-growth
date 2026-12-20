# 13 · Nested loops whose next clock depends on the answer

[Guide](README.md) · [Comparison code](../../races.py) · [Envelope arguments](../40-races.md) · [77 comparisons](../../results/order34/races.csv)

**Goal.** Compare two loops that both start from n and run n outer updates. Each update at x performs an inner loop, then possibly raises the result to a further power. A difference in this result can become a difference in the number of steps of the next loop. All inequalities are eventual. The comparison assumes the expression grammar verified by `validate`.

## Why the first step can be useless

Let F(y) = yʸ and let U(x) iterate F exactly x times from n. Compare

    A(x) = U(x)^n                  B(x) = U(x)^x.

At x = n the two results are identical. They exceed n. At this new common input B strictly wins by its exponent. Both operations increase in x and B(x) > A(x) for x > n, so the inequality survives all remaining steps. These are C53 and C4 in the [34-bit ledger](../../results/order34/resolutions.csv).

The solver also handles races where the inner updates differ. A single strict inequality at a common x may then be too weak. The proof needs a margin that remains valid after the trajectories separate.

## Parse the double iteration

Require one distinct inner loop in the outer body. The outer count and seed must both be n. The permitted inner counts fall into four groups, in increasing eventual order for this inventory.

| Group | Counts | Inner restrictions |
|---|---|---|
| 0 | x | Positive-height power expressions from the restricted grammar, optionally followed by one power |
| 1 | nx, x² | nʸ, xʸ or yʸ from seed n or x |
| 2 | xⁿ | Same three steps and seeds |
| 3 | nˣ, xˣ | Same three steps and seeds |

In group zero the seed may also be a power whose base and exponent are each n or x. The exponent in the update can depend on the inner state y using one further multiplication or power. The finishing exponentiation can use n or x on either side. Require positive height with respect to y. These checks are what make the following bounds uniform.

## Why the group order works

Write Tⱼ for j base-n powers from n. At the first outer step, set x = n and compare the resulting ordinary orbits by [chapter 12](12-towers.md). Distinct n-powers have at least a factor n of separation.

* For the linear clock, a round from y fits between T_y and T_(10y) eventually. Each permitted inner expression on arguments ≤ w costs at most four base-n powers from w. The seed and decoration fit in the extra allowance. A factor n in starting states therefore persists for large n.
* The first group boundary compares at most 2n+O(1) initial levels with n². At the next boundary n²+O(1) loses to nⁿ. These gaps exceed any fourth-power margin eventually. Within group 1, starting values t = T_(n²) and f = F^⟨n²⟩(n) satisfy f > t⁴. After the common first power, the self-power base gives the margin within the next two steps. If z > y⁴, even nz dominates y²+2y+2, an upper height for the smaller round. Thus the margin persists.
* For the final boundary set P = nⁿ, t = T_P and f = F^⟨P⟩(n). The essential upper estimate is f^(2n) < nᵗ. Start with T₂ > P^(2n). If z > y^(2n) and y ≥ P, then z log n > 2ny log y, so nᶻ > F(y)^(2n). Iterate in parallel. Thus even the larger starting state f cannot make the clock xⁿ catch nˣ at t. In the last group, nᶠ exceeds tᵗ since f > t⁴. Once one side has a fourth-power lead, its shorter possible clock nᶻ still beats yʸ. In group 2 a factor n already suffices.

The full [case argument](../40-races.md) treats the specific first states, fixed blocks and switches of operation. The group boundaries encode those lemmas. They are not a theorem about arbitrary monotone inner functions.

## When the first results tie

Compare counts at a common state x beyond every fixed-height expression in n. Different counts within the same group then separate by unbounded ratios. Otherwise try the following tests.

1. Move a final copy of the inner step to the seed, since g(g^⟨k⟩(s)) = g^⟨k⟩(g(s)). Normalize commutative products. Equality of the resulting descriptions proves an alias.
2. Execute seven symbolic inner steps at the large formal x. Use the height and power inequality of chapter 12 with D = x¹⁰. The permitted cost is at most 10x², whose square is eventually below D. Align the remaining finish heights and require a lead covering the Dth-power enlargement and final Dth power. This supplies a uniform inequality for the rest of the inner loop.
3. For an identical inner orbit y, compare the simple finishes using y < yⁿ < yˣ or y < nʸ < xʸ. The equal-orbit hypothesis matters here.

```python
import races

def loop(exponent):
    inner = ("iter", "x0", "n", "x1", ("^", "x1", "x1"))
    return ("iter", "n", "n", "x0", ("^", inner, exponent))

a, b = loop("n"), loop("x0")
races.validate(a)
races.validate(b)
assert races.initial(a) == races.initial(b)
assert races.tied(a, b) == (-1, "decoration")
```

The driver sorts by group, proved first-step rank, symbolic second clock and a short symbolic prefix. It then verifies adjacent comparisons, failing if the proposed order lacks a supporting argument. The 77 checked edges cover 78 expressions, including 13 reference laws. [A later correction](../69-correction.md) illustrates the danger of spending one more iteration on one side of a comparison without accounting for it.
