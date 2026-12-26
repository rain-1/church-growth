# A counterexample to row 38 would need 87 different distances

In [the 42-bit program](239-feedback.md) `000100010110110100000010110110010111010110`, write $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, $X_{h+1}b=(b X_h)((X_h b)X_h)$. Row 38 computes $(X_n M)((M X_n)M)$. Use full β-normalization up to α-renaming, without η. Write $R(a,b)$ when **both** $X_{2a}X_{2b}$ and $X_{2b}X_{2a}$ give literal Church numerals.

## The necessary condition

If the answer on input n is nonnumerical, then **for every** $g=3,6,9,\ldots,261$ there exists an i with

$$
400\le i,\qquad 2i+2\le n,\qquad i\bmod 3\in\{0,2\},\qquad \neg R(i-g,i).
$$

The 87 witnesses can have different upper indices. Their pairs must be distinct because their distances differ. In actual heights the distances run from 6 to 522 in steps of six. The conclusion also holds for a failure of the precise one-step neighbour law through $2i+2\le n$.

The point is that we can choose which distance to investigate. A proof that even **one** of these distances never fails in the stated range would settle the program. Finding one failed comparison would leave 86 other routes.

## Proof by a family of generated inductions

Fix one gap g and assume no such failure there. Use [the symbolic rules and induction order](246-stabilize.md) with that boundary. The invariant for every smaller gap d from 1 to $g-1$ is

$$
R(i-d,i)\quad\Longleftrightarrow\quad
\{(i-d)\bmod 3,i\bmod 3\}\ne\{0,2\}.
$$

At the boundary itself, both indices have the same residue. We only assume the two specified positive cases. Inside the boundary we must **derive** both positive and negative signs.

* For the base, the [reduced evaluator](../band42.py) checks the neighbour law through $i=399$ for both count parities, and checks the invariant for all $100\le a<b<400$ with $b-a\le261$. Each check applies whenever n is at least the maximum height used in the corresponding entry. Thus short inputs only need their own initial segment.
* At $i\ge400$ use the already established neighbour law at smaller indices to obtain the column, predecessor and diagonal laws through $2i+1$ by [note 241](241-neighbours.md). Derive the new comparisons from gap $g-1$ down to one. Within a row the prover can read only already proved inner gaps, the two licensed boundary cases and reflexive comparisons. It splits all other unknowns and requires success in every branch. Then derive the neighbour law for this i.
* The [generator](../stabilize42.py) checks that the smallest queried index is at least $i-300\ge100$, that no larger upper index or greater distance is needed, and that each trajectory including every auxiliary power stabilizes after one step. At a smaller upper index below 400, even a boundary comparison is covered by the finite base. No query above the height bound is assumed.

There were $3g+2$ successful leaves at each g, 34,626 altogether. This is a finite collection of symbolic inductions, each covering arbitrarily large i. Any one intact boundary would give the neighbour law, hence strictness by note 241. Taking the contrapositive separately for each g proves the claim. The generated arguments use handwritten proof rules and finite replay, without proof-assistant verification.

## Why stop at 261?

At **264** the proposed positive boundary already fails. Take $i=401$ and $i-g=137$. The residues are both two. Here are the output heights using the block calculation.

| Seed n | $X_{274} X_{802}$ | $X_{802} X_{274}$ |
|---|---:|---:|
| Even, $n\ge804$ | 0 | 0 |
| Odd, $n\ge805$ | 268 | 796 |

Positive blocks have one outer binder in normal form by [note 239](239-feedback.md). This gives two genuine nonnumerical outputs for every odd seed in range. Both **operators are single copies**. The parity dependence comes from counts generated during their application. At input 805 the original program still gives a numeral. The failure is in a stronger auxiliary assertion.

Reproduce the 87 inductions, finite base and counterexample with `python3 -m unittest test_barriers42`. For a second implementation of the last table, run

```sh
g++ -std=c++17 -O3 feedback_table.cpp -o /tmp/feedback-table
/tmp/feedback-table 804 --dump | awk '$3==0 && $5==0 && (($2==274 && $4==802) || ($2==802 && $4==274))'
```

The six columns are seed parity, left height and flag, right height and flag, output height. The general strictness and neighbour questions remain open.

## Pushing all 87 witnesses past the finite scan

**We can strengthen $400\le i$ to $23329\le i$ for every witness above.** Run the [compact finite induction](242-table.md) with the added graph and image checks.

```sh
/tmp/feedback-table 46656
```

| Seed parity | Longest transient step at detection | Two-cycle detections | Unresolved | Stored pairs | Exceptions with both heights at least 160 | Closest gap | Two-height checks |
|---|---:|---:|---:|---:|---:|---:|---:|
| Even | 10,753 | 17 | 0 | 6,270,671 | 0 | — | 544,218,702 |
| Odd | 244 | 178 | 0 | 11,031,759 | 652,546 | 523 | 544,218,702 |

For $400\le i\le23328$ and $g\le261$ the smaller height $2(i-g)$ is at least 278, and the difference $2g$ is at most 522. Thus **every** pair we need agreed exactly with the codec in both directions. This follows from the minimum gap of any disagreement, computed by checking each layer before discarding cells. For $g$ a multiple of three the two heights have the same residue modulo six. At the single flags and residue $2r$, the codec uses the value at $(120+2r,150+2r)$. These training cells are zero for $r=0,2$ under both seed parities, as checked in [the regression test](../test_barriers42.py). The same residue pair occurs in reverse order. Thus all required boundary comparisons in this range succeed. The argument only uses cells with $2i+2\le n$.

The image checks also confirm [the alternative two-height criterion](243-algebra.md) for all $14\le i\le23327$, $0\le j\le i$, and both multiplicity flags. In total 1,088,437,404 long-power answers were tested against the two allowed heights.

Independently the numerical column and both diagonal checks passed at every height. Thus **row 38 gives a numeral on every input through 46,656**. By [the transfer proof and source audit](242-table.md), the same input bound holds for 43-bit rows 392, 789 and 912. For row 762 the height is $n^n$ on positive inputs, so the bound now reaches six since $6^6=46656$. These are finite conclusions. The 42-bit strict census still has 94 open programs.
