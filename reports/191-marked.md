# Repeated arguments and a modulus of sixty

These are 40-bit cases in the [original upper-bound ledger](../results/ordinal40.csv). The question here is whether the full β-normal form on every literal $M=C_n$, including zero, is itself a literal Church numeral. No η steps. We write $I x=x$, $K x y=x$ and $R x y=y x$. Brackets are composition powers.

**Result.** Cases 764, 767, 797, 881 and 883 are strictly numerical. Case 817 fails at seven. The proof combines the height argument of [note 170](170-blocks.md) with the work queue of [note 130](130-stages.md). We obtain a small finite proof even though the number of copies passing through the computation at seven is intractable.

## Which rows do we ask for?

In the first three rows set $X_0=M$. In the fourth set $X_0=K^2 M$.

| Case | $X_{i+1}b$ | Answer |
|---|---|---|
| 764 | $b(X_i b X_i)$ | $X_n I M$ |
| 767 | $X_i b (b X_i)$ | $X_n I M$ |
| 817 | $b(b(R X_i))$ | $X_n M M$ |
| 797 | $b X_i X_i$ | $X_n M M$ |

The other two programs are $F F M$. Set $X_0=M$, $X_{i+1}=F X_i$, $Y_0=I$, $Y_{i+1}=F Y_i$, and $q=n^2+n$.

* **881.** $F a b=a b(a(a b)a)$. By [the clock calculation](170-blocks.md), $X_1 F=X_q$ and the answer is $X_1(X_q(X_1 X_q X_1))$.
* **883.** $F a b=b I (a b(b a))$. For $n\ge2$ the prefix $M I$ gives I. Thus the answer is $F M(M F)=(M F)I(M(M F)((M F)M))=Y_n X_q$. We keep both seed families visible in the same table.

## The finite derivations behind the table

Allow I, numerals with index at least two, the constants $K M,K^2 M$ where needed, the generated blocks and their positive powers. Insert a stage for the reversal $R X_i$ between $X_i$ and $X_{i+1}$ when needed. The two constant wrappers also occupy separate stages before their tower. A stage may introduce several blocks whose parameters are all from lower stages.

Mark the argument 2, static subexpressions 0. For a right child marked 2 require a static left and give the result 2. Any other application involving the argument has mark 1. Require the body to have mark 1. Static reversals use the separate intermediate stage. For example $X_i b X_i$ has mark 1 even though $X_i b$ has mark 2. This licenses the two occurrences in case 764.

By [note 170](170-blocks.md) the marked applications have finite derivations. At maximum stage d first handle top blocks on lower operands by the earlier evaluator. Then on top operands handle operators from low to high. An application receiving a possible top argument uses a static operator from a lower stage. A mark-1 result is below d. Further copies after a positive-stage step act on lower operands. This proof includes both seed families at once. The seed wrappers simply discard arguments.

## Reading the certificate

[The prover](../strict40special.py) uses a demand-driven closure of application cells. Each cell has the tag of the operator and the operand and returns a set of possible tags. The two kinds of height indexing are independent of the modulus on numerical indices.

* Use exact heights when checking a single tower height. For unbounded heights keep 0 and 1 exact, and use 2 and 3 for all higher even and odd heights. A block tagged 2 may have a predecessor tagged 1 or 3. Other positive heights have a single predecessor class.
* Distinguish the exact input M from any other numeral with the same residue. A numeral on a numeral returns the residue of the power and loses the M mark. A numeral on a block multiplies its composition count. A numeral on I or a constant preserves it. Keep a single copy distinct from a numerical iteration. Body evaluation also knows which seed family to query.
* Each numerical index and nonsingle count is at least the minimum k used for that query. The moduli are 2, 6, 12 and 60. For all of them $v^u\bmod m$ is determined by the two residues for $u\ge2$. The prime-power factors are at most 4, 3 and 5. For a nonunit base at that prime power the exponent suffices to vanish, and the periods of units divide m. Thus adding m to the stored exponent residue is safe.
* At count residue r start with $k+((r-k)\bmod m)$ applications of the single operator. Close the outputs under another m applications. This covers all represented positive counts by induction. The work queue reschedules consumers of every growing entry until no result changes. Empty answers and resource exhaustion cannot certify a verdict.

Induction on finite concrete derivations proves inclusion in the resulting sets. In particular a cycle of tags is never used as evidence of termination. In 764 and 767 the code can try either displayed final probe, I or M, on any supported marked body. The four universal checks for 764, 767, 881 and 883 use $k=m=2$ and both parity classes. The answer sets consist entirely of numeral tags. For the diagonals q has the even tag 2. The tests on zero and one are separate direct β evaluations of the original sources.

## A rejection and a fixed point

For **817** use exact height seven, $k=7$ and $m=60$. The final set is exactly a power of $X_6$ with count congruent to 43 modulo 60. On a fresh variable f, $X_6 f=f(f(R X_5))$ has rigid head f and at least one argument. Applying further copies retains this property, since a neutral term H gives $H(H(R X_5))$. No such power can be a numeral. At three and five the exact-height checks return numerical results. These checks do not assert that seven is the first failure.

For **797** the right induction hypothesis is stronger than numericality. At heights 2 through 4, check $X_n M M$ directly by exact-height tables. For $n\ge5$, stop the calculation **at height five**. In each residue class modulo six the two answers are marked M,

$$X_5 X_5=M,\qquad X_5 M=M.$$

If $X X=X M=M$ and $Y b=b X X$, then $Y M=X^{[n]}X=M$ and $Y Y=Y X X=X X X X=M X X=M$. This proves both cells forever. The answer is exactly $M M$ for every $n\ge5$.

## Replay

Run `python3 -m unittest test_strict40special`. The archive test matches the complete BLC inputs. The tests check the residue-43 witness, exact low heights, both diagonal seeds, the paired induction and failures of the grammar. The height theorem and fixed-point induction are hand proofs supported by finite tables.
