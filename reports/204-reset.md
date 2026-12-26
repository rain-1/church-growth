# Six appends erase the unknown height

The [reversal proof](203-reversal.md) encounters an irregular intermediate calculation when $n\equiv8\pmod{12}$. Rather than predicting its exact result we can prove a uniform reset. We work with full β-conversion to literal Church numerals, without η. Write $M=C_n,\ R a b=b a,\ X_0=M,\ X_{i+1}=R X_i$ and put $H=n^n$.

**Lemma.** For $1\le h\le H$, appending six copies of M to $X_h$ always gives a numeral. The same holds for any larger number of copies. This supplies a shortcut for $X_1^{[q]}X_h$ since $X_1 b=b M$.

## How large is a large power?

In this proof the powers that arise on single children have count 1, n, or a **strong** count e, meaning $e\ge H$ and $e\equiv4\pmod{12}$. The latter two count classes have disjoint residues. The numerical bases are M or strong numerals. Consider a block $X_i^{[q]}$ of positive height acting on a single $X_j$, including $j=0$. One copy cancels reversals in pairs. A diagonal gives $M M$, and an unequal pair gives M on a lower single block, possibly M itself. Thus the result has count n or strong count, and every numerical result is strong.

In fact **two or more copies always give a strong count**. After the first copy, the next application appends $X_{i-1}$ to the current result. The only internal right operand in this recursion is the single child $X_{i-1}$, so this step never multiplies two counts n on a positive block. A strong numeral on a single child gives a strong power or a strong numeral. A positive block with at least n copies acting on a single child gives a strong result by the same assertion at a smaller sorted pair as in [note 203](203-reversal.md). This proves the claim by induction and covers every subsequent copy. Numerical exponentiation uses even exponents, so a new numerical index is at least $n^n$ and congruent to four. All counts used in this argument refer to the displayed representations. The [code](../reversal_table.py) reserves tag 16 for strong counts in this branch and disallows creating it by merely multiplying n by n on a positive-height block.

## A joint induction

Write $(d,e)$ for $X_d^{[e]}$ at positive height and for $C_e$ at zero. The following three auxiliary identities concern heights and strong counts. They use the actual β-calculus, with e and the resulting strong count allowed to differ.

| d | Expression | Height |
|---|---|---:|
| positive multiple of three | $X_d^{[e]} X_d$ | 0 |
| positive multiple of three | $X_d^{[e]} M$ | $d-1$ |
| two modulo three | $X_d^{[e]} M$ | 0 |

These are explicit obligations checked by `Reversals.verify`. It checks all heights below 24 and the corresponding progressions starting at 24 or 26 by the same induction as the main table. That induction can also invoke the six-append lemma when it requires a power of $X_1$ on a moving single block. We now give the converse step without assuming a circular implication.

First consider $d\equiv1\pmod3$. For **any** count $k\ge d$ with $k\ge2$,

$$ X_d^{[k]} M\quad\text{has height zero or }d-1. $$

At $d=1$ the result is numerical. Otherwise the first step yields height $d-1$ with count n. The next is application to the single block $X_{d-1}$, so height is at most $d-2$ with strong count. As long as the height j remains positive, the next state is $X_j^{[e]} X_{d-1}$. Each of its e copies appends a child of height $j-1$. Until the current height drops below j each append strictly lowers it. There are enough copies because $e\ge H\ge d$. Once below j it stays below j. Thus the outer trajectory reaches a strong numeral within d steps. One more outer step gives a strong power at $d-1$, and the first table row returns this to a strong numeral. This proves the alternative at d using only **smaller** heights.

Now start with $X_h$ and append M twice. The cases $h=1,2$ give numerals directly. Otherwise the second result is $X_{h-1}^{[n]}M$, a strong block of some height $d<h$. We need no prediction of d. Further appends on strong blocks are governed by the preceding alternative and the last two table rows. At residue one a step either finishes or gives residue zero, at positive residue zero it gives residue two, and at residue two it finishes. At most three further appends suffice. Six is a convenient conservative budget.

This proves the lemma at h using table assertions at heights **strictly below h**. At a fixed height prove the shortcut first, then use the usual sorted-pair induction for the other entries at that height. All the instantiated heights are bounded by H. The symbolic progression checks may run beyond H as arithmetic tests, but their conclusions are used only in this interval. In particular this reasoning places no restriction on the relation between n and an unbounded iteration count other than the stated lower bounds.

## Case 40.724

One last use of the alternative avoids a difficult exact value. In the progression $n=32+12t$ the height of $b M=X_{n-1}^{[n]}M$ is zero or $n-2$. In the first case $Q(b M)=M$. In the second the count is strong and the ordinary table verifies $Q((n-2,e))$ has height zero. Both possibilities give literal numerals, which is all the strict test requires. The smaller inputs eight and twenty use concrete reductions.

Run `python3 reversal_table.py` for the three auxiliary families together with the original calls. The proof does not give a closed law for which of the two heights occurs.
