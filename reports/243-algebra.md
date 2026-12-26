# Row 38 via a symmetric numericality test

The tower of [note 241](241-neighbours.md) hides a symmetric relation. We can replace the neighbour conjecture by two families of tests on **unpowered even levels**. One asks whether two consecutive even levels return numerals on one another. The other only tests one residue class three even levels apart. No orbit of growing powers appears in either test.

This is a sufficient condition with a proof. Its two hypotheses remain conjectural for unbounded heights.

## Claim and notation

Use full β-normalization up to α-renaming, without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, $X_{h+1}b=(b X_h)((X_h b)X_h)$. Brackets denote composition powers. Row 38 of the [42-bit frontier](../results/42/frontier.csv), `000100010110110100000010110110010111010110`, gives $(X_n M)((M X_n)M)$.

Assume $n\ge H\ge 2$. Put

$$B_i=X_{2i},\qquad A_i=X_{2i+1}.$$

Call $R(i,j)$ true when **both** $B_i B_j$ and $B_j B_i$ give literal Church numerals. Consider the following two tests for all i with $2i+2\le H$.

1. For $i\ge2$, $R(i-1,i)$ holds exactly when $3\nmid i$.
2. For $i\ge6$ divisible by three, $R(i-4,i-1)$ holds.

**Theorem.** Under these hypotheses, starting with $A_i$ and applying $B_i$ any positive number of times, the result always has height

$$
\begin{cases}
2i-1 & 3\nmid i,\\
2i-5 & 3\mid i
\end{cases}
\qquad (i\ge1,\ 2i+2\le H).
$$

Together with [note 241](241-neighbours.md) this proves the numerical column up to H. Thus for $H=n$ the two tests suffice for row 38 to be numerical on input n. Zero and one were checked directly in [note 239](239-feedback.md).

## What information is available at each stage?

Work in the block calculus of [note 239](239-feedback.md). N denotes any numerical block. An unqualified power of $A_j$ or $B_j$ below has count one or a long count, which means at least n and of the parity of n. A long power of an even positive level sends every even-height operand to a numeral once that level's numerical column is established.

Induct on i. Having proved the stabilization formula for all smaller indices, we can invoke the simultaneous induction in note 241 **through height $2i+1$**. Its only neighbour requirements concern indices at most $i-1$. In particular at the levels used in this step the following three properties are available.

* $X_h$ sends a numeral to a numeral.
* $X_h$ sends every power of $X_{h-1}$ to a power of $X_{h-1}$.
* $X_h$ sends every power of itself to a numeral.

The last property also works with a powered operator by the first. The finite base $1\le i\le5$ is part of the checked table of [note 242](242-table.md). The first and subsequent heights there are $1,3,1,7,9$ respectively. Thus below take $i\ge6$. All indices in the identities we need are positive.

## Three rules for reading a pair

**Even operand.** $A_j^{[p]} B_t$ gives a power of $B_j$ if $R(j,t)$ holds and a numeral otherwise. Indeed

$$A_j B_t=(B_t B_j)((B_j B_t)B_j).$$

If both inner products are numerical this gives a power of $B_j$. If either is positive in height, it is a long even power by parity and the count law. If the left factor is positive the whole call finishes numerically. If only $B_j B_t$ is positive, it sends $B_j$ to a numeral. The first result is therefore as claimed. Further copies preserve its height by the numerical and predecessor properties.

**Matching pair.** If $R(j,t)$ holds, $A_j^{[p]} A_t^{[q]}$ is numerical. For the first copy expand

$$A_j(A_t^{[q]})=(A_t^{[q]} B_j)((B_j A_t^{[q]})B_j).$$

The first factor is a long power of $B_t$ by the even-operand rule. The right operand has even height by parity. This finishes the first copy, and subsequent copies preserve numericality. In particular

$$R(j-1,t)\quad\Longrightarrow\quad B_j(A_t^{[q]})\text{ is a power of }A_{j-1}.$$

To see this, expand $B_j$ with child $A_{j-1}$. Both $A_t^{[q]} A_{j-1}$ and $A_{j-1} A_t^{[q]}$ are numerical.

**Mismatching pair.** Suppose $R(j,t)$ fails and $R(j-1,t)$ holds. In the same expansion of $A_j(A_t^{[q]})$ the left factor is now numerical and $B_j A_t^{[q]}$ is a power of $A_{j-1}$. By the even-operand rule the answer is a power of $B_{j-1}$ when $R(j-1,j)$ holds, and numerical otherwise. If numerical, it stays numerical under additional copies of $A_j$.

## Two missing comparisons forced by just one failure

When $3\nmid i$, the first test and the matching rule immediately give $B_i A_i$ of height $2i-1$. Further applications preserve it by the predecessor property.

Now let $3\mid i$. The most useful consequence of the first test is

$$R(i-2,i)\qquad\text{and}\qquad \neg R(i-1,i-3).$$

To prove this, first expand

$$B_i B_{i-1}=(B_{i-1} A_{i-1})((A_{i-1} B_{i-1})A_{i-1}).$$

The predecessor property makes $A_{i-1} B_{i-1}$ a power of $B_{i-1}$. Thus the left factor and the argument have equal height by the already proved stabilization at $i-1$. Their application is numerical by the diagonal property.

Since $R(i-1,i)$ fails, the **other order must fail**. It is

$$B_{i-1} B_i=(B_i A_{i-2})((A_{i-2} B_i)A_{i-2}).$$

The left factor is a power of $A_{i-1}$ because $R(i-1,i-2)$ holds. If $R(i-2,i)$ failed the argument would be a power of $A_{i-2}$ and the matching rule would finish the call numerically. Thus $R(i-2,i)$ holds. The argument is consequently a power of $A_{i-3}$ by stabilization at $i-2$. If $R(i-1,i-3)$ held the matching rule would again finish the call numerically. Both asserted comparisons follow.

## One calculation for the start and the return

Take $t=i$ or $t=i-3$. In either case

* $R(i-1,t)$ fails and $R(i-2,t)$ holds by the previous comparisons and the first test.
* $R(t-1,i-1)$ holds by reflexivity when $t=i$, and by the second test when $t=i-3$.
* $R(t-1,t)$ fails because t is divisible by three.

Use the mismatch rule in both orders. Since $R(i-2,i-1)$ holds, $A_{i-1} A_t^{[q]}$ is a power of $B_{i-2}$. Conversely $A_t^{[q]} A_{i-1}$ is numerical. Hence

$$B_i(A_t^{[q]})=(A_t^{[q]} A_{i-1})((A_{i-1} A_t^{[q]}) A_{i-1})$$

has the height of a positive iteration of $B_{i-2}$ on $A_{i-1}$. By the induction hypothesis this is $2i-5$, the height of $A_{i-3}$. Taking $t=i$ proves the initial step. Taking $t=i-3$ proves preservation for every later step. This completes the induction.

## An alternative sufficient condition allowing a changing height

There is a second route to strictness. It dispenses with the two tests and does not assume stabilization. Supply the finite base through $i=13$ from [note 242](242-table.md). At each $i\ge14$ suppose that **every long power of $B_i$ sends every power of $A_j$ with $0\le j\le i$ to a power of either $A_{i-1}$ or $A_{i-3}$**. It suffices to check a single $A_i$ and long powers of the lower odd levels.

Use the induction of [note 241](241-neighbours.md). The only place it needs a new hypothesis is to show $A_i W$ numerical with $W=B_i^{[q]} A_i$ for long q. Both W and $B_i W=B_i^{[q]}(B_i A_i)$ have one of the proposed heights. Indeed $B_i A_i$ is an odd long block of strictly lower height by the basic application laws. If the two heights coincide, the proof in that note already applies. Otherwise W must be at the lower height, because predecessor height is absorbing.

If $R(i-1,i)$ held, the matching rule would already put $B_i A_i$ at predecessor height, contradicting the different heights. Thus $R(i-1,i)$ fails. Now $B_i W$ is a power of $A_{i-1}$, so $(B_i W)B_i$ is numerical by the even-operand rule. In

$$A_i W=(W B_i)((B_i W) B_i)$$

the left factor has even height and long count. Whether numerical or a positive even power, it acts numerically on a numerical argument. Thus the induction still goes through. The argument does not assume a transition depends only on height, or that q and $q+1$ have the same count tag.

More generally, any one extra height alongside the predecessor suffices. That extra height may even depend on q, since both applications under comparison have the same q. The specific two-height hypothesis is an experimental conjecture. The lower cutoff matters. At $i=12$ an orbit can alternate between $A_0$ and $A_1$ powers instead.

## Finite check

Run this from the repository root to reproduce the five base cases and check the two conjectural tests through half-index 120 under both count parities. The calculation does not assume the tests.

```sh
python3 - <<'PY'
from feedback42 import transitions

for bit in (0, 1):
    act = transitions(bit)
    def R(i, j):
        return act(2*i, False, 2*j, False) == act(2*j, False, 2*i, False) == (0,)
    for i, h in enumerate([1, 3, 1, 7, 9], 1):
        assert act(2*i, False, 2*i+1, False) == (h,)
        assert act(2*i, False, h, True) == (h,)
    for i in range(2, 121):
        assert R(i-1, i) == (i % 3 != 0)
    for i in range(6, 121, 3):
        assert R(i-4, i-1)
    for i in range(14, 121):
        for j in range(i+1):
            for q in (False, True):
                assert set(act(2*i, True, 2*j+1, q)) <= {2*i-1, 2*i-5}
    act.cache_clear()
print("ok")
PY
```

The index 1 needs separate treatment because $B_0=M$ is itself numerical and $M B_1$ is positive in height. The proof does not give a decision when the two tests are unavailable.
