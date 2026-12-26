# An exponent large enough to erase a height

[The two clocks of note 179](179-clocks.md) reduce 41-bit rank **221763933** to a self-pair of a block obtained by applying neighboring heights. The program returns a literal Church numeral on **every** Church input starting at zero. Use full β-normalization without η.

```text
01000110100000010001011101010010111010110
D x = x x
F a b = b (a b a) (a b a)
answer = D F M
```

Here F is the single-step reduct of the original abstraction. Write $M=C_n=\lambda f x.f^n x$, $X_0=M,\ X_{i+1}=F X_i$. The answer is

$$
 M B B=B^{[n]}B,\qquad B=F M F=X_{n+1}X_n.
$$

Brackets count composition powers. The [checker](../finish41b.py) verifies the two boundary inputs directly, with answer $C_n$ at both. Take $n\ge2$ in the proof.

## What to keep about a power

At height zero admit any numeral N of index at least n. At each height $1\le i\le n+1$ admit the bare operator $X_i$ and all powers $X_i^{[p]}$ with $p\ge n$. Call the latter **large**. The rule that a numeral repeats an argument preserves this language, producing a numeral or a large power.

Positive-height application strictly lowers the maximum of the two heights by [the marked body lemma](170-blocks.md). Indeed the subexpression $a b a$ ends with a lower operand and so has mark 1. Both its uses in $b(a b a)(a b a)$ pass the test. This alone does not determine the final depth.

Here is the useful extra information. After applying a bare $X_i$ to a block b, the result is numerical or large. Every $X_i$ takes numerals to numerals. For positive heights i of the operator and j of b the following rules hold.

| i | j | Possible outcome | Additional guarantee |
|---|---|---|---|
| even | even | N or positive even height | N if $j\le i$ |
| even | odd | odd height | $i-1$ if $\lvert j-i\rvert=1$ |
| odd | even | N or $i-1$ | $i-1$ if $j=i-1$, or if $j<i$ and b is large |
| odd | odd | N or positive even height | N if $j\ge i-2$ |

Every parity in the table refers to **height**. There is no parity assumption on n or on the exponents.

**Consequence.** A large even-height power on any positive even height always gives N. While the right height exceeds the left, each nonnumerical step drops it by at least two by parity and strict descent. Once it is at most the left height, the next step reaches N. There are at most $\lfloor(n+1)/2\rfloor$ positive even heights in all. The available n steps suffice. Also, a positive odd-height power on an even argument gives N or even height, by applying the third row repeatedly. Such a power on an odd argument does so too by first using the fourth row. An even-height power on an odd operand always gives odd height.

## Proof of the table

Induct on the maximum available height H. First handle the top operator on every lower operand. Repetition there remains on lower operands. Next handle a right operand of height H, in order of increasing positive left height i through H. At each cell use the identities

$$
 d=X_{i-1},\qquad z=d b,\qquad u=z d,\qquad X_i b=b u u.
$$

For $i>1$ and b of positive height, z is already known by the induction order. All of z, d, u are below H. Thus $b u$ uses only earlier cells, including the first part of this height when b is at the top. The final application is among lower blocks. This justifies using the consequence about large powers at the earlier cells, and avoids assuming the table on the very pair being proved.

At $i=1$ one has $X_1 b=b(b^{[n]}M)(b^{[n]}M)$. On numerical inputs this is numerical. On any positive b it is also numerical, since b on numerical inputs preserves numericality by the first part of its height. At height one itself check numerical operands first.

For numerical b and $i>1$ we have numerical z, hence u is a large power of d. Then $b u u$ is numerical. Indeed the table at height $i-1$ gives $d u$ numerical by the same-height rule, whether this height is even or odd. Any further copies of d preserve numericality.

**Even i, odd j.** Here d is odd. The result z is numerical or even. Thus u is odd, by arithmetic or the even-on-odd rule. Now $b u$ is numerical or even, so $b u u$ is odd again. If j is adjacent to i, z is numerical by the odd-on-odd rule and u has height $i-1$. Then $b u$ is numerical by that rule again, since $i-1\ge j-2$. The result has height $i-1$.

**Even i, even j.** Again u is odd, while $b u$ is odd. Hence the final result is numerical or even. If $j\le i$, z is either numerical or a large power at $i-2$ by the third row. In the first case u has height $i-1$. In the second, the first application of $X_{i-2}$ to d gives height $i-3$ by the adjacent rule. Further copies keep that height by the same rule. Thus u has height at least $i-3$. The odd height of $b u$ is at most $i-1$ by descent. Applying the odd-on-odd rule to the last pair gives N.

**Odd i above one, even j.** Now d has even height. If z is positive it is a large even power, and $u=z d$ is numerical by the consequence above. That gives a numeral at the end. Otherwise u is a large power at $i-1$. The intermediate $b u$ is numerical or a large even power. Applied to u, the first preserves its height and the second gives N. When $j\le i-1$ we know z is numerical. If $j=i-1$ then $b u$ is numerical by the same-height rule. If b is large it is numerical by the large-power consequence. In either case the result has height $i-1$.

**Odd i above one, odd j.** The height of z is odd, and u is numerical or a large even power. If u is numerical we are done. Otherwise $b u$ is numerical or even, giving even height or N at the end. Suppose $j\ge i-2$. The height of z is at most j, since it is odd and strictly below $\max(i-1,j)$. By the odd-on-even rule the first copy in $z d$ gives N or a height one less than the height of z. Every further copy has the same restriction. Thus u, if positive, is large and below j. The first copy of $X_j$ on u therefore returns height $j-1$ by the third row, and further copies preserve this adjacent height. The large even power $b u$ sends u to N, as required.

In each case a positive result has a large exponent. At a numerical left operand this follows by multiplication or by creating a new power of at least n copies. Every other invocation producing a block used a previously proved cell with the same guarantee. This completes the simultaneous induction.

## Reading the answer

Regardless of the parity of n, the adjacent row gives B as a large power of $X_n$. Now $X_n B$ gives N by the same-height rule, and further copies preserve numericality. Hence $B^{[n]}B$ is a numeral. The proof uses the input twice, as the source of the available exponents and as a cap on the number of heights. It does not assert an identical table for arbitrary heights and tiny powers.

```sh
python3 -m unittest test_finish41b.Finishing.test_table
```

This checks syntax, rank and the two boundary reductions. The infinite table and its use for all larger inputs are mathematical arguments.
