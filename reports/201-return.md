# A numerical interlude between two nonnumerical towers

The 41-bit program at rank **168241529** fails at input two. Use full β-normalization, no η, and require a literal $C_k=\lambda f x.f^k x$ as output.

```text
00010001011011001101000000101110100110110
λm.(λb.b m (b b)) (λa c.a c (c a))
```

Write $M=C_2$, $T a b=a b(b a)$ and $U=T T$. Brackets count composition powers. Since $T M b=b^{[3]}M$, the answer is $U^{[3]} M$. For any positive numeral $N=C_s$,

$$
 U N=N(N T)((N T)N)=T^{[s^2+s]}N.
$$

The first step therefore gives $Y_6$ where $Y_0=M,\ Y_{i+1}=T Y_i$. The crucial fact is that the **second** step gives a numeral again. No evaluation of its actual index is needed.

## A finite block calculation

Let $A_i=Y_i T$. We have $A_1=(M T)Y_1=Y_3$, and $A_{i+1}=A_i Y_{i+1}$. Each $Y_i$ can be applied by its body, reducing applications of positive powers to finite iteration. A numeral on a numeral is exponentiation and a numeral on a power multiplies the count. The following trace stores a pair (height, count), where the count at height zero is the numeral index. Keep counts below 16 exact, otherwise store 16 plus the residue modulo 16.

| Value | Height | Encoded count |
|---|---:|---:|
| $A_1$ | 3 | 1 |
| $A_2$ | 0 | 16 |
| $A_3$ | 3 | 16 |
| $A_4$ | 0 | 16 |
| $A_5$ | 5 | 16 |
| $A_6$ | 0 | 16 |
| $U Y_6=(Y_6 A_6)(A_6 Y_6)$ | 0 | 16 |

The [finite evaluator](../finish41b.py) justifies any skipped iterations by a repeated abstract state, with entry by 16 and period dividing 16. The proof of this test is as in [note 190](190-clocks.md). All indices at height zero are even, so a large exponent gives residue zero. With a small exact exponent compute on the represented base. The code only returns a trace after successfully checking the entire finite derivation. The count 16 at the final row says only that the index is a positive multiple of 16.

## Why the last call fails

Write the second value as $C_s$. The last call gives $T^{[s^2+s]} C_s$. For any numeral $C_s$ of positive index the first application of T gives the abstraction $\lambda b.b^{[s+1]}C_s$, with b at the head of its body. If A has this one-binder head shape, $T A=\lambda b.A b(b A)$ keeps that head with an extra operand. By induction the result has a single binder with variable head and at least one argument. This excludes every Church numeral by confluence. In fact each level normalizes, since expanding the preceding form at a fresh variable only renames that variable and appends the normalizable payload $b A$.

```sh
python3 -m unittest test_finish41b.Finishing.test_table test_finish41b.Finishing.test_block
```

These checks establish the source and the middle trace. The proof avoids making a domain classification at other inputs.
