# Finite colours for arbitrarily tall application towers

The 41-bit rank **221780940**, `01000110100000010001100110011011100111010`, produces a literal Church numeral on **every** Church input. Use full β-normalization without η. Write $M=C_n$, $D a=a\,a$, and $g^{[r]}x$ for $r$ applications of $g$ to $x$.

This solves a question left by [the clock bound](179-clocks.md). There we bounded the output **if** numerical. An exact quotient of the height calculation now decides the shape.

## The diagonal

The program is $D F$ with $F a b=(a\,b)^{[r]}a$ at $r=3$ after one internal contraction. For any fixed $r\ge1$ put $X_0=M$, $X_{h+1}=F X_h$, $L=rn$, $A=X_1$. Then

$$
A b=b^{[L]}M,\qquad
D F M=A^{[r]} F=A^{[r-1]}X_L.
$$

At zero $A$ returns $C_0$ on every argument. Below take $n>0$ and $L\ge2$.

## What the colours remember

Height zero means a Church numeral whose index is at least $n$ and has the parity of $n$. We can use **any** of these numerals as the base of a tower. Height $i>0$ means $X_i^{[p]}$ for one such tower with $p=1$ or $p\ge n$ of parity $n$. Call the block strong if it is numerical at height zero or has the latter multiplicity. For $p=1$ a bare $X_i$ is enough. All $X_i$ reduce to abstractions so writing an explicit composition binder causes no η issue.

Colour a height by keeping a finite prefix, then repeating a cycle forever. For even $L$ use prefix length 3, period 4. For odd $L$ use prefix length 7, period 2. Thus colour 0 is exactly formal height zero and colour 1 is exactly height one. No uniqueness of a term's possible representations is assumed.

Here are two proposed application matrices. The row is the colour of the height of a **single** $X_i$. The column is the colour of the argument, which may be a power. The digit gives the colour of a strong result.

```text
even L        odd L
0123456       012345678
0010301       001032107
1101010       110101010
0020202       002020202
3313131       331313131
2202020       220202020
1151515       115151515
              000000000
              777777777
```

The candidate periods came from small-height calculations. The proof checks a finite system of equations, independent of how the candidates were found.

## Verifying the matrices

Write $c$ for the colouring and $T_i$ for row $i$ as a function. Row zero must be the identity. Applying a numeral of index $q$ to another numeral of index $s$ gives index $s^q$. Applying it to a positive-height power multiplies the multiplicity by $q$. Both results are strong.

For a successor, let $d=T_{c(h)}(c(j))$ be the predicted colour of $v=X_h b$, where $b$ has height $j$. We need to compute
$$X_{h+1}b=v^{[r]}X_h.$$

If $v$ is numerical, its repeated action preserves the colour. Otherwise it is a power with strong multiplicity $p$ and we must iterate row $d$ exactly $rp$ times starting at $c(h)$. The count is at least $L$ and has its parity. For every row-column pair the checker computes $z=T_d^{[2+(L\bmod 2)]}(c(h))$ and requires

$$
T_d(T_d(z))=z,\qquad z=T_{c(h+1)}(c(j)).
$$

This covers the whole count range, including the numerical case where $T_0$ is identity. Successor on colours is well-defined, so finitely many equations suffice.

For soundness the equations need a well-founded induction. As in [note 170](170-blocks.md), induct on the maximum available height $H$. Prove together that the operation stays within the maximum, drops below it when the operator has positive height, produces a strong block, and agrees with the table.

1. For a height $H>0$ operator on a lower argument, all operations in the successor equation involve only lower blocks. This gives the claim and handles all subsequent copies on lower blocks.
2. On arguments of height $H$, proceed in increasing operator height. Height zero was handled above. For $X_{h+1}$ compute $X_h b$ using the earlier operator height. Its action on $X_h$ and the remaining repetitions have a lower argument, already covered by step 1 and induction. The last application returns a strong block below $H$.

This proof works unchanged for distinct allowed bases in the same calculation.

## Reading the result

Start at $c(L)$ and apply $r-1$ updates $a\mapsto T_a^{[L p]}(0)$, using $p=1$ for a bare tower, or the current multiplicity. A numerical operator preserves colour 0. Otherwise $Lp$ has the parity of $L$ and is at least $L$. The same two-step orbit check applies, this time starting at 0. At $r=3$ the terminal colour is always zero. For a fixed $r\ge2$, inputs 1 through 10 cover the prefix and every possible residue, because $n\mapsto n+4$ preserves parity and the starting colour once $rn\ge7$.

The reader can also refute numericality at colour 1. A height-one block is a positive composition power of $b\mapsto b^{[q r]}C_q$. On a fresh variable its head is that variable with arguments. This remains true under further copies, so there is only one leading binder. At $r=2$ this happens on input 1. At $r=n=1$ direct reduction gives $\lambda b.b\,C_1$.

The rule stays silent on terminal colours above 1. A high formal height alone does not determine the number of binders. Replay `python3 -m unittest -v test_finish41` for the original source, the family through $r=12$, and corrupted-table rejection. The implementation is [finish41.py](../finish41.py).
