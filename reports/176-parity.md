# An alternating tower rejects rank 170847530

With full β-normalization and no η, the 41-bit program

```text
00010001011010011001101000000101101110110
λm.(λb.b b (b (b b))) (λa c.c m a)
```

fails to return a literal Church numeral at **two**. The orbit might look numerical after some of its steps. An intermediate height is already 65,536. We can do the whole calculation on paper using parity.

## A parity theorem for an infinite family

Let M be any positive even Church numeral $C_m$, with $m\ge2$. Define $T\,a\,c=c\,M\,a$, $Y_0=M$, $Y_{h+1}=T Y_h$, and $q=m^m$. Use N for any positive even Church numeral. Write $Y_h^{[r]}$ for a composition power. Indices of N and positive even multiplicities can change at every occurrence. The following two laws hold.

* At **odd** height h, an even positive number of applications of $Y_h$ to N returns another N.
* At **even** positive height h, any positive number of applications of $Y_h$ to N returns an even positive power of $Y_{h-1}$.

Composition powers of M are numerals of index $m^r$. In general $Y_h C_u=Y_{h-1}^{[m^u]}$ at positive height. At height one this proves the odd assertion immediately.

Proceed by height. For even h the first application gives an even power of $Y_{h-1}$. On an argument $V=Y_{h-1}^{[r]}$ of this form, $Y_h V=(V M)Y_{h-1}=N Y_{h-1}$ by the preceding odd assertion. Hence the class is stable.

For odd h prove the extra simultaneous claim that $Y_h^{[2]}Y_{h+1}$ is numerical. At one, $Y_1Y_2=Y_1^{[q]}M$ is numerical and $Y_1$ preserves numerals. For odd $h>1$, let V be $Y_{h-1}$ or any of its positive powers. By the even assertion, $V M$ is an even power of $Y_{h-2}$. Consequently

$$Y_h V=(V M)Y_{h-1}=N$$

by the extra claim two heights lower followed by its odd assertion. Thus $Y_h$ alternates between N and powers of $Y_{h-1}$, proving the odd assertion. Finally $Y_h Y_{h+1}=Y_h^{[q]}Y_{h-1}$ is one of those powers since q is even. One more application gives N as required. This completes the joint induction.

## The failing call

Put $B=T T$. The answer on M is $B(T B)=(T B)M T=B^{[q]}T$. At $m=2$, $q=4$. The four applications can be read separately.

1. $B T=T M T=M M M=C_{16}$.
2. $B C_{16}=T^{[k]}$ with $k=2^{16}$.
3. $B(T^{[k]})=Y_k T=Y_1 Y_{k-1}=Y_{k-2}^{[4]}M$. Since $k-2$ is even this is $Y_{k-3}^{[r]}$ with r positive even.
4. Applying B gives $(Y_{k-3}^{[r]}M)T=N T=T^{[s]}$ with positive s, by the odd assertion.

The β-normal form of $T^{[s]}$ has shape $\lambda a c.c\, M\,(T^{[s-1]} a)$ after normalizing the final argument. This is a finite expansion with the inner binder c in head position and two arguments. It cannot be the zero numeral or any positive numeral. Thus the counterexample has a normal form of the wrong shape, independently of any timeout.

The same argument rejects $B^{[4]}T$ for every even M with $m\ge2$ if four is fixed as the outer count. At other inputs the displayed source has a variable count, and this result need not describe them.

## Check

The source can be checked against [the 41-bit archive](../results/41/frontier.csv) without evaluating its output.

```python
from blocks_bound import named
from blc import encode
from ranges import rank
source = named(r"\m.(\b.b b (b (b b))) (\a\c.c m a)")
assert encode(source) == "00010001011010011001101000000101101110110"
assert rank(encode(source)) == 170847530
```

The induction above is a mathematical argument. No prior archive byte is changed.
