# The danger of returning a numeral too early

[Rows 124, 126 and 128](../results/strict42-round5.csv) start at $M=C_n=\lambda f x.f^{[n]}x$ and perform n updates. Brackets mean composition powers. Put $R a b=b a$, $I x=x$, $H_a b=a(R b)$ and $J b=M(R b)$.

| Row | Update at a | Inputs returning literal Church numerals |
|---:|---|---|
| 124 | $a H_a a I$ | Every input |
| 126 | $a H_a M M$ | Zero, one and every even input |
| 128 | $a J a M$ | Zero, one and every even input |

Use full β-normalization without η. Direct checks handle zero and one. For $n\ge2$ write N for a numeral with index at least two of the input parity. The [matcher](../restart42.py) needs only input three for each rejection.

## Building the tower

From any N at height zero build levels $(R T)^{[q]}$ with T one level lower and q of the input parity, at least two. Every such Y satisfies

$$Y Y\in N,\qquad N Y Y\in N.$$

Here and below N in operand position means an arbitrary member of the class. To prove the equations, a pair of appends of T to a numeral gives $N T T$, numerical by the lower induction. At $Y Y$ the first append produces $Y T$, hence $2q-1$ appends to T in all. The first gives $T T$ and the rest pair off. To obtain $N Y Y$, start from $Y Y$ and apply Y a further $p-1$ times for $N=C_p$. At even inputs Y preserves numericality. At odd inputs two Y actions do so by pairing appends. This proves both properties from the numerical base.

At even inputs a positive level sends every numeral to a numeral. At odd inputs it sends one to an odd power of the child, losing exactly one level. A positive level has a literal one-binder normal form $\lambda b.b\,T\cdots T$. Its height is therefore a witness of nonnumericality whenever positive.

Starting at $a=C_p$, the first part $a H_a$ builds p levels from its next operand, since $H_a b=(R b)^{[p]}$. In row 128 the count per level is n instead. The last operand M removes one level at odd inputs. So does I in row 124. Indeed the first append to I gives the child, the second gives its numerical diagonal, and further appends pair off until possibly one remains. At even inputs both endings are numerical. This already settles every even restart.

## How long does the descent last?

At odd inputs let the current positive level be $a=(R T)^{[q]}$. Then $a H_a$ is numerical. The first append to $H_a$ gives $a(R T)$, which reduces by starting at $(R T)(R T)=T T$ and appending T another $q-1$ times. The remaining $q-1$ appends in $a H_a$ also pair off.

* Row 124 now has $N a I$. An odd power of a applied to I loses exactly one level by the same calculation. The first update left height $n-1$, so the next $n-1$ updates reach zero exactly. A homogeneous numerical seed and the same clock in place of n work too.
* Row 126 has $N M M$, already numerical in one step.
* For row 128, $a J$ starts at $J T=(R T)^{[n]}$ and appends T another $q-1$ times. It is an odd power of $R T$. On a the first append gives $a T$, numerical by pairing. The others pair off, and the final M keeps the answer numerical.

Thus 126 and 128 alternate between a numeral and a tower of positive height. Every odd input from three stops on the tower. In particular at three the direct evaluator can time out even though we know the outer binder count. The proof of failure also works for any odd number of updates at input three with homogeneous numerical operands as checked in the source.

## A separate three-state loop

Rows 161 and 240 use $G a=a M(R a)$. At even inputs a numeral or any positive level sends M to a numeral, so the update builds another positive level. At odd inputs, starting at N, the heights cycle

$$0\longrightarrow1\longrightarrow2\longrightarrow0.$$

The first two transitions follow because both a numeral and a height-one level send M to a numeral. At height two, $a M$ has height one. It appends a numerical child at least three times to $R a$. The first append gives that child applied to a, an odd power at height two. The next two appends descend to zero. Any remaining numerical appends are safe.

At odd inputs the same reasoning works under further applications. A numeral on the left preserves height, and a positive level on a numeral loses one. Two positive levels of height at most two applied to each other give a numeral. A height-one operator supplies at least three numerical operands. A height-two operator first supplies its height-one child, then pairs off the remaining copies. For the first call, a height-one right operand consumes that child with its numerical appends. A height-two right operand appends its own height-one child to the supplied one and pairs off the rest.

For row 240 the clock is $n^2$, which is zero or one modulo three. One final M suffices. For row 161 set $A=G^{[n]}M$. The expression is $(M(M A M))M$. Two numerical operands remove up to two levels, since applying M on the left preserves height. The checker accepts application trees over these loops, using the three possible odd residues modulo three and one even case. A power of a homogeneous index modulo three depends only on base residue and exponent parity. The even calculation declines a call with two positive operands.

## An even word of appends

Rows 210 and 399 simplify to $X_n F M$ where $F a b=b a a$, $X_0=M$, $X_{i+1}=F X_i$. The checker allows any positive even number l of appends in F. Each $X_i$ maps N to N and its diagonal is numerical. For the induction, two appends of $T=X_i$ to N give $T^{[p]}T$, numerical by the lower diagonal and numerical column. The new diagonal starts at T with $2l-1$ appends, so the same pairing works. At the final step one can even replace the operand F by a builder appending k copies, k positive and even. From T there are $k+l-2$ appends. The first gives the numerical diagonal and the remaining odd number leaves a positive power of T, which takes M to N.

Run `python3 -m unittest test_round5_42.RoundFive.test_restarts`. These results concern literal shape, with no bound on the numerical index. The earlier [odd-height argument](237-odd.md) gives the underlying pairing principle.
