# A huge numeral can be a new stack height

Six [40-bit conditional cases](../results/ordinal40.csv) fail the strict Church test. Four fail at input three and two fail at five. This is a statement about one explicit counterexample each, without a claim about the least failure. The exhibited calls have full β-normal forms with one binder and a variable head, whereas every literal Church numeral has two binders. We use no η rule.

Write $M=C_n=\lambda f x.f^n x$, $Z=C_0$, $R x y=y x$. Brackets denote composition powers. In the following table start at the seed, apply the update t times and substitute the final A in the last column.

| Case | Seed | Update on A | t | Answer | Witness |
|---|---|---|---|---|---|
| 298 | Z | $A R M$ | $n^2$ | A | 3 |
| 300 | Z | $A R M$ | $n^n$ | A | 3 |
| 440 | M | $A(A R A) M$ | n | A | 3 |
| 453 | M | $A R A M$ | $n^2$ | A | 3 |
| 502 | M | $A R M$ | n | $A^{[n]}M$ | 5 |
| 862 | M | $A R M$ | n | $A M M$ | 5 |

## The odd-power calculation

Let N range over odd numerals of index at least three. Keep a fixed such seed $C_k$ and put $B_j=R^{[j]}C_k$. For $h\ge1$ a height-h block is $B_h^{[q]}$ with odd $q\ge3$. At height zero use an odd numeral. Every positive-height block has one binder at the head followed by a variable with arguments. This follows by composing appends, as in [note 51](51-depth.md).

For odd $q\ge1$, the expression $B_h^{[q]}N$ has height $h-1$. Pair the first $q-1$ steps using [the odd-pair lemma](188-columns.md) and then use $B_h C_p=C_p B_{h-1}$. In particular $B_1$ preserves numerals. Also $B_h B_h=C_k C_k$ by cancelling reversals in pairs. Consequently, for $A=B_h^{[q]}$ with odd $q\ge3$,

$$ A R=B_h^{[q-2]}(C_k C_k). $$

Indeed $B_h R=R B_{h-1}=B_h$ and the next step gives the self-pair. Thus $A R$ has height $h-1$, and $A R M$ has height $h-2$ at $h\ge2$.

## Four restarts with a fixed seed

Use $B_j=R^{[j]}M$ here. Under $A\mapsto A R M$ any numeral $C_m$ produces $B_m$, and the next step gives $B_{m-1}^{[n]}$. This is where erasing all numerical indices would lose essential information.

At input three, starting at Z, the first four values are

$$ M,\quad B_3,\quad B_2^{[3]},\quad B_1^{[27]} M=C_k. $$

The last value has odd $k\ge3^{27}$ by just the first two appends to M. Step five gives $B_k$, step six gives a block of height $k-1$, and every subsequent update drops the height by two while at least two levels remain. In particular every step from five through 59 has positive height. This proves both 298 and 300. The [automatic rule](../strict39.py) accepts any product of numeral-tree clocks giving an iteration count in that interval at three.

At input five, starting at M, the heights after the first four steps are $5,4,2,0$. The fourth result is an odd $C_k$ of index at least three. Thus the fifth gives $B_k$. In 502 the extra action $B_k^{[5]}M$ has height $k-1$. In 862 the two extra applications give height $k-2$. Both are positive.

## A small cancellation common to 440 and 453

Set $M=C_3$ and $B_j=R^{[j]}M$ for the first two steps. The first state of 440 is $B_3^{[3]}M$, a block of height two. The first state of 453 is $B_3 M$, also a block of height two. For either such $A=B_2^{[q]}$, $A R$ is $B_1^{[p]}$ with odd $p\ge3$. The first $B_1$ applied to A gives $A M$, a power of $B_1$. The second therefore yields an odd numeral, and all later copies preserve numericality. Hence $A R A$ is an odd numeral.

In 440 the second state $A(A R A) M$ is now a power of $B_1$ applied to M and so gives an odd $C_k$. Its third state is

$$ C_k(C_k R C_k)M=(R^{[k]}C_k)^{[k]} M. $$

With the **new** seed $C_k$, this has positive height $k-1$. This proves 440.

In 453 the second state is $(A R A)M=C_k$, with odd $k\ge27$. The third state is $C_k R C_k M=B_{k-1}^{[3]}$, now with $B_j=R^{[j]}C_k$. We need six more updates.

## A drop by three

Let $4\le h\le k$ and $A=B_h^{[q]}$ with odd $q\ge3$. We claim $A R A M$ has height $h-3$.

First calculate $B_h^{[q]} B_{h-2}$. The first copy yields $B_2 C_k=B_1^{[k]}$ by cancelling $h-2$ reversals. The second gives $B_1^{[k]} B_{h-1}$, appending $C_k$ exactly k times. Each appendix drops at least one positive level by the ordinary depth lemma. There are enough to reach an odd numeral, after which each further append preserves that property. More explicitly, on the initial single reversal or any odd power of a reversal the odd-power calculation above gives exactly the next lower height.

The third copy now yields $B_{h-1}^{[s]}$ with odd $s\ge3$. Any next copy sends that block to $B_{h-1}^{[s]} B_{h-1}$, an odd numeral by the self-pair followed by an even number of copies. Hence the odd number q finishes at height $h-1$.

Write $A R=B_{h-1}^{[p]}$ with odd $p\ge3$. Its first copy on A yields $B_h^{[q]} B_{h-2}$, just proved to have height $h-1$. Its second copy sends this to an odd numeral by the $A Y$ part of [the odd-pair lemma](188-columns.md) with $A=B_{h-1}$ and Y its odd power. The remaining $p-2$ copies give height $h-2$. Appending the last M gives $h-3$, proving the drop.

Six such updates from $k-1$ leave $k-19\ge8$ levels. This proves 453. Throughout this proof the caps in the finite program matcher limit its coverage only. No bound on a giant intermediate exponent is needed.

## Replay

```sh
python3 -m unittest test_strict39.Strict39.test_archive test_strict39.Strict39.test_schemas
```

The tests associate each proof with its precise BLC source, check its witness input in the dispatch table and exercise the clock recognizer. The mathematical counterexamples above replace direct reduction of the huge normal forms.
