# 610. How many times does a copy have to survive?

Three [37-bit candidates](../results/round606/open37.csv) have no full normal form on **any input from four onward**. Two are instances of one grammar with arbitrary trees of repeated copies. The third regenerates the same call by changing the number of copies.

Supply $C_n=\lambda f x.f^{[n]}x$ for free. Use full normal-order β reduction including under binders, without η. Only a literal $C_k$ earns k. The running maximum keeps the largest index through cutoff N, initially $-1$. Each record here is bounded by the first four inputs.

Write $M=C_s$ with $s\ge4$, $S X=X T_X$, $T_X=\lambda b c.\ldots$. The source is $\lambda m.m\,S\,m$ with $s=n$.

| Rank | Body of $T_X$ |
|---:|---|
| 17237828 | $b\,X\,(c\,c)$ |
| 17238128 | $b\,X\,c\,c$ |
| 17238080 | $b\,(c\,X)\,c$ |

We prove failure at the third update. Put $A=T_M$, $U=A^{[s]}$, $B=T_U$, $E_i=A^{[i]}B$, $E=E_s$, $C=T_E$. Powers standing alone await an argument. The updates give U, E and $E C$. Every subsequent update retains the previous state. All binders in these programs on positive inputs are used. By [the nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization), any infinite β reduction, even inside a subterm, excludes full normalization. This permits evaluation under a lambda and discarding the surrounding context when tracking a loop. We make no general weak-head claim.

## A syntactic test for an entire family

Let $T_X b c=b\,X\,V_1(c)\cdots V_r(c)$, where $r\ge1$ and each V is an application tree with only c at its leaves. Require at least **two leaves in total**. Write $N$ for an arbitrary numeral of index at least s. Evaluating a V at any N gives another N. Call a term a numerical map if it takes every such N to an N. Numerals themselves qualify. A preserves numerical maps since $A f\,N$ starts with $f M$ and supplies numerical operands.

Now $E_1 M=M U\,V_1(M)\cdots V_r(M)$. The prefix $M U$ iterates A a total of $s^2$ times on the first numerical operand. It gives a numerical map. Each remaining operand gives a numeral. In either case $E_1 M$ is a numerical map, so $E_2 M$ is numerical, and so is $E_i M$ for every $i\ge2$. Hence

$$E z\longrightarrow^* N\,V_1(z)\cdots V_r(z).$$

At $z=E$ the right side contains another $E E$ if any tree has two or more leaves, since any nonsingleton binary tree has two sibling leaves somewhere. Otherwise the first two operands give $N E E$, which unfolds to contain $E E$ again. Each return spends a contraction. This proves divergence of the diagonal.

At $z=C$ the same argument exposes $C C$. But $C C$ reduces under its binder to a body beginning with $C E$, which in turn exposes $E E$. This proves the theorem for both arrangements of the duplicated c, and for arbitrarily many copies in any arrangement. The [recognizer](../copies610.py) counts leaves directly. With just one leaf this proof loses its forced diagonal.

## A copy underneath the operator

For **17238080** the rule is $E_i z=E_{i-1}(z M)z$ for positive i. Here A preserves numerical maps by $A f\,N=f(N M)N$. For $N=C_t$,

$$E_1 N=(N M)(N U)N.$$

The two factors before the final N give a positive power of A, so $E_1 N$ is a numerical map. Thus $E_i$ is a numerical map for all $i\ge2$.

Let $Y=C M$ and $Z=C E$. Both $Y M=M(M E)M$ and $Z M=E(M E)M=E_{s-1}((M E)M)(M E)M$ are numerical. In the latter calculation $(M E)M$ is numerical. The prefix $E_{s-1}((M E)M)$ therefore repeats the numerical map $M E$ on M. Consequently

$$E C=E_{s-1}Y\,C=N\,Y\,C,\qquad
Y C=M Z C,\qquad Z C=E Z C=E_{s-1}(Z M)Z C=N'\,Z\,C.$$

The first identity uses $E_{s-2}(Y M)$, numerical since $s\ge4$. The first expression contains $Y C$, the second contains $Z C$, and the third regenerates $Z C$.

## Reuse and checks

The proof allows a seed made of any nonempty application tree of the input, since its index is at least n on this tail. Independently use a product of pure input trees as clock, as in [479](479-rounds.md), and any additional arguments built only from the input. All uses of nonerasure are made after the clock and seed are reduced. Run **python3 -B copies610.py** and **python3 -B -m unittest test_copies610** for the source checks and controls. The general argument is handwritten.
