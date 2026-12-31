# 619. A diagonal that comes back with a larger base

At 37 bits, rank **13772493** squares an operator n times.

~~~text
0001011000011010000001011011100110110
λm.m (λx.x x) (λa b.b m (b a))
~~~

In this note use full normal-order β reduction including under binders, without η. Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Only a literal $C_j$ earns j.

**Claim.** For $n\ge2$ already the third square has no full normal form. The source therefore has no full normal form for $n\ge3$. At zero, one and two the remaining expressions are normalizing misses, so its numerical record stays at $-1$.

## The second square is a tower

Put $F a b=b\,M\,(b\,a)$, $q=n^n$, $w=nq$. Write $L_t=\lambda x.F^{[t]}x$ for a waiting power. We will follow two towers, with different seeds but the same constructor.

$$Y_i=F^{[i]} M,\qquad V_{i,t}=F^{[i]} L_t.$$

Suppress the subscript t when it does not change. At every positive level, for either tower X,

$$ X_i z=z\,M\,(z\,X_{i-1}),\qquad X_i M=M M(M X_{i-1})=[X_{i-1}]_w.$$

Here $[x]_w$ is the waiting w-fold composition. Positive levels normalize because their bodies have a variable head with normalizing children. The base $L_t$ normalizes by expanding on a fresh variable.

The first square is $H=F F$. We have $H M=L_w$ and

$$ H F=F M H=H M(H M)=L_w L_w,\qquad
   H H=H M(H F)=L_w(L_w L_w)=V_{2w,w}.$$

At zero the result is F, at one H, and at two the last tower. F has its second variable in head position with operands. Both H and the positive tower have a single binder with variable head. None is a numeral.

## The third square regenerates its own obstruction

Compare [the nested update at 17237790](617-nested.md#17237790-a-tower-pays-for-the-next-tower). There a second operator enters the calculation. Here a single operator already produces the growing base.

Assume $n\ge2$. Write $x\leadsto y$ if forward β reductions expose y somewhere in the reduct. Every binder in this calculation is used. Thus a single infinite subreduction excludes full normalization by the [nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization). We make no weak-head claim.

For positive i, $V_i V_i\leadsto V_i V_{i-1}\leadsto V_{i-1}V_{i-1}$, the last inclusion using the same operator $V_i$ once more. At one we can instead use

$$ V_1 V_0=L_t M(L_t L_t)=Y_t V_{t,t}.$$

The third square therefore exposes a mixed diagonal at height $t=w$. Each positive mixed diagonal steps down by

$$Y_i V_i\leadsto V_i Y_{i-1}\leadsto Y_{i-1} V_{i-1}.$$

Stop at two. The essential point is to keep **both** occurrences of the argument when expanding this row. With $N=Y_1 M=[M]_w=C_{n^w}$ and $r=tw$,

$$
\begin{aligned}
Y_2 V_2 &= [V_1]_w(V_2 Y_1),\\
V_2 Y_1 &= N(Y_1 V_1),\\
Y_1 V_1 &= V_1 M(V_1 M)=L_r L_r=V_{r,r}.
\end{aligned}
$$

The innermost $V_1$ in the first line receives a long power of $V_{r,r}$ and applies it to M. Thus we expose $V_{r,r}^{[2]}M$ inside that power. At **fixed new base** r every $V_{i,r}^{[2]}M$ for $i>1$ contains the next lower square on M, by expanding the outer $V_{i,r}$ and using $V_{i,r} M=[V_{i-1,r}]_w$. At one,

$$V_{1,r}^{[2]} M=V_{1,r} L_{rw}=Y_{rw} V_{rw,r}.$$

This is a mixed diagonal again. Descend to two. The net return is

$$\boxed{Y_2 V_{2,t}\leadsto Y_2 V_{2,tw}}.$$

The new t is strictly larger. Every return spends a positive number of contractions, and the next return always applies. That gives the infinite reduction. Further squarings retain the divergent subterm.

## Scope and checks

The [recognizer](../diagonal619.py) allows an independent pure input tree as the captured M and any product of pure input trees as the square count. These quantities are at least the input on the tail. The same proof applies from three. The exact answers at zero through two refer to the displayed program.

Run **python3 -B diagonal619.py**. It checks the source, structural controls, the open power identity at one and two, and the first two squares by β reduction. The unbounded argument is handwritten. Compare [615](615-towers.md), where both heights decrease in one swap and the extra operand lies in a different position.
