# 458. One more copy inside Melo’s program buys a third call

Here is a **53-bit** lower bound for full β-normalization without η. Measure the unshared BLC syntax tree of the answer, including the lengths of its de Bruijn indices. Applications associate left and bracketed superscripts denote iteration.

~~~text
M = λf z.f (f z)
T = λg y.y g M
X = λx.x (x (x T))
B = (λu.u u) X

01000110100001100110011000000101101100000011100111010
~~~

Removing the innermost application of x gives [Melo’s 49-bit program](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions). Adding it costs four bits. Its three copies do three different jobs. The first builds an operator, the second runs it three times, and the third writes a tree with one very long variable index.

Write $N(P)$ for full normal-form length. Relative to the programs of [388](388-spines.md), both outer witnesses here cost 55 bits.

$$
\boxed{N(W(1,3)) < N(B) < N(W(2,3)).}
$$

In particular B beats **all** the normalizers in the 94,266-program census of [389](389-census.md). That census covers every closed source through 52 bits with a literal subtree $R_r=\lambda g y.(y^{[r]} g)M$ for some $r\ge1$. Its largest normalizer was $W(3,2)$. Thus **53 is the minimum source size in this class for beating that 51-bit program**. This minimality statement depends on the earlier computer-assisted census. It leaves the maximum at 53 open, as well as improvements without a literal $R_r$.

## Running the operator

Put $C_n=\lambda f z.f^{[n]}z$ and

$$
D=T T,\qquad J=T D,\qquad K=T J.
$$

The opening uses reduction inside arguments.

$$
\begin{aligned}
B&\to X X\to X(X(X T)),\\
X T&\to K,\\
X K&\to K(K(K T)),\qquad K T\to^* T J M=K M.
\end{aligned}
$$

Consequently $B\to^* X(K^{[3]}M)$. On even inputs $x\ge2$ write $K C_x\to^* C_{Q(x)}$. Here is the full recurrence, using $f_i$ on all integers at least two.

$$
 f_0(x)=x^2,\quad f_{i+1}(x)=f_i^{[x]}(2),\quad
 A(x)=2^{f_x(2)},\quad d(x)=A^{[x/2]}(2),\quad
 Q(x)=d^{[x]}(2).
$$

Indeed $Y_i=T^{[i]}M$ represents $f_i$ on numerals. The base is the Church rule $C_a C_b\to^* C_{b^a}$ for positive indices. At a successor $Y_{i+1} C_x\to^*Y_i^{[x]} M$. Also $D C_x\to^*Y_x$ and

$$
D Y_x\to^* Y_x T M \to^* M Y_{x-1} M M
\to^* C_{A(x)}.
$$

Thus $J C_x\to^* D^{[x]} M$ computes d by pairing, and $K C_x\to^*J^{[x]}M$ computes Q. The iterations always use even numerals where required. This proves normalization by finite induction without a fuel estimate.

Melo’s index is $p=Q(2)$, as in [386](386-melo.md). Our remaining expression is $X C_t$ where

$$
 t=Q^{[3]}(2)=Q^{[2]}(p).
$$

## The output is a tree

For any positive t, $C_t(C_t(C_t T))\to^*\lambda u.T^{[t^3]}u$. Each enclosing numeral multiplies the number of copies of T in the iterated operation by t. Starting with $\lambda u.u$, expand the body by the rule $v\mapsto\lambda y.y\,v\,M$ with fresh y. This is β-normal whenever v is normal. Each layer costs 24 bits for the binder, two applications, y and M. It also pushes the single occurrence of u one binder deeper. Hence

$$
\boxed{N(B)=4+25t^3.}
$$

## How much this buys

The notation of [388](388-spines.md) gives $Q=D_{1,2}$. The 55-bit $W(1,3)$ yields $C_{Q^{[2]}(2)}$. Its index is strictly below t because Q strictly increases and $Q(2)>2$. The 55-bit $W(2,3)$ yields a numeral of index

$$
 D_{2,2}^{[4]}(2) \ge Q^{[4]}(2)=Q(t)\ge 2^t.
$$

Here we used monotonicity in r from 388 and the exponential bound of [386](386-melo.md). As $2^t>5t^3$ for $t\ge16$, the resulting length $5D_{2,2}^{[4]}(2)+6$ beats B. The order theorem in 388 puts $W(3,2)$ below $W(1,3)$, proving the census comparison.

A second useful target is **Right4** of 386. That 57-bit source produces $C_{Q^{[2]}(a_9)}$, where $a_1=2$ and $a_{i+1}=2^{a_i}$. Since $f_x(2)>x$ by strict row growth, $A(x)>2^x$. We have $A(2)=a_6$ and $p=A^{[a_6/2]}(2)>a_9$. Thus even the intermediate index t exceeds Right4’s final numeral index. The stronger 57-bit Double of [390](390-level.md) still wins, since it beats $W(2,3)$.

## Checks and limits

Run `python3 -BO ascent53.py` from the repository root. The [checker](../ascent53.py) parses the exact closed literal, verifies each opening identity by substitution and independently normalizes the entire readout on surrogate indices one through six. The [Lean proof](../Church/Ascent.lean) certifies the literal 53-bit term, its exact full normal-form length and its win over the 55-bit `0100010110011001100110101000000101101100000011100111010` as part of [a general theorem](456-ascent.md). Comparisons with the second 55-bit term, the 57-bit terms, Melo and the earlier census use the mathematical arguments above. This gives a shorter representation of a lower bound with a larger output than the selected 55- and 57-bit targets. It makes no claim to a new result at 49 bits or historical priority.
