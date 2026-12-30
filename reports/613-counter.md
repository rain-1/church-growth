# 613. Why the extra hit waits until input 35

Rank **17239405** at 37 bits uses the current state twice and puts the supplied argument under a constant function.

~~~text
0001011000011000010101101101100011010
λm.m (λa.a (λb.b a a (λc.b))) m
~~~

Supply $M=C_s=\lambda f x.f^{[s]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders, without η. Only a literal $C_j$ earns j.

* Zero returns zero. Every **positive multiple of four diverges before weak head**.
* All remaining inputs normalize. The numerical inputs among them are exactly
  $$s\equiv3,6\pmod{12}\qquad\text{or}\qquad s\equiv35\pmod{60}.$$
  Each returns its own index. The running maximum through N is therefore at most N.

The exceptional class comes from a second clock with a choice of three different periods. We can predict the first hit without expanding any of the giant powers.

## Four positions, one possible loop

Write $K a b=a$, $T_X b=b\,X\,X\,(K b)$ and $S X=X T_X$. The first two states from M are

$$U=[A]_s,\qquad E=A^{[s]}B,\qquad A=T_M,\quad B=T_U,\quad C=T_B.$$

Here $[A]_s$ awaits an argument. U and B have just one initial binder before a variable head, since $T_X$ preserves neutral terms with normalizing children for normalizing X. Neither scores. Zero and one follow immediately. Take $s\ge2$ and let $r=s\bmod4$.

The A orbit of M is a four-cycle. Each positive numeral fixes each constant function, so

$$ M\to K M\to K^2 M\to K^3 M\to M,\qquad U M=K^r M.$$

To start the second state, compute $A B=B M M(K B)$ using

$$ B M=M U U(K M)=A^{[s^2]}U(K M). $$

The second equality composes s copies of U. Start the new orbit on U itself. Its first move is $A U=(K^r M)M(K U)$, and $A(K U)=(K^r M)(K^2 U)$. Thus

| r | $A U$ | $A^{[2]} U$ | $A^{[s^2]}U$ | $B M$ | $A B$ |
|---:|---|---|---|---|---|
| 0 | $K U$ | $K^2 U$ | diverges | diverges | diverges |
| 1 | $K U$ | M | $K^3 M$ | $K^2 M$ | M |
| 2 | M | $K M$ | $K^3 M$ | $K^2 M$ | M |
| 3 | $K M$ | $K^2 M$ | $K M$ | M | $K B$ |

For residue zero the third move is the problem.

$$ A^{[3]} U=A(K^2 U)=U(K^3 U)=A^{[s-1]}U.$$

Indeed $A(K^3 U)=U$. Since $s-1\ge3$ this exposes the same call. Every A and B requires a weak head of its operand. Starting with an actual head contraction of $A^{[3]}U$, the inner reductions to $K^2 U$ and the remaining substitutions are forward β steps. By the [head cost lemma](115-spine.md) they cannot increase any finite remaining head cost. The new occurrence is demanded, with strictly smaller cost. This rules out a weak head. The second update needs this call, and later S steps always demand their predecessor.

For residue one $E=M$. For residue two $E=K M$ and the next update returns M. The resulting periods are two and three.

## A second cycle and a uniform reset

At residue three the A orbit of B has length **three**.

$$A B=K B,\qquad A(K B)=B M(K^2B)=K^2 B,\qquad A(K^2 B)=B(K^3 B)=B.$$

Thus $E=K^d B$ where $d=s\bmod3$. Exactly d more S steps strip the constants. It remains to show that B always returns to M in one step.

The first orbit gives $U U=K^3 M$. Therefore $B U=U U U(K U)=K M$ and $B B=B U U(K B)=K B$. Now

$$ B C=C U U(K C)=(E B)(K U)U(K C).$$

For $d=0,2$ we have $E B=K B$ so the result is $B U(K C)=M$. For $d=1$ we have $E B=B$ and $B(K U)=U U(K^2 U)=K^2 M$, with the same result. All intermediate states are U, B or wrapped normalizing values. None is a numeral. The period is $3+d$.

Take exactly s steps. At residue one modulo four the period two cannot divide s. At residue two the period three divides s precisely at six modulo twelve. At residue three the first possibility $d=0$ gives three modulo twelve. The middle period four is impossible. The last possibility requires three modulo four, two modulo three and zero modulo five. Their first common solution is **35**.

## A compressed check

Run **python3 -B counter613.py**. The [code](../counter613.py) checks the source, small graph reductions through input three, and every return time for inputs 2 through 121 against a second implementation using operator products. For instance at 35 it finds visits at 5, 10, 15, 20, 25, 30 and 35. It stores a numerical product of indices at least s as “larger than s”. This is exact for its use because it checks that such a numeral is only ever applied to another numeral or to a constant. The cycle detector is a diagnostic. The demand proof above justifies the divergence.

In the syntactic family, replace the seed independently by any nonempty application tree of M and the clock by a product of such trees. For positive inputs these have primitive recursive indices. Use the seed index for the two internal periods and the clock index for the stopping time. Only the seed can score, so this gives a primitive recursive ceiling for the entire family. The residue list concerns the original source alone.
