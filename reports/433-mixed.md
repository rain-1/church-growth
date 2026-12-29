# 433. Four types for two independent heights

**Wrapper 136 is still open.** There is now an iteration theorem for the mixed application left over in [431](431-combs.md). The same four types work at *every pair* of positive even heights. They also work with any positive repetition count.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

We ask for existence of a full β-normal form with no η rule. [427](427-composition.md) already gives call-by-name weak-head termination. Use $R,H$ and arrows as in [432](432-semantic.md), and $E(A)=A\to A$. A rigid N may have any already normalized operands. The result is uniform over these decorations.

## The blocks

Take $B a b c=b(a^{[r]}c)$ for $r\ge1$. Write $D(g)=B\,g$, $C_j=B^{[j]}$ as a composition, so $C_j x=D^j(x)$. Define

$$
 f=N\circ C_m,\quad X=D(f)\circ C_m,\quad
 T=D^{h+1}(X)\circ C_h,\quad Y=D(T)\circ C_m.
$$

At $m=h=24,r=2$ these are the X of 431, its $Z(N)=D^{25}(X)$ followed by 24 copies of B to make T, and finally its $Y(N)$. Here juxtaposition outside a composition means application.

**Theorem.** For positive even m and h, there is one S, independent of both heights, N and r, for which $X\in E(S)$ and $T\in E^2(S)$. In particular any finite sequence of these T operators can be applied to any of these X operators. The result preserves S. Finite iteration of T on a fresh variable also normalizes.

## Search for the two pairs

The first pair controls an operand of a rigid. The second pair must survive traversing the tall runs of B. Start with this shape, leaving two codomains to be chosen.

$$
 L=A\to R,\quad A=L\to p,\qquad
 U=S\to R,\quad S=U\to q.
$$

Require $q\subseteq p$ so L can fit inside U, $q\subseteq L$ so any member of S carries L back to L, and $L\subseteq q$ because the operand argument below returns L. The [small search](../semantic_blocks.py) tries the candidate codomains in two stages, filters by signed cycles and uses only equality, bottom and top for these inclusions. With $p\in\{R,H\}$ and $q\in\{R,H,L,A\}$ the surviving choice is $p=H,q=L$. The search also checks height compatibility by propagating preservation through arrow domains. The template and its obligations were supplied by hand.

Take a fixed point of $L=(L\to H)\to R$, then the greatest fixed point of $U=(U\to L)\to R$. Both maps are monotone on $[R,H]$ by two domain reversals. Since $L\to L\subseteq L\to H$,

$$
 L=(L\to H)\to R\ \subseteq\ (L\to L)\to R.
$$

So L is post-fixed for the second map. Its greatest fixed point U contains L. This short inclusion lets the same x play two roles.

## The lift and the proof

If g preserves J, then $D(g)$ preserves every $J\to K$. Indeed $D(g)y=y\circ g^{[r]}$. In particular $D^j(g)$ preserves $E^j(J)$, and each lift can also follow one of the arrows above.

Take $x\in S=U\to L$. It preserves L since $L\subseteq U$. Therefore $D(x)$ preserves A, $D^2(x)$ preserves L, and so on. Take $y\in U=S\to R$. It preserves S, so $C_m y$ normalizes by repeated lifting, and $f y$ is rigid. The same applies again to $f y\in R\subseteq U$. For $z\in A$,

$$
 X\,x\,y\,z\ \to^*\ (f^{[r]}y)\left((D^{m-1}x)^{[r]}z\right).
$$

The head is rigid by r applications of the preceding observation. The operand belongs to A since $m-1$ is odd. Hence $X x y\in L$, proving $X x\in S$.

Now take $y\in E(S),u\in S,v\in U$. Two more uses of the same precomposition law give

$$
 T\,y\,u\,v\ \to^*\
 u\left((D^{h-1}X)^{[r^2]}\left((D^{h-1}y)^{[r]}v\right)\right).
$$

Here an operator preserving S lifts to one preserving U, and an operator preserving U lifts back to one preserving S. Both inner operators preserve U since $h-1$ is odd. Thus the displayed term belongs to L, $T y u\in S$, and $T y\in E(S)$. This proves the theorem. The two parity arguments have no dependence on one another.

## Two steps into the next iteration

For an even outer m, define $K_y(a)=(D^{h-1}X)^{[r^2]}((D^{h-1}(T^{[r-1]}y))^{[r]}a)$. Then

$$
 Y\,x\,y\,z\,a\ \to^*\ z\left((D^{m-2}x)^{[r^2]}(K_y(a))\right).
$$

If $x\in E(U)$ and $y\in E(S)$, the inner operations preserve U. Testing on $z\in S,a\in U$ gives L. Hence $Y:E(U)\to E^2(S)$, and $x_1=Y N\in E^2(S)$.

For the actual equal heights $m=h$, put $J=E(S)$, $U_1=F^{m-2}(J)$ with $F(P)=P\to R$, and $S_1=U_1\to L$. For $y\in J$, both $D(X)$ and $D(T^{[r-1]}y)$ preserve J. So does $x_1$. Lifting all three another $m-2$ times along F proves that every operator inside z above preserves $U_1$ when $x=x_1$. Now test on $z\in S_1,a\in U_1$. This proves

$$
 x_2=Y x_1\ \in\ J\to E(S_1).
$$

In particular both iterates normalize. The changed codomain matters. To type all subsequent iterations by the same reasoning one would like $J=E(F^{m-2}(J)\to L)$. J occurs with both signs. The fixed-point theorem of 432 supplies no such solution. Even the separate $p(N)$ obligation of 431 needs far more than two iterates. There is no verdict on the whole program.

## What was automatic?

~~~sh
python3 -BO remaining49.py
python3 -BO semantic_blocks.py
python3 -BO test_semantic.py
~~~

The [entrance checker](../remaining49.py) starts with the literal source. The [block checker](../semantic_blocks.py) tests the three open β identities on 48 triples including the actual one, without expanding the inner operators. It checks the template up to height 32 in each coordinate. The proof for all parameters is the argument above.

Separately, using only the general solver of 432 on expanded syntax, a single rigid and no initial simplification or call history, the 24-fold C gets a recursive iteration proof with 24 cyclic vertices. X and $Z(N)$ get acyclic iteration proofs. T and Y both miss at 10,000. The mixed T theorem is the improvement over that search. This is a semantic argument with executable checks, without a Lean proof.
