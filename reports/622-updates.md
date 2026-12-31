# 622. Three infinite returns and a growing hierarchy with period four

Each of these 37-bit programs starts from $M=C_s=\lambda f x.f^{[s]}x$ and makes s updates. The input is free. Brackets mean iteration. Use full normal-order β reduction including under binders without η, scoring only a literal numeral up to renaming. The running record keeps the largest index through cutoff N starting at $-1$.

| Rank | Update on x | Result from $s\ge8$ |
|---:|---|---:|
| 17253330 | $x x(\lambda b c.c x b)$ | No full normal form by step 2 |
| 17240158 | $x(x(\lambda b c.c x b))$ | No full normal form by step 3 |
| 17238224 | $x(\lambda b.b(\lambda c.c x b))$ | No full normal form by step 2 |
| 17253353 | $x x(\lambda b.b(\lambda c.b x))$ | Normalizes and misses |

The records are eventually constant. In the first three programs every binder occurs on this input range. By the [nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization), an infinite β reduction anywhere in such a term refutes full normalization. Later updates all contain the previous state. We make no claim of weak-head failure. Write $x\leadsto y$ if a reduct of x contains y and $[x]_r=\lambda b.x^{[r]}b$ for a waiting power.

## Two ways to arrive at the same pair

For the first two programs put

$$T_x b c=c x b,\quad A=T_M,\quad q=s^s,\quad U=[A]_a,\quad Y_i=A^{[i]} M,\quad V_i=A^{[i]} U.$$

The first update is U with $a=q$ in **17253330** and $a=s^2$ in **17240158**. Put $D=T_U$. In the second program also write $J_i=A^{[i]}D$. For any two of these three towers X and Z at positive heights

$$X_i Z_j=Z_{j-1}^{[q]}X_{i-1}\leadsto Z_{j-1} X_{i-1}.$$

We call the last step a swap. In particular two swaps subtract two from both heights. The value on the boundary that joins the two proofs is

$$V_i D=D M V_{i-1}=V_{i-1} U M=(Y_a V_{i-2})M\qquad (i\ge2).$$

We use [the two tower theorem](615-towers.md), whose range includes both values of a. Here are the facts needed from it. Locally put $B=V_1$, $C=V_2$ and $w=aq$.

- For odd s, $C^{[3]}M$ has no weak head. For even s the same holds for $V_4^{[2]}M$.
- Both imply failure of full normalization for $V_j^{[p]}M$ at $j\ge4,p\ge2$ by descent using $V_{i+1}^{[2]}M=(V_i^{[q]} M)V_i$.
- On even inputs, $C^{[2]}$ preserves numerals with even indices at least s. On odd inputs, B takes numerical data of the appropriate odd class to waiting powers of A and the next B restores numerical data. We specify that class below.

### Landing far above the other height

In **17240158** the second update gives $E=U(U D)=J_{2a}$. The third contains

$$E T_E=T_E M J_{2a-1}=J_{2a-1} E M\leadsto J_1 J_2=J_1^{[q]} D.$$

Here $J_1 D=D M D=D U M=M U U=V_{sa}$. The next copy yields

$$J_1 V_{sa}=V_{sa-1}^{[q]} D\leadsto V_{sa-1} D\leadsto Y_a V_{sa-3}.$$

Set $d=sa-3-a\ge4$. For odd s, $a-1$ swaps expose $Y_1 V_{d+1}=V_d^{[q]} M$. For even s, the same number of swaps exposes $V_{d+1} Y_1=V_d^{[\ell]}$ with $\ell=s^q$ and another copy of $V_{d+1}$ waiting from the final swap. That copy applies the power to M. In either case the second tower fact proves failure.

### Landing two below the other height

In **17253330** the second update is $U U D=V_a D$, exposing $Y_a V_{a-2}$. The short gap makes this case harder. Neither end is high enough when we reach the boundary. Instead stop the descent earlier and calculate a few of the waiting copies.

**Odd s.** Use numerical data M and numerals indexed by positive powers of q. A powered level j is a waiting power of $Y_j$ with exponent a positive power of q. After $a-5$ swaps we have

$$Y_5 V_3=C^{[q]}Y_4.$$

Here is the orbit of the first five calls of C.

1. $C Y_4=Y_3^{[q]} B$. The first copy yields $Y_{w+2}$ since $Y_3 B=U^{[q]}Y_2$. The next gives level one by the [far strip](615-towers.md#odd-inputs-a-formula-outside-the-old-strips). The remaining $q-2$ odd copies end at powered level two by the [one-two alternation](303-odd.md#2-two-exceptional-distances).
2. On this level the next C gives $Y_1^{[r]} B$. Indeed the level applied to M gives the power of $Y_1$ with $r\ge q+2$ by [303](303-odd.md#2-two-exceptional-distances). Since r is a power of q it is at least $q^2=w$. Now $Y_1 B=Y_w$ and each further $Y_1$ removes two levels down to zero, which it preserves. This gives numerical data.
3. On $C_t$ the next C gives $[B]_{s^t}$.
4. The next C gives $V_{v+1}$ for an odd $v\ge w$. Indeed $B^{[s^t]} M=[A]_v$ by the two-step B law.
5. The final collision $C V_{v+1}$ fails by [the odd return proof](615-towers.md#returning-from-the-bottom). The first two inner copies lead to the pair $(v,w+v-1)$, which swaps to $(1,w)$, precisely the obstruction in that proof.

**Even s.** Here $a-8$ swaps expose

$$Y_8 V_6=V_5^{[q]}Y_7.$$

Numerical data now have even indices at least s. Denote by O an even power with count at least s of a positive odd $Y_j$. By [the even table](305-coupled.md#a-coupled-pair-that-forces-itself), O applied to M gives numerical data. Thus an even $Y_i$ on O gives another O. A bare positive even height acting on a bare odd height also gives O.

First calculate $B Y_3=Y_2^{[q]} U$. The first copy gives $Y_a Y_1$, an O. All remaining copies preserve O. B on O then gives a waiting power $[A]_k$ with large even k, and B on such a power again gives O since $Y_k U=Y_a Y_{k-1}$. Thus $Y_4 C=B^{[q]} Y_3$ ends at a waiting power $[A]_k$. The next $Y_4$ gives $Y_k Y_3$, an O. Hence $V_3 Y_5=Y_4^{[q]} C$ ends at O.

On O, $V_3$ gives a long even power of C. On such a power $V_3$ gives another one by the two-step C law. Therefore $Y_6 V_4=V_3^{[q]}Y_5$ ends at an even power of C. Acting on that result, $Y_6$ gives O by the same law, and further copies preserve O. We have proved $V_5 Y_7=Y_6^{[q]}V_4$ gives O. The next $V_5$ gives a long even power of $V_4$, and the third applies that power to M. This is the even obstruction.

## A cycle inside a changing argument

For **17238224** use new notation. Write

$$T y z=z M y,\quad R y z=z U y,\quad A b=b(T b),\quad U=[A]_s,\quad B b=b(R b).$$

The second update is $U B$, which exposes $A B$. Two identities explain why B causes trouble. Put $q=s^s$ as before.

$$A(T y)=(T y)^{[q]} y,\qquad B(T y)=A^{[s^2]}(T y)y.$$

For the first use $(T y)(T(T y))=M M(T y)y$. For the second use $(T y)(R(T y))=M U(T y)y$.

In both parities let N denote a numeral whose index is a positive power of s. For odd s require the exponent in that index to be odd. All numerical results in the calculation come from M and numeral application, so the extra requirement follows from $C_u C_{s^j}=C_{s^{ju}}$. For the composition counts p and h in P, Q and H allow arbitrary positive powers of s, possibly different at each occurrence. These counts are odd for odd s even when their exponent is even, as in the count $s^2$ of $M U$. Write $P=[T N]_p$, $H=[A]_h$. Then $A N$ gives P and $A P$ gives N. Indeed $T N$ sends numerals to numerals. In $P(T P)$ the first $T N$ gives $M M P N$ with a possibly different final numeral, and all later calls preserve numericality. Indices stay powers of s by multiplication and exponentiation.

### Even s

Here H sends numerical data to numerical data. From $A B=B(T B)$ the two identities expose $(T B) B=B M B=(R M)^{[s]}B$. This exposes $(R M)B=B U M$, hence $B U=U(R U)$. Inside this call,

$$A(R U)=U M(R U) U=N(R U)U\leadsto (R U)U=U U U.$$

In particular we reach $A U$. For every H,

$$A H\leadsto A(T H)=(T H)^{[q]}H.$$

Each $T H$ sends any $H'$ to $H' M H=N H$, again an H. Since at least two copies of A were in the original H, another A acts on the result. This repeats $A H$ with a possibly different exponent. Every return spends a contraction and all exponents remain at least s.

### Odd s

Write $Q=[R N]_p$. The following table tracks arbitrary powers of s as exponents. Each entry gives the class of the result.

| Operator | N | P | Q | H |
|---|---|---|---|---|
| $T N$ | N | N | N | N |
| $R N$ | P | N | N | N |
| A | P | N | N | N |
| H | P | N | N | N |
| B | Q | N | P | P |

Here is a derivation in dependency order.

1. $T N$ on N or P gives N, and on H uses $H M=P$. Also $A H=H(T H)$. For any $H'$, $T H$ sends $H'$ to $H'M H=P H=N$ and sends N to H. Thus $A(T H)=(T H)^{[q]}H$ ends at N. The remaining even count in H ends at N too. This proves $H H'=N$ and the H row except on Q.
2. $R N$ on N gives $H N=P$, on P gives $P U N=N$, and on H gives $H U N=N$. Thus Q on N gives P by alternation, and Q on H gives N. Now $T N$ on Q gives $Q M N=N$ and $R N$ on Q gives $Q U N=N$.
3. $A Q=Q(T Q)$. The first $R N$ gives $U M Q N=P Q N=N$ and the remaining even count returns N by alternation. This proves the A and H rows.
4. $B N$ gives Q. In $B P=P(R P)$ the first $T N$ gives $M U P N=N$. In $B Q=Q(R Q)$ the first $R N$ gives $U U Q N=N Q N=P$ and the remaining even count again returns P. Finally $B H=H(R H)$. The first A gives $U M (R H) H=P(R H) H$. Here $P(R H)$ gives N because its first $T N$ gives $M U H N=N$. Thus $A(R H)$ gives an H, the second A gives N, and the remaining odd count ends at P.

Consequently B acts by a three-cycle. For $r\ge1$ put $Z_r=[B]_r$, taking $Z_1=B$. We have

| r modulo three | 1 | 2 | 0 |
|---|---|---|---|
| $Z_r M$ | Q | P | N |
| $Z_r U$ | P | N | Q |

**If three divides s**, $A(T B)=(T B)^{[q]}B$ starts with $(T B)B=Q B=N$. Indeed the first $R N$ gives $B U N=P N=N$, with an even number of alternating steps left. The next copy produces $Z_r$ with r divisible by three. More generally, if $y=Z_p$ with p divisible by three, $T y$ sends any $Z_r$ with r divisible by three to $Z_r M y=N y$, again such a power. Thus in either case $A(T y)$ ends at $Z_d$ with d divisible by three. But $A y=y(T y)$ contains $B(T y)=A^{[s^2]}(T y)y$. The second A therefore exposes $A Z_d$. This regenerates forever.

**If three does not divide s**, restrict p and r to positive powers of s or one. Again put $y=Z_p$. Then $P Z_r=N$ since the first $T N$ gives $Z_r M N$ in N or P and the second always gives N. Also $Q Z_r=N$ since $Z_r U N$ gives N and the remaining count is even. Therefore $T y$ sends $Z_r$ to N and sends N to $Z_d$ with d a positive power of s. Hence $A(T y)$ gives N and $B(T y)=A^{[s^2]}(T y)y$ gives $Z_r$ with $r\ge s$. In particular $A B$ gives this power, and the next copy of A in $U B$ exposes $A Z_r$.

For $p\ge s$, $A y=y(T y)$ exposes $B Z_r$ from the second B. Hence we reach $B(R Z_r)=(U U)(R Z_r) Z_r=(R Z_r)^{[h]} Z_r$. Here $h\ge s$ since $U U=N$. For $r\equiv1\bmod3$, the first call gives $Z_r U Z_r=P Z_r=N$. For $r\equiv2\bmod3$ it gives $Z_r U Z_r=N Z_r=Z_d$. Every N has index congruent to two in this branch, since s is odd and congruent to two and the exponents forming numerical indices are odd. Thus $d\equiv1\bmod3$ and the second call gives $Z_d U Z_r=P Z_r=N$. In both cases the next call gives $N U Z_r=H Z_r$, exposing $A Z_r$. This returns to the same family with an exponent at least s and proves divergence.

## When the history grows but the period does not

In **17253353** the unused binder changes everything. Write $K a b=a$, $D_x b=b(K(b x))$. Each update replaces x by $x x D_x$. Write $X_i$ for the resulting states with $X_0=M$. Let $N=C_t$ denote any positive numeral. We have

$$D_x(K v)=v,\qquad D_x N=K(N x),\qquad D_x [D_y]_r=D_y^{[2r-1]} x.$$

The second identity holds since $K(N x)$ returns the same expression on every call, so any positive power is that same constant function. For the third, expand $[D_y]_r(K([D_y]_r x))$. The first copy of $D_y$ removes K and the remaining $r-1$ act on the result. Hence for $Z=[D_y]_r$,

$$Z Z=D_y^{[3r-2]} y.$$

Every such Z for normalizing y is a normalizing miss. On a fresh variable b, each successive copy preserves a neutral expression with head b and adds an operand. Even inside the K wrapper the neutral head keeps y in argument position. Thus Z has a single leading binder in full normal form.

**Odd seed.** Put $q=s^s$. The first update gives $X_1=[D_M]_q$. Therefore $X_1 X_1=D_M^{[3q-2]} M$. Starting from any numeral $C_t$, two copies of $D_M$ give $C_{s^t}$ and one gives that numeral under K. Since $3q-2$ is odd, $X_1 X_1$ is a constant function. The next operand $D_{X_1}$ is discarded. Precisely,

$$X_2=C_u,\qquad u=(t\mapsto s^t)^{[(3q-1)/2]}s.$$

This returns an odd index at least s. Apply the same proof at the new seed. The odd-numbered steps miss and the even steps score, so the actual program stops one step short of scoring.

**Even seed.** At every positive step the result is

$$X_i=[D_{X_{i-1}}]_{p_i},\qquad 4\mid p_i.$$

There is a fresh operator at every step. Yet the same small residue table works at every depth.

To prove this claim, put $D_i=D_{X_i}$. Show simultaneously for each i that $D_i^{[k]}X_i$ gives a K-wrapped numeral for $k\equiv1\bmod4$, and a numeral with index divisible by four for $k\equiv2\bmod4$. All numerals in this calculation have index at least s. At depth zero the earlier two-step law applies, and the index after even a single exponentiation is a multiple of four. Also $p_1=s^s$ is a multiple of four.

Suppose $i>0$ and the state has the displayed form with $p=p_i$. For positive k, $D_{i-1}^{[k]}X_i=D_{i-1}^{[k+2p-2]} X_{i-1}$ by expanding the first call on the power. Since $D_i X_i=D_{i-1}^{[2p-1]}X_i=D_{i-1}^{[4p-3]} X_{i-1}$, the first call gives a K-wrapped numeral by the lower depth statement. The second removes K. Here the index inside K is divisible by four as well, an invariant included in the induction. From any such numeral $C_t$ the next two calls give first a K wrapper and then its payload $[D_{i-1}]_r$ where $r=pt$. Now

$$D_i [D_{i-1}]_r=D_{i-1}^{[2r-1]} X_i=D_{i-1}^{[2r+2p-3]} X_{i-1}.$$

The exponent is again one modulo four. Thus we return to a numeral under K. This proves the period assertion at depth i by induction on the number of cycles. Finally $X_i X_i=D_{i-1}^{[3p-2]}X_{i-1}$ is a numeral with index divisible by four, supplying exactly the next count $p_{i+1}$. There is no circular dependence on a future depth. This proves all positive updates miss on even seeds.

## Scope and reproducible checks

The [recognizer](../updates622.py) accepts a seed given by any nonempty application tree of the input. The number of updates can independently be a product of such trees, expressed by nested numeral iteration. All these indices are at least the input on the tail, and primitive recursive for fixed syntax by $C_s C_t=C_{t^s}$. For the three nonerasing cases the program may supply further such operands. For the last case the recognizer requires the returned state itself. The odd-seed law has primitive recursive cost in the index. In the admitted family, the clock and seed always have the same parity, so even these more general programs miss on the entire tail. Absorbing the finite prefix, all four records in these families are eventually below $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md).

Run **python3 -B updates622.py** and **python3 -B -m unittest test_updates622** from the repository root. These check the ranks, syntax guards, open β identities, swap lengths and arithmetic of the cycles. The proofs of the infinite returns and the depth induction are handwritten.
