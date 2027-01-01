# 668. The last 41 size bounds or exclusions at 31 bits

[Ledger](../results/size670/ledger.csv) · [Automatic contracts](667-contracts.md) · [Overview](670-square.md)

Take the open rows only of [the list in 666](../results/size666/remaining.csv), numbered from one **at each length**. The ledger gives the original bits, source, β reduct and proof for each. All rows here have length 31. Evaluate on $M=C_n=\lambda fz.f^{[n]}z$ by full normal order without η and count unshared BLC bits. Work on $n\ge5$. PR means a primitive recursive bound including existence of the answer on this tail. We use $K x y=x$, $I x=x$, $D x=x x$, $R x y=y x$. Brackets denote composition powers. Use $A(x)=F_x(x)$ for the Ackermann diagonal. Every numeral application on positive numerals is exponentiation and every positive numeral fixes a constant function.

## First open a binder

In 1–74 take the unseeded iteration under fresh q. Write $X_0=q$ and $X_{i+1}=S X_i$. The count is n or $n^2$ from the nested clocks. The [arrow and pair tests](667-contracts.md) and the [stack rule](669a-stack.md) leave only twelve.

* **1, 2.** $X_{i+1}b c=c(X_i c L)$ with L equal to M or $K c$. For M, unfold the call to $X_i c M$. After another layer all parameters are M and $X_{j+1} M M=M(X_j M M)$. This just repeats a neutral command as a composition, multiplying the length by n each time. For $K c$, the head of $X_i c(K c)$ for positive i immediately erases the argument and returns c.
* **3.** $X_{i+1}b c=b(X_i D)$. The value $X_1 D=K(D(q D))$ has a normal form. Each new value is K applied to the self-pair of the last one. Squaring a constant peels one K, so the value stays fixed.
* **4.** $X_{i+1}b c=M(X_i(cc))$. After one update write $X_i=K H_i$. Then $H_1 c=M(q(cc))$ and $H_{i+1}=K(M H_i)$. A neutral or the composition power of a neutral squares to a neutral. Thus iterating $H_1$ on a fresh variable keeps this class and requires at most a polynomial in n and current nodes per step. After $H_2$ only unused binders accumulate.
* **6, 8, 9.** The new value on b,c is the old one on $(c,\lambda d.c d)$ or $(cc,M)$ or $(cc,K c)$ respectively. Unfold the argument substitution on fresh variables. In 6 a second expansion of $\lambda d.c d$ on another fresh name contracts back to the same expansion. In 8 the second component is fixed, in 9 it builds only constants, whose square drops one binder. The final q head preserves both arguments.
* **10, 11.** $X_{i+1} b=b(X_i U)$ for $U=K^2 D$ or $K D$. Thus $X_{i+1}U$ is always $K D$ or D, respectively.
* **21.** $X_{i+1} b=X_i(U b)$ where $U b c=c(b(K c))$. Since $U b(K c)=c$, two U steps give D and it stays fixed.
* **56.** $X_{i+1}=M(R(X_i K))$. The probe $X_i K$ stays neutral. Starting at $q K$, the next probe is K applied to n copies of that neutral, giving the same neutral with $n-2$ arguments. The answer itself is an explicit appender under a binder.
* **60.** $X_{i+1}b=K(b U_i)$ for $U_i=X_i X_i$. Thus $U_{i+1}=K^2(U_i U_i)$. From $U_0=q q$ the first pair normalizes. Thereafter the square strips one unused binder.

These are PR. All the indicated substitutions are counted on explicit trees. The number of iterations is PR and unary indices have at most quadratic overhead.

## Demands that restart

Set $T x=x(K x)$ and $P_r=\lambda z.T^{[r]}z$. For $r\ge2$,
$$T P_r=P_r(K P_r)=T^{[r-1]}P_r.$$
Since T demands its operand, this demands the same head call again. In particular $P_s P_r$ fails even with trailing arguments for any positive s. These equalities abbreviate finite unfolding. As in [284](284-small.md), the head demand includes genuine head contractions at every restart.

* **75, 80–83, 85, 106.** These contain the demanded self-pair of $P_n$ or $P_{n^2}$, a positive power applied to such a pair, or repeated squaring beginning at $P_n$. In 75 the external M forces the pair when opening its result on a fresh variable. An extra unused binder in 81 does not protect the body.
* **103, 113.** Apply [284](284-small.md), cases 53 and 58. The former first reaches $P_{n^n}$ then a demanded self-pair. In the latter the recursive head F sends $C_z$ to $F^{[z]}C_{z^z}$ and forces the next call.
* **79.** Put $B x=M x(K^2 x)$. The program returns $B B$. B is strict, $B(K y)=y$, and $B B=B^{[n-2]} B$ by peeling the two wrappers. This forces the same call.
* **84.** Put $V a b=a(bb)$ and $Y=V V$. Then $Y Y=V(Y Y)$ regenerates itself in the nonerasing fragment. All subsequent squarings retain the divergence.

## The remaining seeds

* **76, 86.** Supply n copies of M to $K D$ or $\lambda a.a D$. The first two operands give $D M$ or $M D M$, respectively. Both are positive numerals computed by PR arithmetic. Remaining arguments exponentiate, and the final M in 76 also exponentiates.
* **87.** $(R^{[n]} M)D$ squares the previous reversal. A pair of equal reversals cancels to the self-pair of their payload, ending at $M M$.
* **89.** Feed $V=R M$ repeatedly to K. The successive states are $K V,V,M M$. A numeral $C_s$ followed by V yields an appender of s copies of M. Another V gives V applied to those copies, numerical after the first. All arithmetic and list folds are PR.
* **92–94.** For $X_0=M$ the three updates on b are $X_i(bb)$, $bb X_i$, $X_i b b$. At final I the first and last give I. The middle returns $X_{n-1}$, normalized by reading its body at a fresh variable.
* **95, 96.** For 95 use 60 with $U_0=M M$. For 96 the update is $X_{i+1}b c=X_i c(K c)$, hence $X_i=K H_i$ from one on, $H_1 c=M c(K c)$, $H_{i+1}c=H_i(K c)$. The second H is I, followed by successive wraps of the argument.
* **100, 101.** Supply n copies of V to M, where $V b c=c(c b)$ or $c(b c)$. Two steps give $V^{[n]} V$. If $Y_j=V^{[j]}V$ then $Y_j V=Y_{j+1}$ for both choices, by direct substitution for the first and induction for the second. The readout $Y_{j+1}c$ at fresh c has head c and requires only $Y_j$ or $Y_j c$.
* **102.** Supply $R U$ repeatedly with $U=K K$. From a numeral $C_s$ the first two operands give $R U$ applied to s copies of U. Its first call gives $U U=K$ and the remaining U arguments cycle among K, $K U$ and U. From any phase, feeding $R U$ stays in the finite set generated by K, U, $R U$, $K U$ and $K(R U)$, by the K rule and $(R U)(R U)=K$.
* **104.** Feed $n^2$ copies of T to M. The second operand gives $T^{[n]}T=T$ because $T T=T$.
* **108, 109.** From I take $X_{i+1}b=K(b X_i)$ or $bb X_i$. In the first case $X_i$ is composition-idempotent, giving $K X_{n-1}$ on final M. In the second the final result is $M M X_{n-1}$. Each positive level sends neutral b to a neutral with a copy of the preceding normal form. Iterate this explicit copying $n^n$ times on a fresh variable.
* **110.** Feed R repeatedly to M. After two operands we have $R^{[n]}R$ and $(R v) R=R v$ keeps it there. A final M yields the n-fold composition of $R^{[n-1]}R$, an affine term. Each contraction of the resulting affine syntax decreases node count.

All these bounds are PR.

## Two unusual self-applications

**112.** Put $V a b=a(a(b a))$, $L=M V$, $X=V L$. The result $V V M$ is $V X$. For any b, $X b=V^{[2n]}(b L)$. In particular L and X normalize by the descending-pairs lemma applied to a fresh neutral. On a fresh z,

$$V X z=X(X(z X))=V^{[2n]}((V^{[2n]}(z X L))L).$$

Use the neutral base $q=z X L$ for the inner tower $Y_i=V^{[i]}q$. Then $Y_{2n} L=Y_{2n-1}(Y_{2n-1}(Y_{3n-1}))$. This is neutral by the very same pair induction, including applications to a computed neutral. The outer tower therefore normalizes as well. This gives PR size even though a whole tower is being passed its own constructor in composition.

**114.** For $V a b=a b a a$ take $X_i=V^{[i]} M$. By [284, case 59](284-small.md) the answer is $X_n M V=C_z V$. In detail, $X_i b=M b X_0 X_0\cdots X_{i-1} X_{i-1}$. Each level preserves positive numerals and has a numerical self-pair. For a numerical input, each repeated pair following a numeral reduces by the earlier self-pair and iterations of the earlier map. For the new self-pair $M X_i M=X_i^{[n]} M$ starts numerically by that preservation, leaving another M and lower pairs. The word for $X_i$ adds two appends to the previous level. Thus z is bounded by $A(n+c)$ on a tail by [665](665-words.md). To read $C_z V$, start on a fresh variable and append two copies of each previous level under a fresh binder. This final readout is PR in z and gives a size below $F_{\omega^2}(n)$.

These arguments establish ceilings or exclusions only. They do not sort every losing program. [Run the driver and tests](670-square.md) to check the source partition.
