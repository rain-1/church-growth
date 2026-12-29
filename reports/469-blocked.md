# 469. Three successful feedback rounds followed by an impossible fifth iterate

This 61-bit neighbor of [383](383-triple.md) has **no full β-normal form**. Its opening generates a vast numeral and uses it to set the height of a second, terminating computation. Only the final operation fails. Throughout use left-associated application, β alone, and $C_n=\lambda f x.f^{[n]}x$ with brackets for iteration.

~~~text
M = C₂
T = λg f y.y g f M
L = λx.x (x T) x
(λx.x x) L
0100011010000101100110000000010101101110110000001110011101010
~~~

Put $P_{-1}=M$, $P_j=T P_{j-1}$, $R=T T$, $E=T R T=L T$ up to β. Thus $E x\to^* x R T M$. We give the proof in three stages.

## First two E calls and the literal opening

Let $R_i=R^{[i]}T$, $V(x)=T(T x)M$, $d(x)=[x,M,T,x,M,M]$, and $A$ the left spine of 18 copies of M followed by T and five copies of M. Lists denote trailing arguments. The [checker](../blocked61.py) verifies the following directed reductions by substitution, with x free in the two general steps.

$$
\begin{aligned}
 E M &\to^* V(R T),\\
 V(R x)\,R &\to^* V(x)\,T\,x\,M\,M\ [d(x)]^{\times 3},\\
 V(R x)\,T &\to^* V(x)\,T\,x\,M\,M\ d(x),\\
 V(T)\,T\,T\,M\,M &\to^* A.
\end{aligned}
$$

The symbol $\times 3$ means repeat a block three times. Therefore $E(E M)$ reaches $A[d(T)]^{\times3} T M$. The literal program reaches this same expression with two extra arguments $L T,L$ in 178 head contractions. Equivalently $L L\to^* E(E T)E L$ with $E T\to^*E M$.

Write $a_1=2$, $a_{i+1}=2^{a_i}$, $e(x)=2^x$. By [454](454-feedback.md), $A$ gives $C_{e^{[2]}(H(a_{18}))}$ and $P_{n-1} T M$ gives $C_{G(n)}$ for $n\ge2$. Each $d(T)$ after a numeral of index n produces index $e^{[2]}(G(n))$ since $P_{n-1} T T\to^* P_{n-1} T M$. Thus for
$$
 s=(e^{[2]}\circ G)^{[3]}(e^{[2]}(H(a_{18})))>4
$$
the two E calls give $P_{s-1}$. The literal reaches $P_{s-1} E L$.

## The second computation terminates

For $j\ge2$ direct reduction gives
$$
 P_j E L\to^* P_{j-2} P_{j-2} M M P_{j-2} M M E M.
$$
The prefix before E is a saturated computation on labels $X_0=M$, $X_{a+1}=T X_a$, with two trailing M arguments. It always produces a numeral for the following reason.

Use the [tree game of 340](340-paths.md) at arity two and one copy. An application appends its operator as the last child of its operand. At a positive head the game performs $X_{a+1} f y\mapsto y X_a f y$. We need $y X_a f M$ instead. This is the same tree move followed by lowering the root of the retained y to zero and pruning its old children, leaving the newly attached branch in place. The modified tree stays saturated since the two shallowest levels were zero. To justify termination, couple it to the original game by the [embedding argument of 342](342-projection.md). The smaller tree is obtained by lowering labels and pruning children. An unmatched active leaf in the larger tree moves alone, keeping a matched copy on repetition. At matched leaves two zero moves preserve the embedding, as do two positive moves by copying corresponding trimmed arguments and then pruning on the smaller side. If only the larger label is positive it moves alone, retaining the smaller zero by pruning and lowering. Thus each matched move costs at least one move of the terminating larger game.

Each positive move of the modified game adds one node, moving y intact into the operator and putting M in its place. A zero move $M u v\to u(u v)$ cannot decrease node count. Only saving an outer M drops a node, by one. The seven initial atoms therefore require at least six saves before a single M remains. Restoring each saved M squares the current numeral index. Hence the prefix yields $C_q$ with $q\ge5$. The remaining term is $E^{[q]} M$.

## A hierarchy of paired operations

The third E call requires a new argument. In particular $R C_x$ by itself is **not** $P_{x-1}$. It is a unary operation waiting for another argument. Use even numerals of index at least two throughout this section. Say a term is numerical if it sends these numerals to such numerals. Call a numerical f compatible if $f T=_\beta f M$.

Put $U_j=R^{[j]}M$ and $X_a(B)=T^{[a]}B$. For every $j\ge0$ the following statements hold.

1. Two calls of $U_j$ on an even numeral produce an even numeral.
2. For $a\ge1$, $X_a(U_j)f$ is compatible whenever f is M or compatible.

At zero the first statement is squaring twice. For the second, $X_a(M)=P_{a-1}$, so [383](383-triple.md) gives numericality by iteration. Compatibility always follows from $(T v)f T\to^*(T v)f M$.

For the induction step write $B=U_j$, $D=U_{j+1}=R B$. Then
$$
 D h\to^*h T B M,\qquad
 D C_x\to^* X_x(B)M.
$$
The second term is compatible by induction. For any compatible h, $D h=_\beta(h M)B M$ gives a numeral because the even number of B calls on M groups into pairs. This proves statement 1 for D. It also shows that $(D C_x) M$ yields a numeral, by compatibility of $D C_x$.

To prove statement 2 start at $a=1$. Then
$$
 X_1(D) f C_x\to^*D^{[x]} f M .
$$
For $f=M$ pair all x calls and apply the resulting numeral to M. For compatible f the first D gives a numeral. Pair the next $x-2$ calls. The final D applied to a numeral gives a compatible term, ready for M. All resulting indices are even and at least two. At a successor $X_{a+1}(D) f C_x\to^*X_a(D)^{[x]}f M$ so the preceding assertion iterates directly. This proves both statements.

Two consequences finish the third call.

* Appending $d(U_j)$ to any such numeral gives another. The first two operands $U_j,M$ produce a numeral by pairing. The remaining $T,U_j,M,M$ give $X_c(U_j) M M$ at the resulting index c.
* Put $Z=P_0 R$. Then $Z C_x\to^* U_b$ for $b=2^x$. Therefore
$$
 Z^{[2]} C_x\to^* U_b M R M\to^* V(U_{b-1}) R M .
$$
Use the second identity of the first section once, then its third identity repeatedly. At the bottom we have $V(M)\,T\,M\,M\,M$, which equals $P_1 M M M M M$ up to β (replace T by M in $P_1 M T$) and yields an even numeral. Each remaining block is either $d(U_j)$ or the three arguments $U_j,M,M$, and there is a final M. All preserve even numerals by the preceding results. Thus two Z calls return to a numeral.

Now $P_0 Z C_x$ performs $2^x$ calls of Z from M, so $P_0 Z$ is numerical. Also $P_1 R C_x\to^*P_0^{[x]}R M$. The first two iterations give $P_0 Z$, and the remaining ones preserve numericality. Inductively $P_j R$ is numerical for all $j\ge1$, since $P_{j+1}R C_x$ performs x applications of $P_j$ to R followed by M. In these uses of [383](383-triple.md), the same induction works on even numerals because the starting index is two and the numerical functions preserve evenness.

Finally for $j\ge2$,
$$
 E P_j\to^* P_{j-1}(P_{j-1} R) M M.
$$
The first two factors give a numerical operation. The first M evaluates it, and the second M raises two to that index. Since $s-1\ge2$, this proves $E^{[3]}M$ yields a numeral $C_n$ with $n\ge4$.

## Why the fifth E fails

For $n\ge3$, $E C_n\to^*R_n M\to^*V(R_{n-1})$. The second E applies this to R, T and M. Use the first section's second identity once, then its third identity repeatedly, descending to $R_0=T$. At the bottom the fourth identity exposes
$$
 A\ d(T)\ R_1\ M\ M\ \cdots
$$
since the last descent inserts $d(T)$, and the preceding one has already inserted the arguments $R_1,M,M$ after its leading T. The first two blocks $A\,d(T)$ give a numeral of index $b\ge4$. The next two arguments now yield $R_1^{[b]} M$.

But $R_1=T T T$ is precisely the operation in [460](460-descent.md). Its fourth iterate on M has no normal form. In detail the second iterate on M has index $2^{H(a_{18})}$ since $R_1 T\to^* R_1 M$. Two more calls reach the obstruction $Z_{2^{H(a_{18})}}(M)M$ of 460 up to β-conversion. Every abstraction here uses its argument. Thus the infinite internal reduction persists as an obstruction to full normalization in any of the enclosing terms, by the non-erasing lemma in 460. This rules out the fifth E call and hence the original source. No claim about weak head follows.

Run `python3 -BO blocked61.py`. It checks the source, the four identities and the two indexed launches, using a free variable for the common lower level. The tree comparison, numeral inductions and divergence argument are handwritten.
