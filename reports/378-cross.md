# 378. How much is a third copy worth?

**At height two, a third copy helps at every base $n\ge2$. At base two, one more level of height helps even more.** Here is where the last challenger from [376](376-short.md) lands.

$$
\boxed{A_2(2,2)<\underbrace{A_3(2,2)}_{86\text{ bits}}<A_2(3,2)
<\underbrace{A_2(3,3)}_{84\text{ bits}}<\underbrace{A_2(4,2)}_{83\text{ bits}}}
$$

The 83-bit twins are the only maximizers among all **169,489 numerical sources** in our grammar through 86 bits. The [Lean theorem ordering the three finalists](../Church/Cross.lean#L265-L275) gives directed β-reductions of all four sources. The wider census uses the handwritten comparisons in [376](376-short.md) as well.

[Two copies simulate three](../Church/Cross.lean) · [The third copy at height two](../Church/Third.lean) · [Comparator](../hydra_trade.py) · [Counts](../results/short-hydras-count.csv) · [Source ledger](../results/short-hydras-source.csv)

## Programs and score

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$, where $F^{[i]}V$ means i nested applications of F to V. The unshared BLC length of $C_b$ is $5b+6$. We compare the indices b. In the arity-three family write

$$
H_c\,g\,a\,b\,y=y\,\underbrace{g\,\ldots\,g}_{c}\,a\,b\,y,\qquad
M=C_n,\quad X_0=M,\quad X_{j+1}=H_c X_j,\quad
A_c(j,n)=\operatorname{index}(X_j\,M\,M\,M).
$$

This abbreviates $A_{3,c}$ in 376. The four sources under comparison are

~~~text
83   (λm.m m H₂ m m m m) C₂
83   (λm.m (m H₂) m m m m) C₂
84   (λm.m H₂ m m m m) C₃
86   (λm.m H₃ m m m m) C₂
~~~

The final source has the [checked literal](../Church/Cross.lean#L317-L322)

~~~text
01000101010101100000000001010101010110111101111011110111011010101010100000011100111010
~~~

For the others see [the source proofs in 375](../Church/Flat.lean#L273-L316). The 83 versus 84 comparison is [377](377-trade.md). The step from base two to three at equal height uses [Trade.larger](../Church/Trade.lean). The two new inequalities on the left are proved below.

## Where the old padding breaks

Write $S=X_1$, $X=X_2$, $P_i(V)=M^{[i]}V$ and $O(Y)=Y\,M\,M\,M$. A raw program is a tree of labels and applications. An operator is one level deeper than its operand. For a fixed copy count and base, $T\succeq V$ allows either machine rule

$$
 M A B\to A^{[n]} B,\qquad
 X_{j+1} A B Y\to Y\,\underbrace{X_j\cdots X_j}_{c}\,A\,B\,Y,
$$

as well as lowering labels, erasing an operator by $A B\succeq B$, and composing inside any context. A completed run with k saves restores $P_k(M)$ and yields $C_{n^{n^k}}$. [Projection](../Church/Transport.lean#L98-L99) transfers a completed run to a smaller tree with at most as many saves. In particular $T\succeq P_s(M)$ certifies at least s saves on any completed T. We will use the [clock](../Church/Fan.lean)

$$
 P_i(A) B\succeq A^{[n^i]}B .
$$

In 377 each newly inserted link received its own padding. Here a copied Y moves six levels in the three-copy machine and five in the two-copy machine. A fixed stretch of the edges cannot preserve this displacement and the common three-argument read distance, by [363](363-dilation.md).

There is one place where we can forget the geometry. Whenever the head is S, the new links are all M. If the prefix before A computes a numeral $C_i$, the whole step reduces to $(A^{[i]}B)Y$. We only have to pay for i repetitions and preserve the original Y. We can do that even if the two machines got i in different ways.

## The exact opening

In the rest of the upper bound the guest uses three copies, the host uses two, and both start at base two. Symbols such as S belong to the side where they occur. Application associates left.

$$
\begin{aligned}
 X M M M
 &\to M S S S M M M\\
 &\to S (S S) S M M M\\
 &\to M M M M (S S) S M M M\\
 &\to_\beta^* O\big((S S)^{[65536]} S\big).
\end{aligned}
$$

Indeed $M M$, $M M M$ and $M M M M$ have indices 4, 16 and 65,536. This [directed reduction](../Church/Cross.lean#L190-L198) removes the only occurrence of X. Let $T_i=O((S S)^{[i]}S)$. The proof will work uniformly in i.

## The extra exponent

A guest term g and host term h are **numerically related** by the following rule.

$$
 N(g,h)\quad\Longleftrightarrow\quad
 \exists s.\ g\to_\beta^* C_{2^s}\quad\text{and}\quad h\succeq P_s(M).
$$

The guest has index $2^s$. A completed host has index at least $2^{2^s}$. This extra exponent is exactly the missing application to M. Moreover **probing both sides with M preserves the relation**. The guest becomes $C_{2^{2^s}}$, and the host projects to $P_{2^s}(M)$ by the clock. The witness changes from s to $2^s$.

Suppose $N(O(Y),O(W))$ with witness s. On the guest side we have the exact step
$$
 S A B Y\to_\beta^* (A^{[2^s]}B)Y .
$$
On the host side let $\nu(W)$ count saves on $O(W)$. This run exists by [two-copy totality](../Church/Two.lean) and has at least s saves. The [two-copy fan](../Church/Fan.lean) gives
$$
 S U V W\succeq (U^{[2^s]}V)W .
$$
To see why, the actual expansion is $W M M U V W$. Mark the last M of $O(W)$ by U. The [mark lemma](../Church/Fan.lean) preserves that operand through the run, giving $W M M U\succeq P_{\nu(W)}(U)$. Use the clock on V and discard excess copies. The final W is untouched.

There is one exception. A bare pair $(M,M)$ has no extra exponent. On $Y=W=M$ the guest asks for 65,536 repetitions while the ordinary host fan guarantees only 16. Use
$$
 D=P_4(S).
$$
For an already funded argument erase the four zeros. For a bare M lower S to M instead. Then $P_4(M)$ has index $2^{2^4}=65536$, exactly the required count.

## Which arguments need padding?

For a relation R write $R^?$ for R with the single pair $(M,M)$ also permitted. Write $A\Rightarrow B$ for the relation on operators that take every A-related input pair to a B-related output pair. [Lean uses five levels](../Church/Cross.lean#L19-L34).

$$
 R_1=N^?\Rightarrow N,\quad R_2=R_1^?\Rightarrow R_1,\quad
 R_3=R_2\Rightarrow R_2,\quad R_4=R_3\Rightarrow R_3,\quad R_5=R_4\Rightarrow R_4 .
$$

These relations are preserved by prepending exact guest reductions and host projections. At ground level this is transitivity, and at each arrow one just supplies the same pair of arguments.

| Relation | Guest | Host | What happens when the third argument arrives |
|---|---|---|---|
| $R_3$ | S | D | A numerical pair can take three probes. A bare pair uses the padding. |
| $R_4$ | S | D | A pair in $R_1$ takes one bare input to become numerical, then two probes. A bare pair uses the padding. |
| $R_5$ | S | S | A pair in $R_2$ takes two bare inputs to become numerical, then one probe. Padding is unnecessary. |

For instance at $R_3$ the first arguments are in $R_2$ and the second in $R_1^?$. The first repetition produces a pair in $R_1$, even for bare second arguments. There is always a first repetition since $2^s>0$. Further repetitions preserve $R_1$. Applying to the original third arguments in $N^?$ now gives N. At the two higher levels the repeated operator acts directly on $R_2$ or $R_3$. This proves [all three rows](../Church/Cross.lean#L102-L125).

We still need the [bottom operator](../Church/Cross.lean#L150-L172), $R_2(M,S M)$. With a second pair in $R_1$, the guest $M B Y$ gives $B(BY)$. In the host fan for $S M V W$ keep one repetition. This gives $M V W$ and hence $V(VW)$.

For the bare second pair, write the guest third argument as reducing to $C_{2^s}$, taking $s=1$ for bare M. The guest $M M Y$ squares the index twice, giving $C_{2^{4s}}$. On the host side $\nu(W)\ge s$ by probing three times, or by $\nu(M)=4$. As $\nu(W)\ge4$ we can keep $s+2\le2^{\nu(W)}$ repetitions in $S M M W$. This yields $P_{s+2}(M)W\succeq P_{2^{s+2}}(W)$. Since $2^{s+2}\ge4s$, pruning W to M suffices.

## Waiting for the first argument saves a height

We could use D at the bottom of the repeated operation. It is cheaper to make the padding **after** the next argument U arrives. Set $L=S D$. For every U, keep four repetitions in the two-copy fan and lower their operators to M.

$$
 L X U=S D X U\succeq (D^{[4]}X)U\succeq P_4(S)U=D U .
$$

Thus $R_3(S,L X)$. This is an assertion about application. It needs no projection $L X\succeq D$ on its own. Also $R_4(S S,L)$ by applying the $R_5$ row to the $R_4$ row. Iterate and supply the bottom operator and two bare pairs. We have proved [for every natural i](../Church/Cross.lean#L174-L188)

$$
 \boxed{N(T_i,B_i)},\qquad B_i=(L^{[i]}(L X))\,(S M)\,M\,M.
$$

Where do all those copies of L come from? [The height-three launch](../Church/Cross.lean#L208-L235) can supply every $i<2^{251}$. The following calculation now takes place entirely in the two-copy host.

1. With $Q=X X$, open $X_3 M M M\to M X X M M M\to X Q M M M$. Keep 16 repetitions in the fan to obtain $(Q^{[16]}M) M M$.
2. Keep five copies. Lower the innermost Q to S, keep the next Q, and lower the other three to M. Writing $F=Q(S M)$, this gives $P_3(F) M M\succeq (F^{[8]}M) M$.
3. Keep F and three inner copies lowered to M. With $Z=P_3(M)$ the result is $F Z M=X X (S M) Z M$. Expand X to obtain $Z S S X (S M) Z M$.
4. The prefix $Z S S$ supplies $S^{[256]}S$. Use four inner copies as zeros, retain one intact S and use the other 251 as zeros. This yields $P_{251}(S D)=P_{251}(L)$.
5. The next operand is X. The clock gives $L^{[2^{251}]} X$. Keep $i+1$ copies and lower the remaining argument Z to M. This is precisely $B_i$.

The innermost of those $i+1$ copies is the one that waits for U. All the other copies perform the simulation. The exponent 251 comes from the explicit split $256=4+1+251$. It is a sufficient budget.

If $T_i$ gives $C_b$, the projected host has at least $2^b$ as its index. We can lower any extra initial height and use [base monotonicity](../Church/Flat.lean#L189-L202). Hence [Cross.family and Cross.bridge](../Church/Cross.lean#L249-L263) give

$$
 \boxed{ A_2(h,n)\ge 2^{\operatorname{index}(T_i)}
 \quad(h\ge3,\ n\ge2,\ 0\le i<2^{251}). }
$$

Take $i=65536$ for the 86-bit source. This also settles its comparison with the 84-bit program directly.

## The other direction at fixed height

Does the extra copy ever help? [Third.improves](../Church/Third.lean) proves
$$
 \boxed{A_2(2,n)<A_3(2,n)\qquad(n\ge2).}
$$

Now the guest has two copies, the host three, and both use base n. Use the same raw tree t on the two sides. Say it passes the ground test when the guest reduces to $C_{n^{n^k}}$ and the host projects to $P_k(M)$ for the same k. Applying both to M preserves the test with new witness $n^k$. Define $L_0$ as this test and $L_{j+1}$ as the operators mapping $L_j$ into itself.

M passes at levels 0, 1 and 2. At level 0 use $k=0$. At level 1 it adds one save, since it raises the index of its argument to the power n. At level 2 it repeats the supplied operator n times.

Suppose $Y M M$ passes the ground test with witness k. The guest $S A B Y$ reduces to $(A^{[n^{n^k}]}B)Y$. In the host the prefix $Y M M M$ supplies $P_{n^k}(M)$. Trim to k saves, since $k\le n^k$, and use the clock twice to make the exact same number of repetitions. Thus S passes at levels 3 and 4. At level 3, Y passes the ground test and can take two probes. At level 4, Y passes level 1 and takes M to a ground value which can take one more probe. As before, iterate the first argument on the second and supply Y. Consequently $O(S^{[i]}S)$ passes the ground test for every i.

The guest opens to $O(S^{[n]}S)$. The host opens to $S Q S M M M$ with $Q=S^{[n-1]}S$. Its fan can afford $n+1$ repetitions of Q on S, because $n+1\le n^{n^{n^n}}$. Prune every Q to S, leaving $O(S^{[n+1]}S)$. Deleting the one extra operator [strictly decreases saves](../Church/Embedding.lean#L294-L300). The common test for $i=n$ covers the guest, so the inequality is strict. Combining the directed reductions uses uniqueness of β-normal forms.

## A quantitative margin at 83 bits

Let $b=A_3(2,2)$, $N=5b+6$, $G(x)=U^{[x]}(x)$ with [U from 375](375-flat.md), and $R=2^{32767}-2$. Both twins give an index at least

$$
 \boxed{2^{\,2^{\,G^{[R]}(N)}}}.
$$

[Cross.supply](../Church/Cross.lean#L277-L294) opens height four to $(X_3^{[16]}M)M M$. Retain the innermost operator and turn 15 outer copies into zeros. The next M yields $2^{15}=32768$ copies of $X_3 M$. Repeat the trick with 32,767 zeros. On the final M we get $2^{32767}$ copies of $W=X_3 M M$.

The first $W M$ is the height-three start just analyzed, which projects to $P_s(M)$ with $b=2^s$. The next W lowers its two fresh X links and the final argument to M, thus supplying five more applications to M. Four already suffice for at least $5b+6$ saves since $2^{2^{2^b}}\ge5b+6$ for $b\ge1$. For example $2^{2^b}\ge b+3$ and $2^{b+3}\ge8(b+1)$. Each remaining W funds one G by [377](377-trade.md#5-the-83-bit-margin). [Cross.twins](../Church/Cross.lean#L324-L354) checks the margin starting at the actual unshared length.

## Census, limits and replay

| Through 86 bits in the grammar of 376 | Count |
|---|---:|
| All sources | 463,094 |
| Numerical | 169,489 |
| Strictly below the twins | 169,487 |
| Equal to the maximum | 2 |
| Open against the twins | 0 |

The [automatic comparator](../hydra_trade.py) uses the upper bound against $A_3(2,2)$ and anything below it by the same-copy rules. In the opposite direction it may switch from three copies to two at height two. The base trades from 377 work identically on either side of that switch. It leaves comparisons such as $A_2(4,2)$ versus $A_3(2,3)$ open. We have no general copy-count ordering at greater heights.

This finishes the **maximum question within the specified grammar**. Many pairwise comparisons away from the maximum are unclassified. The enumeration and the handwritten bounds of 376 remain outside Lean. This gives no upper bound for unrestricted BBλ.

~~~sh
python3 hydra_trade.py 2 2 2 3 2 2
python3 hydra_trade.py 3 2 2 2 3 2
python3 hydra_trade.py 2 4 2 3 2 2
python3 short_hydras.py --output results
python3 -m unittest -v test_short_hydras
lake build
lake env lean Audit.lean
lake env leanchecker Church
~~~

The comparisons return **left smaller**, **left smaller**, **left larger**. On a clean build the eight Python tests passed, the regenerated CSVs matched the saved tables byte for byte, and the Lean kernel replay succeeded. The audited new theorems use only `propext`, `Classical.choice` and `Quot.sound`.
