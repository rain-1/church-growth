# 617. Nested updates, four moves or an infinite return

Five [37-bit challengers](../results/round614/open37.csv) have primitive recursive ceilings. In one of them a pair of tower heights decreases almost to zero, then jumps back to a pair depending on the input. Another program has three different numerical return times. The final two proofs find infinite subreductions, one by tracking an increasing tower and the other by eliminating every level except its base.

Use full normal-order β reduction including under binders, without η. Supply $C_n=\lambda f x.f^{[n]}x$ for free. Brackets mean iteration and $[f]_r=\lambda x.f^{[r]}x$. A literal $C_j$ earns j. Keep the highest j through cutoff N starting at $-1$. Write $K a b=a$ and use $u[v]_k$ for u with k successive operands v. In the source $K m$ is written directly as $\lambda d.m$.

Each program starts at $M=C_n$ and performs n updates $S X=X T_X$, so the full source is $\lambda m.m\,S\,m$. Here is the body under the indicated binders, with the original input denoted m. All entries concern $n\ge5$.

| Rank | Definition | What happens |
|---:|---|---|
| 17237344 | $T_X b c d=X d b$ | Normalizes and misses |
| 17237985 | $T_X b c=c(K m)b$ | Odd inputs diverge before weak head. Even inputs normalize and score n precisely on multiples of four |
| 17237767 | $T_X b c=b c(c X)$ | Always normalizes. Numerical resets in three, four or five moves |
| 17237790 | $T_X b c=c X(c b)$ | No full normal form |
| 17238109 | $T_X b c=c b X c$ | No full normal form |

In each proof use fresh notation. Write $M=C_s$ for the starting numeral of a round, $s\ge5$. Put $A=T_M$, $U=[A]_s$, $B=T_U$, $E_i=A^{[i]}B$, $E=E_s$, $C=T_E$. The first three updates give U, E and $E C$.

## A list under an unused binder

At **17237344**, $U z$ gives $K(\lambda d.d^{[s]}(A^{[s-1]}z))$. Thus U misses. In the two binders z and the unused binder the innermost seed of a numeral would have to be that unused variable. Also $E=K H$ with $H d=d^{[s]}v$ for a normalizing value v. Indeed $T_M$ visibly preserves normalization of its operand and $T_U$ normalizes on fresh variables by the same expansion of U.

Call $H d=d^{[s]}z Q_2\cdots Q_k$ safe at reserve r if it belongs to the following finite tree grammar. Every $Q_i$ is K wrapped around a safe tree at reserve r. At reserve zero z is any normalizing payload. At positive reserve z must be K wrapped around a safe tree at reserve $r-1$. More reserve implies less by induction on trees.

A safe H applied to any finite sequence of wrapped safe trees at the same reserve gives a safe tree. Indeed

$$H(K J)\,u_1\cdots u_l=J Q_2\cdots Q_k u_1\cdots u_l.$$

The first child z disappears completely. Repeating this rule strictly decreases the total number of tree nodes, since the current root disappears and no child is copied. This is the reason for distinguishing the first position.

An update on H with positive reserve r gives a safe tree or its K wrapper at reserve $r-1$. Indeed $T_H v=K(\lambda d.d^{[s]}z Q_2\cdots Q_k v)$ appends a child. Starting from z, which is already wrapped at reserve $r-1$, we can repeat this s times. In $H T_H$ the first of the remaining operands, if present, removes the outer K and the rest use the preceding scan. A wrapped state loses just its wrapper. Initially E has reserve at least $s-2$ under its wrapper, since each $A v=K(\lambda d.d^{[s]}v)$ puts one further layer in the first position. This suffices for the remaining $s-2$ moves. Neither an unwrapped tree nor its wrapper can be a numeral.

## Two interleaved towers

At **17237985**, $A=B=C=T$ throughout. Write $Z=K M$, $G_i=T^{[i]} Z$, $W_i=T^{[i]}T$. Positive levels of either tower P are strict appenders $P_i z=z Z P_{i-1}$, so for either tower Q

$$P_i M=M,\qquad P_i Z=M P_{i-1},\qquad P_i Q_j=Q_{j-1}^{[s]}P_{i-1}\quad(i,j>0).$$

Also $P_i T=P_{i-2}^{[s]} Z$ for $i\ge2$ by passing the two arguments Z and $P_{i-1}$ to T.

**The first tower.** For positive even i, $G_i G_{i-1}=G_i G_{i+1}=M$. Start with $G_2 G_1=Z^{[s]}G_1=M$. The pair rule gives the next product by repeating the preceding one on its right operand and then fixing M. Explicitly $G_i G_{i+1}=G_i^{[s]}G_{i-1}$ and $G_{i+2}G_{i+1}=G_i^{[s]}G_{i+1}$. Consequently

$$G_i^{[s]}Z=\begin{cases}M&i\text{ even},\\M G_{i-1}&i\text{ odd}.\end{cases}$$

Indeed $G_1 Z=Z$. For larger i, $G_i^{[2]}Z=(G_{i-1}^{[s]}Z)G_{i-1}$. At two this gives M. At higher even i it gives $G_{i-2}^{[s]}G_{i-1}=M$ by the neighboring products, and at odd i the first value repeats.

**The second tower.** $W_1 T=Z$, $W_1 Z=M T$, $W_1^{[2]} Z=G_s T=G_{s-2}^{[s]}Z$. For even s this last answer is M. Thus $W_1 W_2=W_1^{[s]}T=M$. The same neighboring induction, starting here, gives $W_i W_{i+1}=M$ for positive odd i. The preceding calculation of second powers now gives $W_i^{[s]} Z=M$ for odd i and $M W_{i-1}$ for even i. The first four states at even s are therefore

$$[T]_s,\quad W_s,\quad M W_{s-3},\quad M.$$

For the last step use $W_{s-3} T=M$ and $W_{s-3} M=M$ at even $s\ge6$. All intermediate states miss because they are appenders or powers whose normal forms on fresh variables have the wrong head or arity.

**Odd s.** Now $W_1^{[2]} Z=M G_{s-3}$ and $W_1(M G_{s-3})=(G_{s-3}^{[s]} Z)T=M T$. Thus $W_1^{[s]} Z=M T$ and $W_2^{[2]} Z=(M T)W_1=W_{s+1}$. A third step demands $W_2 W_{s+1}$. This forces

$$W_s^{[s]} W_1,\qquad W_s W_{2s-1},\qquad W_{s+1}W_2,\qquad W_1 W_s,\qquad W_{s-1} T=W_{s-3}^{[s]} Z.$$

Here $W_s W_1=T^{[s]}W_{s-1}=W_{2s-1}$. Strip $s-2$ pairs by $(i,j)\mapsto(j-1,i-1)$, leaving the larger index on the left. The other demands follow immediately from the pair rule.

For $i>2$, $W_i^{[2]} Z=(W_{i-1}^{[s]} Z)W_{i-1}$ forces the preceding height, so $W_{s-3}^{[s]} Z$ demands $W_2^{[3]}Z$ again. Each positive appender is strict and a head contraction starts the return. By the [head cost lemma](115-spine.md) a finite weak-head cost would decrease strictly. Already the third outer step $W_s T=W_{s-2}^{[s]} Z$ demands the same loop. Later updates cannot erase it.

## Three different ways back to a numeral

For **17237767** the operation is $T_X b c=b c(c X)$. Here is the full return schedule from $M=C_s$.

| Starting index | Moves to a numeral |
|---|---:|
| $s\equiv1\bmod3$ | 3 |
| $s\equiv0\bmod3$ or $s\equiv2\bmod6$ | 4 |
| $s\equiv5\bmod6$ | 5 |

Every new index is at least s and has the same parity. The schedule depends on the **current** index. To select a period for the next round one must use the residue of the new index.

Write N for a numeral with index at least s of s's parity and P for any such integer. Distinct occurrences may differ. Both classes are closed under the corresponding operations of numerical application and multiplication of counts. The basic identity

$$T_X^{[j]} b\,z=b z[z X]_j$$

lets us calculate entire blocks of iterations without inspecting their internal tree structure.

### First two moves

Let $F_i=A^{[i]} M$. These operators send N to N since $F_i N=M N[N M]_i$. They also send each other to N, using $F_i F_j=M F_j[F_j M]_i$ for positive i. Thus starting from any N, an even number of successive operands $F_s$ gives N and an odd number gives $[F_s]_P$. More generally this alternation holds for any operator preserving N with numerical diagonal in N.

For $i\ge3$,

$$ E_i z=z(z M)(z M U)[z M]_{i-1}. $$

On N the first two factors give N, the third is $[A]_P$. Their product is another power of A. The first of the remaining operands gives $A^{[P]}N$, and the second gives N by the basic identity. All further operands are numerical. So $E_i N$ belongs to N. The very same calculation works on E since $E M$ and $E(E M)$ are numerical. Consequently $E_i E$ belongs to N as well.

To handle the other probe U, expand

$$ E U=F_{2s}(F_s U)[F_s]_{s-1},\qquad F_s U=[A]_{s^2}[F_s]_s.$$

Applying $[A]_{s^2}$ to two copies of $F_s$ gives $F_s F_s[F_s M]_{s^2}$, numerical. Thus $F_s U$ gives N at even s and $[F_s]_P$ at odd s. Either input gives N under $F_{2s}$, since $[F_s]_P$ preserves N. The $s-1$ remaining $F_s$ arguments are even in number at odd s. At **even** s they are odd in number and the result is $[F_s]_P$. This last distinction will matter below.

In fact $E Z$ belongs to N whenever $Z M$ and $Z(Z M)$ both belong to N, by the calculation for $E_i E$. In particular $E [F_s]_P$ is numerical, so **two or more applications of E to U** always give N.

### Third move

Consider a more general source state $V=[E]_p$ with arbitrary positive p, including E itself. Put $D=T_V$, $Y=D M$. For any positive j, both $[E]_j M$ and $[E]_j V$ are numerical by the two-probe test. Indeed V sends N to N, so both $V M$ and $V(V M)$ are numerical and $E V$ is numerical. This step is essential when the right operand is itself a long power. Now

$$ Y z=M z(z V),\qquad Y N=[E]_P\quad\text{if }p=1\text{ or }p\text{ has s's parity},\qquad Y [E]_j=N.$$

Hereafter assume $p=1$ or $p\ge s$ of s's parity. The second equality uses $N V=[E]_{pt}$ for $N=C_t$. For the third, $M [E]_j$ iterates E on a numeral.

Put $W=Y U=[A]_{s^2+s}V$. This equality uses $U V=A^{[s]}V$. The formula $W z=V z[z M]_{s^2+s}$ shows $W N$ and $W V$ are numerical. Hence $Y W=M W(W V)$ is numerical as well. This gives

$$ E D=D(D M)(D M U)[D M]_{s-1}=Y W(W V)[Y]_{s-1}=N[Y]_{s-1}. $$

Supplying Y operands now has period three. For every $t\ge s$ of the right parity,

$$ C_t Y=[Y]_t,\qquad [Y]_t Y=Y^{[s+t-1]}(Y V)=[E]_P,\qquad [E]_P Y=N.$$

Indeed $Y V$ is numerical, and $s+t-1$ is odd. For the last step expand $E Y=Y(Y M)(Y M U)[Y M]_{s-1}$. Here $Y M=[E]_P$ and $Y M U$ is numerical by the two-call lemma. Thus $E Y$ is numerical or a power of E, both numerical on one further application of E.

For $V=E$ the third state is therefore numerical at residue one modulo three, a long E power at zero, and a long Y power at two. Each E, Y or positive power of them has one initial binder with a variable head. The first state U also misses, since $U b c=b c[c M]_s$ has a rigid head with at least two operands. All these forms normalize by the formulas and construction.

### Fourth and fifth moves

When the third state is $[E]_p$ at residue zero, the next state is $E^{[p-1]}(E D)$, numerical since $E D$ is a power of E on that residue. At residue two, with $p=1$ in the definition of Y, we will need

$$ E [Y]_r=N\qquad (r\ge s,\ r\equiv s\bmod2). $$

Write $Z=[Y]_r$. At even s both $Z M$ and $Z(Z M)$ are numerical and the two-probe test applies. At odd s, $Z M=[E]_P$, $Z(Z M)$ is numerical by odd iteration, and $Z M U$ is numerical. Thus $E Z=N\big[[E]_P\big]_{s-1}$, an even count of E powers supplied as operands. They pair off to give N by the preceding two-probe argument. This also proves the same statement for Y built from $[E]_p$ with p in the allowed range.

If the current state is such a $Z=[Y]_r$ at residue two, put $D'=T_Z$, $J=Y D'$. Then

$$ J=[D']_{s+1}E,\qquad J z=E z[z Z]_{s+1}. $$

The first equality uses $Y D'=M D'(D' E)$. We have $J E=N$ since $E Z=N$. On a numeral $J N=N[[Y]_P]_{s+1}$. To understand these operands, compute directly

$$[Y]_a [Y]_b=Y^{[a+sb+b-2]}(Y E).$$

At $a,b\ge s$ both having s's parity, this is numerical for even s and $[E]_P$ for odd s. Consequently at odd s the repeated operand $[Y]_P$ returns a numeral every three moves (the third uses $E [Y]_P=N$), and $3\mid s+1$. Thus J preserves N at odd s. At even s these operands give a two-cycle, so $J N=[Y]_P$ and $J [Y]_P=N$. Indeed both $E [Y]_P$ and $[Y]_P Z$ are numerical. Therefore

$$Y J=J^{[s]}(J E)=N$$

in both parities. The fourth state $Y^{[r-2]}(Y J)$ is numerical for even s and $[E]_P$ for odd s. In the latter case the fifth state is numerical since $E D$ is a long Y power and $E [Y]_r=N$, now with Y built from that long E power. This proves the schedule.

All the index calculations above are primitive recursive. Each manipulation of a fixed operator power uses a counted scan of earlier numerical operations. In order one can implement F on numerals, E on numerals and on itself, Y on numerals and E powers, then J on its alternating classes. The period reductions only eliminate counts from such scans. There is no recursive call on a newly created operator of the same kind at an uncontrolled index. A bounded number of moves per round followed by n rounds of this fixed arithmetic gives a primitive recursive bound on all scores.

## Two infinite subreductions

Both remaining sources use all binders on positive input. Thus any infinite β reduction at all, even under a binder, excludes full normalization by the [nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization). Write $\leadsto$ for exposing a subterm by forward reductions. The contexts around the subterm may be ignored. Each later S still contains the previous state. We will refute full normalization already at $E C$.

### 17237790. A tower pays for the next tower

Compare [the square at 13772493](619-diagonal.md#the-third-square-regenerates-its-own-obstruction), where the same factor multiplies the base without a second constructor.

Here $T_X b z=z X(z b)$. Write $L_i(x)=A^{[i]} x$, $Y_i=L_i(M)$ and $H_i=L_i(U)$. For any two L towers P and Q,

$$ P_i Q_j \leadsto Q_j P_{i-1}\leadsto P_{i-1}Q_{j-1}\qquad (i,j>0). $$

In particular
$$ E C=C M(C E_{s-1})\leadsto (C E_{s-1}) E\leadsto E E\leadsto E_1 B.$$

For $W_i(x)=B^{[i]}x$ at any $i>0$ we have

$$ W_i(x) U=U U(U W_{i-1}(x))=H_s L_s(W_{i-1}(x)). $$

Peeling pairs down to $H_1 L_1(z)$ with $z=W_{i-1}(x)$ exposes $L_1(z) U=Y_s L_s(z)$. Here $H_1=L_1(U)$ and the first peeling step from a left height of one exposes the right operand applied to U. When $i>1$, peel again to $Y_1 L_1(z)$. Put $q=s^{s+1}$. Then

$$Y_1 L_1(z)=L_1(z) M(L_1(z)M)=[z]_q [z]_q.$$

Indeed $L_1(z) M=M M(M z)=[z]_q$. The diagonal exposes $z [z]_q$, hence $[z]_q U$ because z is a positive B level. This contains $z U=W_{i-1}(x) U$. Thus we can always reach $Y_s L_s(x)$ starting at any $W_i(x) U$ by reducing i down to one.

The starting term $E_1 B=B M(B B)$ exposes $(B B) U=W_1(B) U$. For the infinite argument take any $x=[B]_p$ with $p\ge1$, initially $p=1$. At height two, peeling $Y_s L_s(x)$ gives, with $J=L_1(x)$,

$$Y_2 L_2(x)=[J]_q\big((Y_1 M)(Y_1 J)\big).$$

Here $Y_1 M$ is a positive numeral and $Y_1 J=[x]_q [x]_q=W_{pq}([B]_{pq})$. Call this last W tower V. The first J on a positive power of V exposes that power applied to x, hence $V x$.

Now $V x=x U(x W_{pq-1}([B]_{pq}))$. The first factor $x U=W_p(U)$ has positive height. Thus it forces a subterm

$$ (x W_{pq-1}([B]_{pq})) U=W_{p+pq-1}([B]_{pq}) U. $$

We are back at a positive W tower acting on U with the parameter p multiplied by q. Every return spends a contraction. This proves an infinite reduction without requiring any test for equality of enormous expressions.

### 17238109. A closed class of arguments feeds the fatal pair

Here $T_X b z=z b X z$. The end of the proof is short. Put $Y_i=A^{[i]}M$. For every $i>0$,

$$Y_i B=B Y_{i-1} M B=M Y_{i-1} U M B.$$

Each $Y_j$ sends $[A]_p$ to another positive power of A. For $j=0$ this is immediate. Otherwise $Y_j [A]_p=Y_{p+j-1} M [A]_p$ and $Y_{p+j-1} M$ is numerical by the [right-argument lemma](116-right.md). Thus $M Y_{i-1} U$ becomes $[A]_k$ for some $k>0$. The last two operands give **another $Y_k B$**. We only need to reach a pair of this form.

The first steps are

$$E C=C E_{s-1} M C=M E_{s-1} E M C\leadsto E_{s-1} E\leadsto E_2 B.$$

Indeed $E_i E_j$ exposes $E_j E_{i-1}$, so from $(s-1,s)$ we reach $(1,2)$ and then $(2,0)$. Now

$$E_2 B=M E_1 U M B,\qquad E_1 [A]_p=E_p M [A]_p.$$

Thus it suffices to prove $E_p M$ numerical for every positive p. The following calculation handles that one premise.

Use N for an arbitrary positive numeral. Let $Y_j(N)=A^{[j]} N$ with varying seed. Let $G_j=A^{[j]}[A]_r$ with any positive r. A Y or G **block** is any positive composition power of a positive level of the indicated tower. Powers of a numerical seed alone are numerical. A block acts by repeated single calls.

1. Y and G blocks send numerals to numerals. For Y this follows from [116](116-right.md) with the extra static M. For G at level one use $G_1 N=N [A]_r M N$, where $N[A]_r M$ is a Y level with seed M. Higher levels use the preceding level on numerals. Every Y or G block sends a power of A to a power of A. For Y the proof is the same as in the opening pair calculation with the new seed. For G use $G_j [A]_p=G_{j+p-1} M [A]_p$.
2. Products of positive Y and G blocks preserve the base of the right argument up to a composition count. For a single left level L and a right block b write $L b=b a M b$ with a the preceding level. If a has positive height, $b a$ is a power of a by induction on the sum of heights. Applying it to M gives a numeral. If a is numerical, the same numerical conclusion holds directly. If a is a power of A, then $b a$ is a power of A and $b a M$ is a positive Y level. To avoid a circular induction here, first establish the law for a Y on any Y by [116](116-right.md). Next for a Y on a G and a G on a Y use mutual induction. In the exceptional case the right argument is Y and the known Y-on-Y law applies. Finally prove G on G with the Y-on-G result available. Iterating any single left action preserves the conclusion.
3. Put $W_i=B^{[i]}N$ for arbitrary N. The rule is $W_i z=z W_{i-1} U z$. At one, W sends a numeral or a single positive Y level to a single positive Y level. Indeed $z N$ is numerical so $z N U$ iterates A. Likewise $W_1$ sends $[A]_p$ to a positive G level since $[A]_p N$ gives Y, which takes U to a power of A. A single positive G level also goes to a single positive G level by the same numerical test $z N$.
4. For $i\ge2$ the following three properties hold. $W_i$ sends a G block to a G block, a power of A to a single positive G level, and N to a numeral. Prove these together by increasing i.

For the first property, any G block b sends $W_{i-1}$ to a power of $W_{i-1}$. Indeed a single G call gives $W_{i-1} G_{j-1} M W_{i-1}$, with $W_{i-1} G_{j-1}$ a G block by induction, including when $G_0$ is a power of A. For a power of $W_{i-1}$ in the operand position, repeat that many $W_{i-1}$ calls on $G_{j-1}$. At $i-1=1$ all intermediates here are single G levels. Hence $W_i b=(b W_{i-1})U b$ first runs positive copies of $W_{i-1}$ on U, then supplies b to the resulting G block. Part 2 gives the result.

For the third property $W_i C_t=W_{i-1}^{[t]}U C_t$ is numerical by the same argument. For the second,
$$ W_i [A]_p=(A^{[p+s-1]}W_{i-1}) M U [A]_p. $$

For every $d>0$, $D_d=A^{[d]}W_{i-1}$ sends any numeral $C_t$ to a numeral since $D_d C_t=D_{d-1}^{[t]}M C_t$. At the base $D_0=W_{i-1}$ repeatedly gives a numeral, except that $W_1$ repeatedly gives a Y level, still numerical on $C_t$. It follows that the displayed product first supplies U to a numeral and then a power of A to a power of A, giving a positive G level. This completes the three inductions.

Finally $E_1 C_t=B^{[t]}M C_t$ is numerical by the W calculation even at $t=1$. Every later $E_p$ also preserves numerals since $E_p C_t=E_{p-1}^{[t]} M C_t$. This proves the premise and hence the infinite reduction.

## Scope and reproducible checks

The [recognizer](../nested617.py) allows a clock that is a product of application trees of the input and an independent seed tree. The first proof needs a clock no larger than the seed index, enforced by requiring a single clock tree occurring inside the seed tree. The second requires the seed to be the original numeral, which is also the fixed payload of Z. On the divergent odd branch of that proof only three moves are required. The two nonerasing proofs allow arbitrary additional pure input operands. All input trees are primitive recursive in n by $C_p C_q=C_{q^p}$ on positive indices and have index at least n on this tail. Therefore the successful scores have primitive recursive bounds, including any finite prefix by a constant. Taking the maximum through cutoff N gives an eventual bound below $F_\omega$ and hence below $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md).

Run **python3 -B nested617.py** and **python3 -B -m unittest test_nested617**. The first checks ranks, small responses and the neighboring-height loop arithmetic. The [tests](../test_nested617.py) check open β identities, syntax controls and a separate experiment for the three return times at seed indices 5 through 16. In that experiment large counts are replaced by small ones with the same residue modulo six. This last check is heuristic. The period proof uses the untruncated arithmetic and is independent of the experiment. No test budget determines a verdict. The arguments here are handwritten.
