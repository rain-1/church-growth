# How many operands remain?

A numeral can denote a huge number of operations. At 42 bits we can sometimes compare two such computations by factoring the counts and charging just **one unit per operand**. The resulting [prover](../supply42.py) recognizes 36 of the [incoming 214 programs](../results/strict42-next.csv), 34 of them unique to this procedure in this pass.

Write $M=C_n=\lambda f x.f^{[n]}x$, $I x=x$, $K x y=x$, $R x y=y x$. Brackets denote composition powers. Every accepted program gives a literal Church numeral on **all** Church inputs under full β-normalization without η. Direct checks on the original program handle 0 and 1. Henceforth $n\ge2$. A homogeneous application tree in M is a numeral of index at least two by $C_p C_q=C_{q^p}$. Call these trees clocks when used for iteration. Nesting multiplies their indices. Multiset inclusion of factors proves the required inequalities. A bare factor contributes at least two.

## A rank shared by several constructors

A value at height zero is I or a numeral of index at least two. Given a value v of height d, allow the following at height $d+1$.

* A constant $K v$.
* Any positive composition power of $Q_r(v)$ where $Q_r(v)b=b^{[r]}v$ for a fixed positive integer r. In particular $Q_1(v)=R v$.

A value is pure when no I occurs among the leaves of its construction. Application of two such values has a representation satisfying

$$d(A B)\le\max(d(A)-1,d(B)).$$

If the operator has positive height the **maximum of the two heights strictly decreases**. Purity is preserved when both inputs are pure.

Here is a two-stage induction to cover the powers. At height zero use the identity law, numeral arithmetic and $C_p I=I$. More generally a numeral applied to a constant preserves it and applied to a composition power multiplies the count. At a new maximum h first take a left operand of height h and right operand b of smaller height. Constants immediately return their payload. For $Q_r(v)$ every application of b to the intermediate state from v is below h by the previous induction. Further copies work by the same reasoning. Second, take a positive left operand of height at most h and a right operand b of height h. Now $b^{[r]}v$ stays below h by the first stage. Further copies on this smaller result use either the first stage or the previous induction. This proves both estimates including the equal-height case.

An operand of height zero therefore removes at least one unit of positive height. A right-associated repetition $a(a(\cdots a))$ with at least two occurrences does too, since each application of the original positive-height a to a result below its height stays below it. A pure answer of height zero is numerical. If I remains possible, one **extra** numerical operand after reaching zero suffices.

## Spending a numerical budget

Suppose a tower starts at height d and takes h constructor steps of the form $v\mapsto Q_r(v)$. A loop appends a word W of length l of height-zero operands k times, $k\ge h$. Include any explicit operands before and after the loop. Beyond h we have at least

$$\#\text{explicit}+2(l-1)$$

units, since $k\ge2$. If the first operand enters the tower by supplying its seed, subtract one. Compare this surplus to d, reserving a final numerical operand if needed. These are `append-budget` and `enter-budget`. The diagonal version instead repeats a right-associated self-application. It requires purity and enough explicit operands for d.

An operand can also bring the loop itself. The first call of $Q_r(v)$ invokes the supplied map on v, already one level below the top. A powered diagonal with $k\ge h$ suffices for pure seeds of height at most one. A powered single append supplies k operands to v, saving one level relative to the original estimate, with the same final-purity test. Further iterations of the supplied map preserve height zero, and preserve numericality for a pure alphabet. These are `argument-diagonal` and `argument-append`.

Three useful variations are immediate.

* On entering $K^{[k]}$ with a first numeral, the remaining $k-1$ appends and one further operand suffice.
* For $B a b=a b\cdots b$ with $l\ge2$ copies of b, $B^{[k]}(R^{[h]})N$ gives $R^{[h]}N$ followed by $k(l-1)$ copies of N. Thus $k\ge h$ suffices. Row 212 uses $k=h=n$.
* For $B a b=b\,W\,a$ where the fixed operand list W consists of I and positive numerals and ends in I, $B a N=a$ on any positive numeral N. Indeed $N\,W=I$. Every such append removes one layer. This handles rows 40 and 202, the latter using its first operand to set up the tower.

## Allow the argument to change

Let $B_j=R^{[j]}P$ with P a positive numeral or I. For a sequence of maps $A_i$ started at an identity or positive numeral, prove

$$d(A_i B_j)\le j\quad(j>0),\qquad d(A_i B_0)\le e.$$

The seed satisfies the first estimate. For the successor, `opening` reads an expression built from $b=B_j$, I, numerical trees, applications and the recursive call $A_i(R b)$. At positive j it stores an offset u meaning height at most $j+u$. The variable has offset 0, fixed leaves −1, and the recursive call +1 by induction at $j+1$. Application combines offsets by $\max(u-1,v)$. For the literal operator b use the sharper $\max(-1,v-1)$ because $B_j Y=Y B_{j-1}$. Accept a positive-j bound only if the resulting offset is at most zero. At $j=0$ redo the arithmetic with ordinary heights, giving e. The recursive call is still at positive height. The resulting e applies from the **first** update.

Purity for a numerical P starts even at an identity seed, since $I B_j=B_j$. Exclude explicit identity leaves in the update for this conclusion. A pure map with $e=0$ can itself be iterated arbitrarily from a positive numeral. Otherwise require sufficient final operands as above. Rows 153, 230 and 286 use

$$A_{i+1}b=A_i(R b)b,\qquad A_0=I.$$

In row 271 the result is wrapped by b. Row 273 appends $b b$ in place of b. Row 278 instead uses $b(A_i(R b))b$. The same offset check handles all of them.

## Cancellation and restart

For $X_h(P)=R^{[h]}P$, equal levels cancel in pairs by $X_h(P)X_h(T)=X_h(T)X_{h-1}(P)=X_{h-1}(P)X_{h-1}(T)$. The two swaps preserve the original order, giving $P T$ even at odd h. With P equal to I and T numerical this still works. Reversing the seeds would give $T I=I$.

For $X=X_h(P)$ with numerical P, $X(K X)X=X X$. The probe $X(\lambda a.a(K a)a)$ gives the same self-pair one level lower when $h\ge2$. For row 67 write $X=X_n(M)$. Then

$$X(R X)X=X_{n-1}(M)X X=M(R M)X,$$

where cancellation of the unequal-height pair leaves one reversal. This gives n appends of M, exactly the budget needed. Finally $L a=a R a$ or $L a=a R P$ sends a numeral to a tower. The update $a\mapsto (L a)(L a)$ immediately cancels it. Row 120 iterates such a restart.

## An exact reset at row 129

Let $G b=b K b$. Starting from $C_m$, the state is always $K^{[j]}C_m$. Height zero jumps to m, one stays at one and larger heights subtract two. Thus m numerical appends after any number of G steps suffice. Rows 41 and 203 exploit this bound.

Row 129 needs the exact position. It applies $H a=a G M a$ n times from M.

* For odd $n\ge3$, $G^{[n]}M=K M$, so $H M=M$.
* For $n=2p\ge4$ the height cycle has period $p+1$. After $2p$ steps its position is $p-1$, giving height four. Hence $H M=K^{[3]}M$. The next H consumes all three wrappers and restores M. There are an even number of updates.
* For $n=2$ the cycle has period two. Thus $H M=M M=C_4$ and $H C_4=M C_4$ is numerical.

This proves the last case without treating a count of n steps as interchangeable with a generic long run.

## Check

Run `python3 -m unittest test_census42_next.Applications.test_supply` and `python3 census42_next.py --transfer`. The estimates are sufficient conditions. A positive residual upper bound gives no negative decision. All proofs are handwritten.
