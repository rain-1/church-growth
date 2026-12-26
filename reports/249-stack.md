# Two stacks that count modulo n + 1

In [the new ledger](../results/strict42-round3.csv), 42-bit rows 113 and 287 both run a counter of period $n+1$. Row 287 always lands exactly one step before its reset. Row 113 misses its target for the first time at five and then fails on every larger odd input.

Write $M=C_n=\lambda f x.f^{[n]}x$, $K x y=x$, $I x=x$, $Z=K I=C_0$, $R x y=y x$. Brackets denote composition powers. Use full β-normalization up to α-renaming, without η. The [stack prover](../stack_round42.py) certifies 14 positive results and one negative result among 94 open sources at 42 bits. It directly checks zero and one before a positive verdict. The following arguments use $n\ge2$.

Numerical letters stand for application trees over M, all numerals of index at least n with n's parity by exponentiation. Each nested iterator multiplies the count. Write $K^{[j]}a$ for j ignored arguments above a. A positive numeral preserves any nonempty constant stack when applied to it. A constant stack acting on any argument loses one layer.

## The exact domain of row 113

The general update is $H a=a^{[m]}K$, starting at $C_p$. The final operation after d updates applies the state to I. Here $m,p,d\ge2$.

* At step one the state is the operator $K^{[p^m]}$. Each copy of $C_p$ multiplies the composition length by p.
* At step two the state is $K^{[m p^m]}K$. Each update from a positive stack over K removes exactly one wrapper since any positive power of that constant acts like the constant itself.
* At step $t=2+m p^m$ we reach K. The next update gives $K^{[m]}K$, so the period thereafter is $m+1$.

The answer is a Church numeral exactly if $d\ge t$ and $d-t$ is divisible by $m+1$. Indeed $K I=Z$. At positive depth j the answer is $K^{[j-1]}K$, which either has too many binders or is K itself, whose first variable has no operand. These are all normal forms.

Row 113 has $p=m=n$ and $d=(n^n)^n$. Thus $d\ge t$ for every $n\ge2$. Reducing modulo $n+1$ gives

$$
d-t\equiv (-1)^{n^2}-2-(-1)^{n+1}
=\begin{cases}0&n\ \text{even},\\-4&n\ \text{odd}.\end{cases}
$$

Three passes because four divides four. At five the position is two steps after K, leaving four wrappers over K. The final I leaves **five outer binders**. Direct reduction gives zero at zero and one. The exact numerical domain is the even inputs together with 1 and 3. The generic negative test searches inputs 2 through 10 with bounded exact arithmetic. It only uses the witness at five for this row.

## The same period with a different phase

For $G a=a(a K Y)$ with Y either a or M, $G M=K^{[n]}M$. Every further application pops a wrapper until M returns. Starting at $K M$ costs one step to reach M. Starting at I with $Y=M$ costs two. Row 261 uses the first start, row 287 the second. Both have $n^2$ updates. Since $n^2\equiv1\bmod(n+1)$, the first finishes on M, the second on $K M$. A final M gives respectively $M M$ and M.

More generally for $n^k$ updates and delay e, compute $r=(-1)^k-e$. If $r\le0$, at most $-r$ wrappers remain, since the current position is r modulo $n+1$. At least that many numerical operands suffice.

## Losing a letter or a wrapper

* **Row 114.** Take $P=C_p$ as both seed and clock. For a fixed numerical T use $H a b=a(a(R T)(K b))$. The first update is $b\mapsto P(b\,T\cdots T)$ with $p-1$ copies of T, since the first append removes the constant binder. Whenever at least one T remains, the state on $R T$ is numerical, as $(R T)T=T T$. It therefore preserves $K b$. The state on $K b$ removes one T. After p updates we have $\lambda b.P b=P$ by β-conversion.
* **Row 121.** Put $L_a b=b a b$ and $H a=a L_a(a K)$. At $a=C_p$ the starting operator $K^{[p]}$ after one L becomes $K^{[p-1]}a$. Later L steps remove two layers when possible. At depth one $L_a(K a)=a(K a)=K a$. At depth zero $L_a a=a a a$ is numerical, and L preserves numericality thereafter. For odd p this gives a numeral, for even p it gives $K a$. In the even case $H(K a)=a a$. All new numerals retain input parity, so an even clock pairs the even case perfectly.
* **Row 168.** From $C_p$ iterate $a\mapsto a a K I$ at least $p^p$ times. The final I in the update may also be a numerical letter on I. Step one gives $K^{[p^p]}I$. At depth at least three, three layers disappear. At depth two the result is I, at one it is Z, and I goes to Z, which is fixed. With $p^p\ge4$ the remaining $p^p-1$ steps suffice. The checker requires the count to contain $C_p C_p$ as a factor.
* **Row 235.** Starting at K, $a\mapsto a^{[k]}P$ pushes k constants over the numerical letter P, then pops one per step. At step k one final operand suffices.
* **Row 354.** Let $X_0=C_p$ and $X_{i+1}b=b X_i b K Z$. Then $X_{i+1} K Z=X_i K Z Z$. The initial $X_0 K Z$ is $K^{[p]}Z$. The p added operands remove exactly p wrappers.

## Two alternating states

For row 339, $H a b=a K b$ from M is equivalent to appending K at every step. Indeed each resulting operator has a lambda head, justifying the extra binder by β. Step one gives $K^{[n]}$, step two $K^{[n]}K$, step $n+2$ gives K. The subsequent states alternate between K and $K K$. A product of homogeneous clocks of size at least $n^2$ has n's parity, so it ends at K. Two or more numerical operands suffice.

Row 334 uses $H a b=a K b b$. For k updates, the first subsequent numerical operand P gives $M K$ followed by $2(k-1)$ copies of K and two copies of P. The operator $M K=K^{[n]}$ reaches K after $n+1$ copies of K. Short by one, it is $K K$. These cases cover $k\ge n$ since $2(n-1)\ge n$. Beyond that point the same alternation applies. Three numerical arguments cover either state, counting both inserted copies of P.

## Descending groups of operands

For rows 274 and 328 take $H a b=a(K b)b W$, with W a nonempty word of I and Z. Start at I or a numerical letter. After k steps apply to a numerical P. The initial result of the seed on $K^{[k]}P$ is that very stack. It receives groups $K^{[s]}P,W$ for $s=k-1,\ldots,0$. Before group s the depth is at most $s+1$, over I or a positive numeral. The first operand leaves depth at most s, either by popping or by returning the supplied stack up to a change of bottom. W leaves depth at most $\max(1,s-1)$. This suffices at the next group. At zero the first operand leaves I or a numeral. Both act identically on the first letter of W. Fold W exactly using $I x=x$ and $Z x=I$. Accept a final Z, or I followed by one or more numerical arguments.

Row 276 uses $X_0=I$, $X_{i+1}b=X_i(G b)X_i$, where $G b c=b(K c)$. Unwinding gives $X_k P=(G^{[k]}P)I X_1\cdots X_{k-1}$. This starts at $P(K^{[k]}I)=K^{[k]}I$. The remaining $k-1$ arguments leave exactly Z, independently of their own behavior.

## The two probes in row 272

Take $X_0=I$, $T_i=K(C_p X_i)$ and $X_{i+1} b=b X_i T_i$. Then $T_0=Z$ and for $i>0$,

$$X_i T_j=X_j^{[p]}T_{i-1},\qquad X_i T_0=T_{i-1}.$$

We claim $X_i^{[p]}T_i=T_0$ for every i. The base is immediate. The preceding case gives $X_i T_{i-1}=T_0$. Thus $X_i$ interchanges $T_0$ and $T_{i-1}$, possibly identical. Since $X_i T_i=X_i^{[p]}T_{i-1}$, the required value is $X_i^{[2p-1]}T_{i-1}=T_0$. For a final numeral $C_q$ with $q\equiv p\bmod2$, the same argument gives $X_{i+1} C_q=X_i^{[q]}T_i=T_0$, since the state after the first step is on the two-cycle. This proof uses two probes at every index, without computing the full table of pairs.

Row 277 instead uses $X_{i+1}b=b(X_i(K(K X_i)))b$. At zero the inner value is $K(K I)$. At positive i, $X_i(K(K X_i))=X_i$ by discarding two operands. Thus $X_1 C_p=Z$, every $X_i$ for $i>0$ sends Z to Z, and $X_{i+1} C_p=X_i^{[p]} C_p=Z$ by induction.

## Replay

Run `python3 -m unittest test_round42` and `python3 census42_round3.py --transfer`. The clock comparisons and syntactic checks are sufficient tests. Unrecognized syntax, unsupported stack arithmetic or a bounded search without a witness gives no decision. The proofs are handwritten.
