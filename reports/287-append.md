# 287. When the remaining arguments are all the same function

One last 33-bit rival of the [reset program](278-reset.md) carries a stack of copies of the very function that produced the stack. It looks like a higher-order iteration. We can work out which applications really require higher-order reasoning by watching what happens at the boundary between the data and the stack.

Use full β-normalization without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $R a b=b a$, $K a b=a$. Success means the literal numeral $C_k$ up to renaming. We bound k **conditional on success**, for $n\ge3$. Then the largest such k through N obeys the same eventual bound, since any finite prefix adds at most a constant.

## The stack

`010001101000000101110100001101110` is $(\lambda b.b\,b)T$ with $T t a=t\,a\,(R t)$. Its running record is eventually below $F_{\omega\cdot r}$ for some fixed finite r in [our convention](167-landmarks.md).

Write $u[v]_j$ for u supplied with j successive arguments v. Compare the two distinct roles of T in these reductions.

$$
\begin{aligned}
T\,T\,M &= T\,M\,(R T)=M\,(R T)\,(R M)=(R M)[T]_n\\
        &= T\,M[T]_{n-1}=M\,T\,(R M)[T]_{n-2}=X_n[T]_{n-2},\\
X_0&=R M,\qquad X_{i+1}=T X_i .
\end{aligned}
$$

The first occurrence of T on the last stack therefore gives

$$
X_n T=T\,M\,(R X_0)\,(R X_1)\cdots(R X_{n-1}).
$$

Call a **datum** either a numeral of index at least two or a nonempty appender $\lambda b.b\,W_1\cdots W_l$ of previously constructed data. Write $[W_1,\ldots,W_l]$ for this appender. Then $X_i=[M,R X_0,\ldots,R X_{i-1}]$ and $T M (R X_0)=(R X_0)^{[n]}(R M)$.

Data are closed under application. Two numerals exponentiate. A numeral on an appender repeats the list. An appender on a datum supplies its entries in order. To see the recursive scan terminates, give numerals height zero and an appender one more than the maximum height of its entries. At maximum height d first deal with operands strictly below d. Scanning the operator's list now uses only smaller heights, so the result stays below d. On an operand of height d the first call in a scan uses an entry below d as its operand, the case just established. Every further call is below d. This proves closure by induction, including the direct numeral cases. Equivalently these are the marked words of [note 285](285-word-budget.md) using just numeral letters and $R W$. Charge the scan by that note, with one $R W$ per entry.

## Removing the rest of the stack

After the displayed calculation only a datum followed by $n-3$ copies of T remains. Consider the next copy, whenever there is one.

* $[A,B,\ldots] T$ gives $A B(R A)$ with any remaining entries appended. These are all data.
* $[A]T=T A$. If A is an appender, this appends $R A$ to its list. If $A=C_w$, another T gives $T A T=T^{[w]}(R A)$. This just extends an appender w times. With no T left, $T A f x=f^{[w]}(R A)\,x$ has at least two operands on f, ruling out a numeral.
* $C_w T$ with no more copies gives $T^{[w]}f\,x$ on fresh f and x. Expanding T keeps the two operands of $f\,x\,(R f)$ at the front. With another T, $C_w T T$ reduces to an application tree built solely of T. Any remaining copies still leave such a tree.

In the last case, allow the atom $R U$ for any tree U, with the unary head rule $(R U)a=a U$. The other rule is $T U a=U a(R U)$. Start a pure tree on f followed by at least one further argument, initially x. Reduce inside the closed head until the next rule uses f. A bare T gives $f\,x'\,(R f)$ where $x'$ is the next operand. An $R U$ gives $f\,U\,x'$. A partial $T U$ gives $U\,f\,(R U)\,x'$, restoring the invariant. Thus evaluation either continues forever or reaches f with at least two operands. Neither outcome is possible for a numeral.

The surviving calculations consist of word operations and counted scans on data, including the loop extending a list w times. Even w is just an integer carried by the current datum. On reaching the end with an appender the result has only one binder before a rigid head. Otherwise we read the stored numeral. These fixed loops over data have the asserted bound by note 285. We do not have to bound the number of β steps spent on unsuccessful inputs.

## The other short reductions

These are the remaining entries labelled `note-287` by [the checker](../partial33.py). Each row uses the whole source. The letters in the final column are local to the row.

| Rule | BLC | Program |
|---|---|---|
| swap | `000110010110000000010111101011010` | `(λm.m(m(λabc.acb)m))` |
| copy | `000101011000000101101011010011010` | `(λm.m(λab.bba)m(mm))` |
| zero | `000101011000000101110101010000010` | `(λm.m(λab.abb)m(λab.b))` |
| rigid | `000101100000011001011101100011010` | `(λm.m(λab.b(aa(λc.b)))m)` |
| guard | `000101100000010111011001100011010` | `(λm.m(λab.aa(b(λc.b)))m)` |
| padding | `000101100001100000000111101111010` | `(λm.m(λa.a(λbcd.ba))m)` |
| right | `000101100001100000011001110111010` | `(λm.m(λa.a(λbc.c(ba)))m)` |
| right | `000101100001100000011001111011010` | `(λm.m(λa.a(λbc.c(ab)))m)` |
| triple | `000101100001100000010111010111010` | `(λm.m(λa.a(λbc.bca))m)` |
| packet@4 | `000101100001100000010110111011010` | `(λm.m(λa.a(λbc.cab))m)` |
| demand@2 | `000101100001100001100101101101010` | `(λm.m(λa.a(λb.b(bab)))m)` |
| demand@2 | `000101100001100001011011001101010` | `(λm.m(λa.a(λb.ba(bb)))m)` |
| demand@2 | `000101100001100001010110110101010` | `(λm.m(λa.a(λb.babb))m)` |
| copy | `000101011000000101011010101101010` | `(λm.m(λab.bbba)mm)` |
| copy | `000101010110100000010110101101010` | `(λm.mm(λab.bba)mm)` |
| append | `010001101000000101110100001101110` | `(λm.m(λa.a(λbc.bc(λd.db)))(λa.am))` |

**swap.** $J a b c=a c b$ acts twice as identity on a two-binder value. $M(J^{[n]}M)$ gives $C_{n^n}$ for even n. For odd n write $A=J M$. On f and x we get $(A^{[n]} f)x=x^{[n]}(A^{[n-1]} f)$, with head x applied to an argument.

**copy.** Start at M, iterate $X' b=b b X$ or $b b b X$ for $d=n$ or $n^n$ steps, then supply $C_z$ with $z=n$ or $n^n$. The result is a positive composition power of the preceding state, since $C_z C_z$ and $C_z C_z C_z$ are positive numerals. That state sends a rigid head to a rigid head, as does each positive iterate. Thus applying the answer to f cannot expose the second binder of a numeral.

**zero.** $X' b=X b b$ iterated n times from M and applied to $Z=C_0$ gives $M Z[Z]_n$. The first $M Z$ gives Z and each next Z toggles between Z and identity. The only possible score is zero.

**rigid.** $X' b=b(X X(K b))$ has just one leading binder before a rigid head. **guard** instead uses $X' b=X X(b(K b))$. The [proof for case 66](122-guard.md) shows that the third state from M diverges on every operand and the property persists. Use a fresh f to exclude a numeral. The third state itself can still be a lambda.

**padding.** Set $T_X b=K^{[2]}(b X)$. Then $T_M^{[n]} y=K^{[n+1]}(y M)$, since each step after the first consumes one wrapper and adds two. With $U=M T_M$ the second state is $U T_U=K^{[n+3]}(M U)$. Each further update consumes one wrapper. At least five remain.

**right.** Here $T_X b=R(b X)$ or $R(X b)$. After $U=M T_M$ the next state $T_M^{[n]} T_U$ has the form $R v$. Every later step preserves that form since $(R v)T_X=T_X v$. There is just one leading binder before a rigid head.

**triple.** For $T_X b c=b c X$ use [the three-step calculation](138-three.md) before the extra probes. From any $V=C_p$ with $p\ge3$ the intermediate states satisfy $U a b=a b[V]_p$ and $W b=b V U[V]_{p-1}$. Neither is numerical. The next state is $V V U[V]_{p^2+2p-3}$. Now $V V=C_{p^p}$ and $C_q U a b=a b[V]_{pq}$. Thus one block uses only exponentiation and a counted number of applications of V to a numerical prefix. Repeating the block $\lfloor n/3\rfloor$ times is primitive recursive.

**packet and demand.** With $T_X b c=c X b$, [note 141](141-loop.md) proves the third state itself diverges at input four. The next step demands it. We recheck the coupled table. For each of the three unary constructors $B_X b=b(b X b), b X(b b), b X b b$, the [demand table](106-tables.md) places the second state at input two in the class of terms without weak head normal form. The replay requires **zero additional operands**. Divergence after applying a term to more arguments would not suffice to refute total normalization.

## Replay

Run `python3 -m unittest test_partial33` from the repository root. The tests cross-check the named sources, table verdicts and proof ledger. The unbounded stack argument is a hand proof. The stack bound and the other conditional estimates do not decide whether every rival is total.
