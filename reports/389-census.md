# 389. The first improvement on Melo within a family of 94,266 programs

We wanted to recover the extra two bits in [385](385-melo.md). There is a precise obstruction to doing that while preserving the operator itself.

**Class.** Consider all closed BLC terms of at most 52 bits with a literal subterm

$$
 R_r=\lambda g y.(y^{[r]} g)M,\qquad M=\lambda f x.f(f x),\quad r\ge1.
$$

The context may be *any* lambda term, including open subexpressions, erasing redexes, extra binders, arbitrary parenthesization and self-application. Literal means a subtree of the original syntax. There is no requirement that it be called. We use full β-normalization without η and the unshared BLC length of the normal form. All budgets in the following table are **at most**.

| Budget | Unique largest normalizer in this class |
|---|---|
| 47 or 48 | $(\lambda p.p\,p\,p) R_2$ |
| 49 or 50 | $(\lambda u.u\,u)(\lambda x.x(x R_1))$ |
| 51 or 52 | $(\lambda p.p\,p\,p) R_3$ |

This is a computer-assisted result with handwritten arguments. The individual comparisons in 385 have Lean proofs. The enumeration and the broader ranking rely on the checker and mathematical arguments below. In particular we have **no** argument that a 49-bit improvement must literally contain an $R_r$. Many other programs use different encodings, different operators or no Church numeral at all.

## The finite partition

[The checker](../tick_census.py) reserves one hole of cost $25+4r$. The remainder has budget n underneath d binders. A variable exists at each cost from 2 through $d+1$. A lambda consumes two bits and increases depth. An application consumes two bits, partitions the remaining cost and sends the hole to one child. A subtree containing the hole can spend zero additional bits on the hole itself. This is exhaustive by structural induction. A second disjoint operator is too expensive and none of these operators contains another. The checker verifies distinctness and closed BLC round trips. For $r=1,\ldots,6$ the counts are 86,050, 7,458, 682, 66, 8 and 2. Larger r cannot fit.

| Exact bits | Direct normal forms | Symbolic normal forms | No full normal form |
|---|---:|---:|---:|
| through 46 | 2,495 | 0 | 0 |
| 47 | 2,539 | 4 | 0 |
| 48 | 3,178 | 0 | 0 |
| 49 | 8,155 | 9 | 12 |
| 50 | 11,383 | 0 | 1 |
| 51 | 26,443 | 26 | 19 |
| 52 | 39,995 | 1 | 6 |
| **Total** | **94,188** | **40** | **38** |

The ordinary cases use a closure evaluator. It pushes operands, resolves variables in their saved environments, and consumes an argument at a binder. With no pending argument a binder introduces a fresh rigid level. At a rigid head the evaluator recursively normalizes every waiting operand in order. A rigid level is converted back to the index given by the current depth. Re-encoding counts each copy separately. The largest ordinary answer has 1,288 bits. We compared every ordinary normal form, as an entire tree, with the independent [Lambweh substitution evaluator](https://github.com/rain-1/lambweh/blob/38b9f60/normal_size.py). They agreed.

The fuel cap is only a way to select an alternative proof. Every other case must match a specific target by a finite sequence of forced head steps. The [ledger](audit385/census.txt) gives the target, contraction count and literal for each. A prefix `pad` records an unused outer binder around a closed term. It adds two bits to a normal form and preserves failure of full normalization.

## Forty symbolic normal forms

Write $T=R_1$, $P=R_2$, $Q=R_3$, $U=T T$, $V=T U$, $a_1=2$, $a_{i+1}=2^{a_i}$, $Y_i=T^{[i]} M$. Let $p$ be Melo's index and $a$ the wiki 47-bit index. Use $F_{r,j},A_r,D_{r,s}$ from [388](388-spines.md).

* `A5`, `A6` and `A33` are literal left spines of M, of the indicated lengths. Repeated numeral application gives $C_{a_j}$. `P3` gives $C_a$ and `Melo` gives $C_p$. The conclusions persist under at most two unused outer binders.
* The tags `t`, `p`, `q` number binary trees on respectively five T, four P and three Q leaves, starting at zero and ordering by the number of left leaves, then recursively by the left and right tree. Only the cases below exceed the direct evaluator's budget.

| Tag | Expression or description | Answer |
|---|---|---|
| t2, t3, t4 | T applied to a four-leaf tree | $T C_n$ with $n=a_5,a_6,a_5$ respectively |
| t5 | $U V$ | $C_{a_7}$ |
| t6 | $U (U T)$ | $C_{a_6}$ |
| t7 | $V U$ | $C_{a_6}$ |
| t8 | $(U T) U$ | $C_{a_5}$ |
| t9 | $(T V) T$ | $C_p$ |
| t10 | $(T(U T)) T$ | $C_{F_{1,3}(2)}$ |
| t11, t12, t13 | A four-leaf tree applied to T | $C_n T$ with $n=a_5,a_6,a_5$ respectively |
| p1 | $P(P P P)$ | $P C_a$ |
| p2 | $(P P)(P P)$ | $C_{F_{2,a^2}(2)}$ |
| p3 | $P(P P)P$ | smaller 51-bit program of 385 |
| p4 | $(P P P)P$ | $C_a P$ |
| q1 | $Q Q Q$ | larger 51-bit program of 385 |

Here are the reductions for the table. $U T=Y_2$, $Y_i T=Y_i M$ for positive i up to β, and $V T=V M=C_{a_6}$. So $U U=U T M=C_{a_5}$, $(U T)T=C_{a_5}$ and $U V=V T M=C_{a_7}$. Also $U(U T)=U Y_2=C_{A_1(2)}$, $V U=U U M$ and $Y_2 U=U Y_1 M=C_{A_1(1)} M=C_{a_5}$, using the same two-call reduction at index one. The next two lines use $(T V)T=(T V)M$ and $T(U T)=Y_3$. For p2 put $B=P P$. Then $B B=B(B P) M=B C_a M$, giving the row displayed. All equalities are β-conversions to terms with the stated normal form.

For any normal closed v, $R_r v$ reduces to a normal term of size $|v|+20+4r$. Each further application of $R_r$ around an open expression with one free variable occurrence also lengthens its index by one. Thus $C_n R_r$ normalizes to a term of size $4+(21+4r)n$. These two rules cover the nonnumerical entries.

**Comparing the sizes.** Put $D=A_1$. The row bound from 388 gives $A_2(x)<D^{[2]}(x)$ for $x\ge2$. Hence $a=A_2^{[2]}(2)<D^{[4]}(2)$ and the index in p2 is below $A_2(a)<D^{[6]}(2)$. Also $a_{33}<D^{[33]}(2)$ since $D(x)>2^x$, and $F_{1,3}(2)<D(3)<D^{[2]}(2)$. Melo uses $a_6/2$ calls of D from two, more than 40. The spare calls cover the linear readout factors and padding. Explicitly, one further call on $x\ge16$ exceeds $2^x>30x+40$. The padded Melo and t9 have at most $5p+8$ bits, strictly below p3 by 385. At 47 and 48 bits the only symbolic competitors to the 47-bit winner are $C_{a_5}$ and $C_{a_6}$. The strict row comparison $A_2(2)>A_1(2)=a_6$ settles those. This proves all three maxima.

## Thirty-eight failures of full normalization

Put $\Delta=\lambda x.x x$ and $\Omega=\Delta\Delta$. In the ledger, `omega` has that head and any trailing arguments. It loops. `Tomega` and `delay` are $T\Omega$ and $T(\lambda z.\Omega)$. Their variable-headed bodies demand normalization of the divergent argument. The same issue occurs in `Y` with $Y=\lambda x.T(x x)$, since $Y Y$ produces $T(Y Y)$. It creates the same obligation under one more binder forever.

The following labels are closed head loops, except for B1 and B2 where we use confluence. All displayed capital letters in this list are local to the individual cases.

* `F` and `G` use $\lambda x.T x x$ and $\lambda x.x x T$ respectively. Self-application reproduces itself with one argument appended, M or T. `G1` uses $\lambda z.T$ in place of T in the second case.
* `E` uses $E=\lambda x.x(T x)$. Its self-application reaches $E(T E)$, which reproduces itself with two extra copies of M.
* `RR` has $R=(\lambda z.\Delta)T$, so $R R\to\Delta R\to R R$.
* `loop` has $L=\lambda x.x T x$ and $K=\lambda z.L$. Then $L K\to K T K\to L K$.
* `B1` and `B2` are self-applications of $\lambda x.x((\lambda z.x)T)$ and $\lambda x.((\lambda z.x)T)x$. Both reduce to $\Omega$ by reducing under the binders first. If a normal form existed, confluence would give a normal form for $\Omega$.

The interesting case is `Z`. Let $K=\lambda z.P$ and $Z=P K$. Its initial term $Z P$ head-reduces to $Z(Z(M Z M))$. Call a term a copy if it reduces to Z in zero or more forced head steps. With any suffix of arguments, a copy applied to v forces v to the head, since $Z v\to^*v(v K)M$. Thus the two outer Zs expose $M Z M$, giving $Z(Z M)$ with a suffix.

Suppose the head is $a(b M)$ for copies a and b. Reducing a gives $(b M)((b M)K)M$. Since $b M\to^*Z M\to^*P$, let $c=(b M)K$, itself a copy. We therefore reach $P c M$, which head-reduces to $c(c(M c M))$. Exposing the innermost application as before gives $c(c M)$ with a longer suffix. The invariant recurs after a positive number of forced steps. This proves genuine weak-head divergence. None of the suffixes has to be evaluated.

## Reproduction and search boundaries

~~~sh
python3 -BO tick_census.py
PYTHONPATH=../lambweh python3 -BO tick_census.py --lambweh
~~~

Both commands print the exceptional terms, their prefix lengths and the partition. The second additionally checks every ordinary answer against Lambweh. The census includes arbitrary contexts around **one of the specified operators**. It is independent of the exploratory search below.

We also screened a much broader class of application-rooted programs containing a distinguished literal M, including those without a recognized operator. [melo_probe.cpp](../melo_probe.cpp) reserves just 16 bits and distributes the remaining budget among applications, abstractions and variables. It places two inert arguments after the program and runs a closure machine for up to 16,384 transitions. It skips a source if the marked M has not been called in the first 512 transitions. Surviving runs with at least eight calls are leads only. The two inert arguments let the probe look through two output binders. This is neither a divergence test nor an upper bound on the size of earlier returns.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic melo_probe.cpp -o /tmp/melo-probe
/tmp/melo-probe 52 >/tmp/leads.tsv 2>/tmp/counts.txt
diff -u reports/audit385/probe.txt /tmp/counts.txt
~~~

[Counts by size](audit385/probe.txt) give 58,483,002 marked contexts and 157,562 leads through 52 bits, including both 51-bit witnesses. The columns in the leads file are bits, marked calls, final stack depth, peak stack depth and BLC. The counts file gives bits, contexts and leads. Distinct ways of marking an occurrence may encode the same unmarked program. The wider search leaves many possibilities open.
