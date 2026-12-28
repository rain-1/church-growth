# 376. Three candidates below 87 bits

> **Update.** [377](377-trade.md) proves in Lean that the 83-bit twins beat the 84-bit challenger. [378](378-cross.md) settles the 86-bit comparison and orders all three finalists. The linked tables now reflect both results. The following report preserves the original two open cases.

We can vary the **whole application tree** around the operator from [the paper](../paper/README.md). We can also put a unary program at the marked position and let the rest of the tree feed its outputs back as inputs. This includes the earlier 82-bit example.

**Result for this grammar.** Among 118,676 numeral-producing sources through 83 bits, just two attain the maximum. Both reduce to the same height-four computation. Through 86 bits there are 169,489 numerical sources. Of these, 169,485 are strictly below the twins. Two further comparisons remain open.

| Bits | Body under $\lambda m$ | Input | Computation |
|---:|---|---:|---|
| 83 | `m m H m m m m` or `m (m H) m m m m` | 2 | $A_{3,2}(4,2)$ |
| 84 | `m H m m m m` | 3 | $A_{3,2}(3,3)$ |
| 86 | `m H m m m m` | 2 | $A_{3,3}(2,2)$ |

Here H is $H_{d,c}$ from the subscript of A. The 86-bit row is the three-copy relative of the 90-bit example. At 84 bits one gives up a unit of height to increase the base. We have no ordering between these three computations. Both challengers normalize.

This is a **handwritten comparison with an executable case split**. [375](375-flat.md) gives the Lean-checked lower bound for the first two rows and the strict placement theorem. There is no claim to a maximum over all BLC programs, to an exact Busy Beaver value, or even to a maximum over nonnumerical normal forms in this grammar.

## Search space and score

Evaluate closed terms by full β-normalization without η. Require a literal Church numeral $C_p=\lambda f x.f^{[p]}x$ and maximize p, equivalently $5p+6$ unshared BLC bits. Use $d\ge2$, $c\ge1$, $n\ge2$ and the ordinary argument order of [364](364-family.md).

~~~text
H = λg a₁ … a_{d−1} y. y g … g a₁ … a_{d−1} y     (c copies of g)
P = λu. u H u … u                                  (d+1 copies after H)
source = (λm. tree) Cₙ
~~~

Take every binary application tree with one marked H or one marked P and m as every other leaf. Require at least one ordinary leaf in the P case. There is no sharing discount, permutation of arguments or second marked leaf. Define $A_{d,c}(h,n)$ as the index of $X_h$ supplied d copies of $M=C_n$, where $X_0=M,\ X_{j+1}=H X_j$.

Read from the marked leaf outwards. L applies a pure numeral tree on the left. R supplies one on the right. Pure trees use $C_a C_b=_\beta C_{b^a}$ for positive indices. A block of L steps iterates the current operation with multiplicity the product of those indices, initially one. This statement concerns application to the next argument and needs no η conversion.

An H path is numerical exactly when there are at least $d+1$ R steps. For fewer, the remaining binders have the wrong head or arity by [317](317-census.md). This rules out a literal numeral without requiring a divergence verdict. For enough R steps use the typed interpretation for one copy, [315](315-hydras.md) for $c\ge d$ and [340](340-paths.md) for $c=d-1$. There is no other saturated case in budget. Later operations combine positive numerals.

A P path needs one R. Its first application evaluates a finite iterate of a positive-total program on a positive integer. With no R the result reduces to $\lambda x.P^{[r]}x$ for $r\ge1$. Unfolding these applications from the inside gives a neutral body headed by x with arguments, under just one binder. These 328 cases normalize to nonnumerals.

## Checking the counts independently

With b ordinary leaves the cost is $10+5n+|\mathrm{mark}|+4b$, where
$$
 |H|=(d^2+13d+16)/2+(c-1)(d+4),\qquad |P|=|H|+4d+10.
$$
There are $\binom{2b}{b}$ marked shapes. A sharper check counts exactly the shapes with at least k right arguments,
$$
 \boxed{\#\{R\ge k\}=\binom{2b}{b+k}.}
$$
Indeed, let $Q=z+Q^2$ count pure siblings by leaves. A path with exactly j right steps has generating series $Q^j/(1-Q)^{j+1}$, using arbitrary runs of L before, between and after them. Sum over $j\ge k$ to get $(Q/(1-Q))^k/(1-2Q)$. For coefficient extraction put $z=u(1-u)$, $Q=u$. The differential $dz=(1-2u)du$ cancels the last denominator, leaving the coefficient of $u^{b-k}$ in $(1-u)^{-b-k-1}$. This gives the claimed binomial coefficient, including zero for $k>b$.

| Mark | d | All shapes | Numerical | Below twins | Equal | Open vs twins |
|---|---:|---:|---:|---:|---:|---:|
| H | 2 | 433,752 | 165,056 | 165,056 | 0 | 0 |
| P | 2 | 1,836 | 1,518 | 1,518 | 0 | 0 |
| H | 3 | 25,893 | 2,880 | 2,876 | 2 | 2 |
| P | 3 | 32 | 22 | 22 | 0 | 0 |
| H | 4 | 1,538 | 13 | 13 | 0 | 0 |
| H | 5 | 42 | 0 | 0 | 0 | 0 |
| H | 6 | 1 | 0 | 0 | 0 | 0 |
| **Total** | | **463,094** | **169,489** | **169,485** | **2** | **2** |

The following proofs justify the routes in [short_hydras.py](../short_hydras.py). We use the notation and x-fold hierarchy of [375](375-flat.md). The common lower bound there exceeds $U^{[16]}(6)$ by an enormous margin. It is enough to put the ordinary cases under this smaller bound.

## Two useful budgets

Write $J(x)=F_{\omega^\omega}(x)$, $T=F_5(16)$ and $N=U(6)$. All pure siblings, all products of their indices in one L block, and all starting heights are less than $F_4(16)$. Indeed $n\le16$, there are at most ten ordinary leaves, and each binary operation on a running bound v costs at most $v^v<F_3(v)$. There are at most nine operations even after multiplying the trees together. In particular twice any such quantity plus ten is below T. We have $4T+10<N$ already from $U(6)\ge F_\omega(6)=F_6(6)=F_5^{[6]}(6)$.

After saturation there are at most ten ordinary power operations. Given a running upper bound $v\ge N$, either orientation of an application costs at most $v^v<U(v)$. We may therefore spend one call of U per remaining operation. All comparisons involving U use its numerical monotonicity from [174](174-third.md).

## Two arguments, arbitrary placements

Here we give the details for the largest group, `words`. At the third R, the expression is
$$
 \big((X_h^{[a]}C_b)^{[e]}C_f\big),\qquad X_0=C_g,
$$
where $h,a,e$ are the initial and next two L products. All six parameters are small under the preceding budget.

We can raise all numeral indices to T and all matched labels weakly, or delete children on the smaller side. The underlying monotonicity follows by induction on the terminating larger trace as in [342](342-projection.md), now looking back two edges. A matched zero repeats its residual parent at least as often, a matched positive copies ordered residual ancestors with ordered decrements, and a positive facing zero can expand alone and still contain it. Unmatched active leaves can move alone. Saved outer powers and the final root index preserve the order. The proof permits different positive numeral indices at distinct leaves, including a seed carried down through label decrements. Termination for $c\ge2$ follows from 315. For $c=1$ we use a typed comparison below.

For $c\ge2$ start from the uniform height $h+1$ at T. Write $M=C_T$ and $A=X_h$. The first move gives M followed by c copies of A and then two M's. Prune the prefix before the last two A's to M. Repetition and lowering the innermost A give $(A^{[T]}M) M$. The inner numeral has T children labelled h. Keep a children and a final child lowered to zero. Firing that zero gives T copies of the residual parent, of which e suffice. Hence the mixed expression is bounded by the uniform diagonal at T.

For $c=1$ the first move of the uniform computation directly yields $(A^{[T]}M) M$. Here is a typed justification of the bound. At height h the operation on functions is $W_{h-1}$ (written $T_{h-1}$ in [167](167-landmarks.md)), with bottom clock $g^x$ and higher levels obtained by iteration x times. Raising g to T increases the operation. Write $B=W_{h-1}$ at T and $f_b(x)=x^b$. On the tail $x\ge T$, $B$ dominates D and $W_h$ dominates $B^{[a+1]}$ since $a+1\le T$. Thus
$$
  (B^{[a]} f_b)^{[e]}(T)
  \le (B(B^{[a]} f_T))(T)\le(W_h f_T)(T).
$$
The original function can first be evaluated at the larger input T by numerical monotonicity, then compared on that tail. Increasing to height T gives the desired bound.

For every budgeted c, at $t\ge T$ the uniform diagonal $p_c(t)=A_{2,c}(t,t)$ satisfies
$$p_c(t)<J(4t+2).$$
For one copy use [167](167-landmarks.md). For two use [312](312-double.md), and for more use [313](313-copies.md) with $j=t-1$. In the latter bounds at most c iterations of $K=F_{\omega^j\cdot3}$ starting at $3t+1$ suffice, increasing the coefficient two to three if needed. The successor above K at $4t+2$ permits more calls. Its index is below $\omega^{4t+2}$ with multiplicities smaller than the argument, so the polynomial comparison of [311](311-words.md) applies.

This also handles feedback. For $2\le u\le t$ raising the numeral base and height gives $p_c(u)\le p_c(t)$, with the typed argument above for one copy. Since $4t+2<J(t)$, two calls of J suffice per feedback application. There are fewer than $T/2$ such applications. Finally $J^{[T]}(T)\le U(T)$ since $J=E_1(D)s$ and
$$
 E_2(D)s(T)\ge (E_1(E_1(D))s)(T)
 \ge ((E_1(D))^{[2]}s)(T)\ge J^{[T]}(T).
$$
Here $E_1\ge E_0$ and $E_1(D)\ge D$. Thus before any final powers the two-argument scores are bounded by $U(N)$.

## Three arguments with a typed interpretation

This covers `typed`, all 2,780 one-copy H sources and every multiple-copy H source with initial height one. Before the final powers the expression has the form
$$
 \left(\left((W_{h-1}^{[a]} A_b)^{[e]}g_f\right)^{[r]}\right)(v),
 \qquad A_b q=q^{[b]},\qquad g_f(x)=x^f.
$$
Here $h,a,e,r$ are the successive L products. For one copy use the exact $W_j$ of [174](174-third.md) with seed g, hence bottom clock $g^x$. For $h=1$ and c copies use just $W_0$ with the clock obtained by applying $C_x$ to c copies of $C_g$. This is a fixed tower of c exponentiations with $c\le3$. This interpretation follows by giving each R argument the next lower type. L takes composition powers at the current type. The numerical functions are strictly increasing and at least successor on $x\ge2$, and the operators are inflationary and preserve comparison on every tail.

Raise the final input to N. Write $\le_t$ for comparisons at all arguments from $t\ge N$, with identical remaining operands. The useful bound is
$$
 B\le_t C,\ C\ge D\quad\Longrightarrow\quad W_j(B)\le_t E_j^{[2]}(C).
$$
For ordinary clocks this is the comparison in 174. For the other bottom clocks the same proof works. At $x\ge t$, put $q=E_0(C)f$ and $z=q(x)$. Then $z\ge F_\omega(x)$ exceeds the clock because three powers with base at most x fit below $F_4(x)$. Therefore the original iteration is at most $(C^{[z]}f)(z)=q(z)$, which is covered by two applications of $E_0(C)$ to f since $E_0(C)\ge D$. At a successor, replace x iterations by $2x$ using the induction. The first x are bounded on the entire tail from x by $E_{j+1}(C)$, so the next x give the required second application.

Starting with $A_b\le_N D$, the first a iterations cost $2a\le N$ applications of $E_{h-1}$ and are bounded by $E_h(D)$. The next e iterations on functions are covered by $E_0(E_h(D))\le E_h^{[2]}(D)\le E_{h+1}(D)$ on the tail. Put $B=E_{h+1}(D)$. Since $g_f\le_N Bs$, the resulting function is bounded by $B^{[2]}s$. Its r iterations at N are bounded by $D(B^{[2]}s)(N)\le(B^{[3]}s)(N)$. This is at most $(E_{h+2}(D)s)(N)$ by $E_{h+1}\ge E_0$ and $N\ge3$. Since $h+2<N$ this is at most $U(N)$. This argument needs no comparison at a small input between functions known to agree only on a tail.

For `feedback` with $d=3,c=1$, the mark has length 54. At most three ordinary leaves fit. The largest initial iterate is four, the largest pure argument is 16, and at most two final powers fit. By the monotone bound $P(u)\le P(t)<U(t)$ for $2\le u\le t$, $t\ge6$ from [350](350-audit.md), starting at N gives an upper bound $U^{[7]}(6)$ even including the powers. The single numerical two-copy feedback path is just the 79-bit computation with an extra wrapper.

## The exceptional placements

Use $M=C_2$, $X=X_2$, $S=X_1$, $Z=X M M$ for the two-copy operator. At height two, five ordinary leaves give the linear 79-bit term $Z M$. Six leaves allow just one modification. The cases below exhaust the possibilities with an initial L. The two height-four spellings are the twins. All other binary-base cases are **at most height three** in output, strictly below height four by [375](375-flat.md).

* The three internal placements are precisely the middle three terms of `Placement.chain` for $n=h=r=2$. In particular $Z(Z M)$, tagged `pair`, beats $Z M$.
* Doubling one of the three arguments after X inserts $M M$ in that slot. For the first slot prune $X(X M)M M$ by lowering the inner X. For the second prune $X M Z M$ by replacing Z by $M M$. For the third prune $Z(Z M)$ by replacing $Z M$ by $M M$.
* The outer application $M(Z M)$ follows by pruning the outer Z of $Z(Z M)$. The extra final argument $Z M M$ is also covered. Expanding the outer Z and pruning gives $(Z M) M M M M M$. Each M appended to a completed numeral of index p changes p to $2^p$, so this is more than enough.
* A doubled **seed** uses $H^{[2]}(M M)$ instead of $H^{[2]}M$. Start the larger computation at height three with base two. Match each seed-dependent label j to $j+1$, preserving this offset through all positive expansions. Hold the doubled seed suspended until active. Its matching label one then has three ancestors, since marked atoms start at depth three and no move shortens a surviving depth. On operands A,B,Y it expands to $Y M M A B Y$. Drop the operator Y from $Y M$ to leave $(M M) A B Y$. Continue with the ordinary matches. Copies of suspended seeds keep their marks. This is the seed argument of [321](321-domains.md) with the same external base on both sides. More explicitly each matched step consumes a move on the larger side, and opening a suspended seed consumes a positive move there followed by pruning. Induction on the remaining larger run bounds the smaller count.

The only other initial heights above one with $d=3,c>1$ are exactly the 84- and 86-bit challengers. The program tests the cases using a capped product, which always distinguishes heights 1, 2, 3 and 4.

## The four-argument surprise

Only $(d,c)=(4,1)$ can be saturated here. There are five or six ordinary leaves, all at base two. Write $K=H_{4,1}$ and $B=K M$. The key identity is **$B M=_\beta S$**. Fixing one argument of the larger one-copy operator creates the smaller two-copy operator at height one.

With no L steps, ordinary substitution gives a pure numeral tree. The same holds for an L after all five R steps. These small trees have fewer than 16 leaves even after duplicating the final argument. Their values are below N. An initial L gives
$$
 (K B) M M M M \to M B M M M M
 \to B(B M) M M M \to M M (B M) M M M
 =_\beta (S^{[4]}M) M M.
$$
An L after the first R starts at the same $B(B M) M M M$. After the second, third or fourth R it gives the first, second or third placement of 375 with $h=1,r=2$. All these fit below height three. For the fourfold term, use `Placement.higher` with $h=1,r=4$. This settles all 13 rows without a general four-argument growth estimate.

## Replay and limitations

~~~sh
python3 short_hydras.py --output results
python3 -m unittest -v test_short_hydras
~~~

The [counts](../results/short-hydras-count.csv) group every shape by cost, arity, copies, input, mark and number of ordinary leaves. The [source ledger](../results/short-hydras-source.csv) keeps every numerical source for $d\ge3$, with BLC, body, relation to the twins and proof route. `iterations` counts the initial incoming multiplicity, capped at 65,537. For feedback it counts applications of P. `direct` means that after the initial L run precisely the required bare right arguments remain. The tests rebuild both tables, check costs and counts independently, reject malformed sources and match all five Lean literals. They do not prove the mathematical inequalities that justify the routing table.

For the next comparison there is a specific obstacle. The 84-bit term pays for three copies on each zero move throughout its run. A single extra initial height on the binary side gives more room near the start, but the placement theorem only compares computations at a common base. The 86-bit challenger changes the number of copies in a positive move as well. A comparison preserving fewer details than the entire tree may be necessary.
