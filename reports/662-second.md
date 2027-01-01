# 662. Which arguments must stay neutral?

[Checker](../second662.py) · [Tests](../test_second662.py) · [Original queue](../results/size652/race32.csv)

For rows 19–32 of the length-30 queue, **twelve programs have primitive-recursive upper bounds. The other two have no full normal form at any input $n\ge2$**, even though they return lambdas. The checker also proves primitive-recursive bounds for nine other length-30 sources, 22 at length 31 and 39 at length 32. These are counts for this checker in isolation. Other checkers can overlap.

Use the [size convention of 660](660-champions.md). Supply $C_n=\lambda fz.f^{[n]}z$ for free, take full normal-order β reduction under binders without η, count unshared BLC bits and allow finitely many missing values. A primitive-recursive size bound loses eventually to the [29-bit winner](653-exchange.md), which exceeds the Ackermann diagonal.

## The fourteen programs

Index the 62 length-30 entries in file order from one, before filtering by status. Each source is $\lambda m.m\,S$ except rows 30–32 which are $\lambda m.m\,(m\,S)$. The table specifies $S$ by its action. Write $K=\lambda uv.u$, $Kz=\lambda v.z$ for fresh $v$. The last column gives the checked bit length on input two or a dash where the proof rules out a normal form.

| Row | Update | Argument | Bits |
|---:|---|---|---:|
|19|$Sxy=y(y(xK))$|K probe|30|
|20|$Sxy=y(xx(yy))$|self-copy|–|
|21|$Sxy=y(xK\,y)$|K probe|29|
|22|$Sxy=m(\lambda c.x(cc))$|constant tail|43|
|23|$Sxy=yy(xK)$|K probe|19|
|24|$Sxy=xx(y(yy))$|self-copy|–|
|25|$Sx=m(\lambda bc.c(bx))$|reversal stack|65|
|26|$Sx=m(\lambda bc.b(xc))$|postcomposition|48|
|27|$Sx=m(\lambda bc.xcb)$|two arbitrary arguments|62|
|28|$Sx=m(\lambda bc.bxc)$|append|71|
|29|$Sx=m(\lambda b.x(Kb)x)$|one arbitrary argument|168|
|30|$Sxyz=xzx$|two arbitrary arguments|40|
|31|$Sxy=y(x(Km))$|reset|24|
|32|$Sxy=m(x(Ky))$|neutral power|376|

Take $n\ge2$. The answer is $\lambda q.X_r$ for $X_0=q$ fresh and $X_{i+1}=S X_i$. The outer count $r$ is $n$ or $n^2$. More generally the checker peels any positive number of nested clocks $A_1(A_2(\cdots(A_j S)))$. Each $A_i$ is any application tree of copies of the input. Since $C_a C_b$ normalizes to $C_{b^a}$ for positive indices, these fixed trees give primitive-recursive indices. Nesting multiplies their counts by the ordinary law of iterated iteration. The same applies to an inner clock $m$ of count $h$ in rows 22 and 25–29, 31–32, independently of $r$.

## Inferring a contract

Call a normal form **neutral** if it is a variable followed by zero or more normal arguments. Attaching further normal arguments never creates a redex. The checker handles $Sx=F_x$ and $Sx=C_h F_x$ where $F_x=\lambda b_1\ldots b_d.T$, $d\ge1$. It tries a subset of positions that must be neutral and a flag specifying whether the result must be neutral. Other positions and results must have normal forms. The implementation searches subsets of the first six positions. Larger arities keep the other positions unrestricted.

The invariant says $X_i$ meets that contract at arity $d$. It holds for $q$. To test a step, inspect the application spines in $T$.

* A neutral parameter or a variable freshly bound inside a payload can head a spine of normalizable arguments. An unrestricted parameter and the input numeral can occur alone.
* An older state $x$ may consume arguments meeting its contract. A partial application normalizes because we can supply fresh variables for the missing arguments. Indeed each positive $X_i$ exposes $d$ lambdas by unfolding the step, and $X_0$ is a variable. This reasoning retains all missing binders. A saturated call has the promised result. Extra arguments are permitted only on a neutral result.
* A lambda payload normalizes by checking its body with a fresh variable. An application's syntactic lambda head falls outside this rule.

If these checks give the promised result for $T$, the direct update preserves the invariant. For the inner iteration, $X_{i+1}b_1=F_{X_i}^{[h]}b_1$. Each intermediate result must qualify as the next first argument. With $d>1$ it exposes $d-1$ lambdas and normalizes by the same checks under those binders. The first position must therefore allow arbitrary normal forms. At $d=1$ it may require neutrality if the output is also guaranteed neutral. This extra condition prevents using a fresh variable in place of a later lambda.

For row 27, $F_x b c=x c b$ preserves the contract accepting any two normalizable arguments and returning a neutral result. Nothing requires $b$ to remain a variable. Row 29 uses one unrestricted argument. The extra $x$ in $x(Kb)x$ is safe because $x(Kb)$ is neutral. Row 30 works even with $x$ supplied to itself as its second argument.

For the size argument count syntax nodes first. Strengthen the contract with an upper bound $a_i(1+\sum_j |b_j|)$ on output nodes, using normal argument sizes. Partial applications obey the same kind of bound by adding fresh variables and binders, increasing the coefficient by at most a fixed factor. The spine rules combine linear bounds by addition and multiplication of coefficients. For a fixed body there is thus a polynomial $P$ in $a_i$ and $n$ bounding the new coefficient, including the bare state as a payload. Enlarge $P$ to absorb $d$ binders and constants. Repeating the inner step uses at most $(1+P(a_i,n))^{h+1}$ as coefficient. This gives primitive recursion in $i$ with fixed parameters $n,h$, starting from the variable bound. Substitution of the primitive-recursive clocks preserves the class. In a closed tree of $L$ nodes every index costs at most $L+2$ bits, so the BLC size stays primitive recursively bounded too.

## A stack that absorbs arbitrary height

For row 25 put $R v=\lambda c.c v$. Unrolling the inner iteration gives

$$
X_{i+1}b=R\big(X_i^{[h-1]}(b X_i)\big).
$$

The stronger invariant is that $X_i$ maps every $R^{[k]}N$, with $N$ neutral and $k\ge0$, to **exactly $i$ reversals above a neutral term**, regardless of $k$. It holds at zero. For $k=0$, $b X_i$ is neutral with a copy of the older state attached. That state itself normalizes by taking a fresh argument under its binder, or directly for $q$. For $k>0$, $b X_i=X_i(R^{[k-1]}N)$ already belongs to the class. The next $h-1\ge1$ applications each reset the height to $i$. The final reversal raises it by one. This proves the invariant, including bare-state normalization. The size calculation uses at most $h$ applications of the older linear bound and a copy of the older state, so the same primitive-recursion argument works.

## The two failures

For any application tree $Q(y)$ containing at least two leaves, all $y$, consider either

$$
Sxy=xx(Q(y))\qquad\text{or}\qquad Sxy=y(xx(Q(y))).
$$

Let $Y=X_1$. Every application tree with at least two leaves all $Y$, even with arbitrary trailing arguments, fails to normalize. For the first update its head step on $Y V_1\cdots V_k$ exposes $q q (Q(V_1))\cdots$. The required child $Q(V_1)$ is another such tree. For the second update the head step exposes $V_1(q q (Q(V_1)))\cdots$. While $V_1$ is composite repeat on its leftmost $Y$, descending into the first argument of that smaller tree. On reaching a leaf this gives $Y(q q(Q(Y)))\cdots$, then a rigid head $q q(Q(Y))\cdots$. Again a required child is such a tree. Either case forces infinitely many normal-order steps.

Now $X_i X_i$ fails even with arbitrary trailing arguments for every $i\ge1$. The base is the tree lemma. For the first update the next self-application exposes the previous one at the head. For the second it reduces to $X_{i+1}A$ with $A=X_i X_i(Q(X_{i+1}))$, then exposes $A$ at the head. Finally $X_{i+1}y$ with fresh $y$ demands the previous self-application either at the head or immediately below the rigid $y$. This proves the exclusion for every $r\ge2$.

## Remaining bounds and replay

* In rows 19, 21, 23 track $p_i=X_i K$ starting at $q K$. The updates are $K(Kp_i)$, $K(p_i K)$ and $K$ respectively. The second stabilizes after one step. Substitution under fresh $y$ yields the displayed body with $p_i$ in place of $xK$. In row 21 the only further call is $p_i y$, which either has head $q$ or peels the constant.
* In row 22 write $X_i=\lambda y.U_i$ for $i\ge1$. The first $U_1$ iterates $c\mapsto q(cc)$ on a fresh variable $h$ times under a binder, at most doubling nodes plus a constant per step. Every later $U_{i+1}$ is $\lambda z.U_i$ since the inner step is constant.
* Row 26 gives $X_{i+1}bc=b(X_i^{[h]}c)$. Thus $X_{i+1}^{[k]}b=\lambda c.b(X_i^{[hk]}c)$ for $k\ge1$. With fresh variables this bottoms out in iterating $q$ exactly $h^r$ times. Row 28 gives $X_{i+1}bc=b\,X_i\cdots X_i\,c$ with $h$ copies, another primitive recursion.
* For row 31, $X_{i+1}(K C_h)=C_h$. In row 32, $X_r y$ reduces to $r$ nested applications of $C_h$ around $q(K^{[r]}y)$, hence $h^r$ copies of this neutral operator iterated on a fresh variable under a binder. These extend [the earlier orbits](09-orbits.md).

Run `python3 -B -m unittest -v test_second662`. The tests replay the coverage, compare two evaluators at inputs zero through two on all 82 positive classifications and check the weak-head behavior of the failures. These samples test the implementation. The inductions establish the tail claims. A missed contract gives no conclusion about the program.
