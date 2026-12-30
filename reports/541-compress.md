# 541. How many waiting siblings, how many copies of a context?

[Lean uniform comparison](../Church/Pressure.lean) · [Lean sibling threshold](../OrdinalBridge/Bridge/SiblingPressure.lean) · [Lean context threshold](../OrdinalBridge/Bridge/ContextPressure.lean) · [First threshold and budget](537-gap.md) · [Branch rules](352-branches.md)

Take the 61-bit hydra $P=\lambda m.m\,H\,m\,m\,m\,m$ with $H=\lambda g a b y.y\,g\,g\,a\,b\,y$. Supply the Church numeral $C_n=\lambda f x.f^{[n]}x$ separately. Full β-normalization without η returns a numeral of index $p(n)$ for every positive $n$. We want to know whether $p(n)$ eventually exceeds the Buchholz diagonal $E(n)=F_{B_n}(n)$, with $B_n=D_0 D_n0$ and [our fundamental sequences](352-branches.md).

The following results isolate what a *numerical* shortcut using waiting siblings or copied contexts can buy. They leave the same-input comparison for the literal program open.

## One target, three shapes

Fix $n\ge6$ and abbreviate $L=n-1$. Write $U=D_L0$, use $U^r$ for a list of $r$ consecutive copies and $D_L^{[r]}$ for $r$ nested constructors. Put

$$
\begin{aligned}
A_r &= D_0 D_L^{[r]}1,\\
T_r &= D_0 D_L^{[n-1]}(U^r),\\
C[w] &= D_L^{[n-1]}(U^{n-1},w),\\
z_0 &= 1,\qquad z_{r+1}=D_{L-1}C[z_r],\\
Y_r &= D_0 C[z_r].
\end{aligned}
$$

The comma in $C$ appends a final argument to the waiting list. All three are successive branches of the same starting notation.

| Step | What changes | Branch | Exact target at request $n$ |
|---|---|---|---|
| 1 | Nest a constructor | $B_n[r]=A_r$ | $F_{A_n}(n)=E(n)$ |
| 2 | Repeat a shortened principal | $A_n[r]=T_r$ | $F_{T_n}(n)=E(n)$ |
| 3 | Substitute a whole context | $T_n[r]=Y_r$ | $F_{Y_n}(n)=E(n)$ |

Indeed $A_n$ ends in a unit under the last $D_L$, so its parent shortens to $U$ and repeats. In $T_n$ the last $U$ has $n-1$ waiting siblings. To expand it, go up to the nearest enclosing index below $L$, which is the outer zero. The open context is exactly $C$, including the waiting siblings. All the displayed rows are legal by the branch theorem. The numerical equalities are the three limit equations. Throughout, $F_0(x)=x+1$, $F_{a+1}(x)=F_a^{[x]}(x)$ and $F_a(x)=F_{a[x]}(x)$ at limits.

**Exact cutoff.** In each row of the table, let $R_r$ be the indicated branch. Under the same budget and rules as [537](537-gap.md#an-exact-threshold), a calculation with access to all rows up to $R_r$ can exceed $E(n)$ if and only if $r\ge n$. At $r<n$ every such calculation stays strictly below the target. At $r=n$ two calls of the fixed row suffice.

Thus $n-1$ nested constructors can work if the last one carries **$n$ terminal siblings**. We can reduce that list to $n-1$ waiting siblings by replacing the final one with **$n$ nested copies of the context**. The second and third cutoffs concern the indicated row ceilings. They impose no general lower bound on the number of siblings in a raw lambda term.

## A sharper measure of comparison cost

The old [uniform charge](358-uniform.md) uses binary tree height, counting both moving down an argument and walking along a list. A list of $n-1$ identical terms at the bottom of a spine of $n-1$ constructors is already expensive by that test. But the two kinds of branch inspect different features of a competitor.

For a formal list $d$ and an index $u$, put $\ell_u(0)=0$ and take $\ell_u(d)$ for a nonempty list to be the maximum over its summands $D_i b$ of

$$
\begin{cases}
1+\ell_u(b) & i=u,\\
\max(1,\ell_u(b)) & i>u,\\
1 & i<u.
\end{cases}
$$

At every list, require each run of identical consecutive summands to have length **less than** $n$. At every principal $D_v b$, require $\ell_u(b)\le n$ for every $u\ge v$. Call these conditions `Fits n`. The test only needs indices up to the largest one in the notation, since higher bands have load at most one.

**Comparison theorem.** For legal countable $d<a$, $n\ge2$ and `Fits n` on $d$,

$$
F_d(n)<F_a(n).
$$

If $a$ is a limit, we have the stronger notation comparison $d<a[n]$. Both statements are checked in [Pressure](../Church/Pressure.lean).

**Proof.** At a repeat branch, the next principal of the competitor is at most the shortened one. If it is smaller, the comparison is over. Otherwise consume one identical principal on each side. The competitor must run out of matches before the $n$ copies are exhausted. Ordered summands guarantee that any next principal is smaller.

At a collapse, compare the competing argument $b'$ with $K[D_{u+1}0]$, where $K$ has only enclosing indices above $u$. If the competitor loses before the hole, one seed iteration suffices. If its leading principal at the hole has index below $u$, the same conclusion holds. The only other possibility is that it starts there with $D_u e$. In that case $e$ is a visible argument of $b'$ and

$$
\ell_u(e)<\ell_u(b').
$$

Going past earlier siblings takes a maximum. Passing through higher indices cannot decrease the available load. The match at the hole costs exactly one from that load. Legality keeps $e$ below the original open argument. All its visible arguments also lie below the original open argument, so continue recursively. At load zero the competitor is empty and loses even to the initial seed. Common prefixes and surrounding constructors preserve the strict comparison.

Induction on $a$ now proves the numerical result. At a limit descend to $a[n]$. At a successor $a=b+1$, use $d\le b$ and the fact that $n\ge2$ iterations of the advancing row $F_b$ strictly exceed one. This proof assumes no monotonicity in the numerical argument.

## An example at six

At $n=6$ the second cutoff uses $L=5$. The losing ceiling is a spine of five $D_5$ constructors under an outer $D_0$, ending in five identical $D_5 0$ siblings. Adding two ordinal successors gives the competitor

$$
T_5+2=(D_0D_5^{[5]}(U^5),1,1).
$$

The old charge of this expression is ten. The new check sees a longest run of five and a largest argument load of six, so gives $F_{T_5+2}(6)<E(6)$. Changing the five identical siblings to six makes the row itself hit $E(6)$.

At the next cutoff the competitor $Y_5+2$ has binary argument nesting **66**. Five copies of the context hang under $D_4$ constructors inside the original context. Every copy has a spine of five $D_5$ constructors and a waiting list containing five $D_5 0$ siblings. The same test still sees maximum run five and maximum argument load six. A sixth copied context makes the row hit $E(6)$ exactly.

## Why this scales

For $T_{n-1}+2$ there are at most $n-1$ equal siblings anywhere, and the outer $D_0$ argument has principal depth $n$. The extra two units do not extend the run of the first principal, since that principal is greater than one. Thus the restrictions hold.

For $Y_r+2$ with $r<n$ each waiting list has $n-1$ copies of $U$ followed by a strictly lower-indexed term. Two rules explain the bounded load.

* At index $L$, one copy of $C$ costs at most $n$. The spine costs $n-1$ and the siblings cost one. The $D_{L-1}$ at the exit hides the next copy from this test.
* At index $L-1$, passing through an entire $C$ preserves any positive load. Only the separating $D_{L-1}$ constructors add units. The seed costs one. The total is $r+1\le n$.

Higher indices have load at most one. Lower ones cost at most one in each argument, since the constructors encountered until the seed have larger indices. These bounds apply equally to all inner argument lists. This proves `Fits n`.

Both rows have the form $D_0 b$ with $b$ starting at index $L<n$. Even after appending the two units they lie below $B_n$. By the comparison theorem,

$$
F_{T_{n-1}+2}(n)<E(n),\qquad F_{Y_{n-1}+2}(n)<E(n).
$$

The plus two in these inequalities means two **ordinal successors** of the whole row. This is stronger than allowing two extra calls.

## Why adaptive calls cannot fill the gap

Here are the rules of `Reset.Calc`. Write $c=A_{n-1}$ and $G=F_{c+1}^{[n-2]}(n)$. Start at any natural value at most $G$ and make at most $G$ moves. At current value $x$ we may take any value up to $x^x$. Alternatively choose a countable legal row $d$ up to the allowed ceiling, and a request $2\le t\le x$, and take any value up to $F_d(t)$. The number of principal constructors of $d$, plus two, may be as large as $\max(G,x)$.

Take $a=T_{n-1}$ or $a=Y_{n-1}$. These two caps satisfy $c+2<T_{n-1}<Y_{n-1}$. At the first inequality compare the unit at the bottom of the spine with the first $U$. At the second compare the waiting list with that same list extended by a last child.

The [old charge](358-uniform.md) of $c+2$ is $n$, hence $F_{c+2}(n)<F_a(n)$. This gives two spare iterations of the nonzero row $F_{c+1}$ beyond $G$, so $2G\le F_a(n)$. Put $y=F_{a+1}(n)\ge2G$.

Whenever the simulation has at least $\max(G,x)$ available, two calls of $F_a$ cover any permitted move at $x$. This is the [two-call argument](537-gap.md#spending-the-budget), using $B_2<a$ to cover powers. Thus the result is bounded by

$$
F_a^{[2G]}(y)\le F_{a+1}(y)
=F_{a+1}^{[2]}(n)\le F_{a+2}(n)<E(n).
$$

Every $r<n$ gives a ceiling no larger than the corresponding $a$. Conversely for $r\ge n$ we may call the row at $r=n$ twice, starting at $n$. Its first value is $E(n)$ and its second is strictly greater. The winning notations $T_n$ and $Y_n$ have respectively $2n$ and $2n^2+n$ principal constructors. Both counts plus two fit in $n^n\le G$.

## What this says about the hydra

There are now two additional sufficient numerical targets. The [save-count argument](533-branch.md) needs only one successful simulation of $T_n$ or $Y_n$ at request $n$ if the final exponential is still available. A method that merely repeats computations at the smaller ceiling $Y_{n-1}$, subject to the budget, cannot bridge the gap. That ceiling **already exceeds** the losing sibling ceiling $T_{n-1}$ and the losing first branch $A_{n-1}$.

We have not compiled either winning notation into a projection of the 61-bit source at the same input. A proof using another representation, more calls, larger row descriptions or different numerical operations lies outside the obstruction. The cutoff is sharp for this calculus.

## Replay

~~~sh
lake build Church.Pressure
cd OrdinalBridge
lake build Bridge.SiblingPressure Bridge.ContextPressure
lake env leanchecker Bridge.ContextPressure
~~~

[Pressure](../Church/Pressure.lean) checks the general comparison. [SiblingPressure](../OrdinalBridge/Bridge/SiblingPressure.lean) and [ContextPressure](../OrdinalBridge/Bridge/ContextPressure.lean) each prove `shape`, `hit`, `one_less`, `ceiling` and `threshold`. In particular both new adaptive cutoffs use the original budget and inductive calculation rules of [Reset](../OrdinalBridge/Bridge/Reset.lean). No astronomical numeral is constructed.
