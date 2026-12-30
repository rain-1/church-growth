# 533. Let the operand choose the first branch

The [61-bit hydra paper](../output/pdf/hydra-61.pdf) built a tree for the same ordinal before every call. We can save an entire index by waiting until we know the argument. Each new call builds a potentially longer tree for a smaller ordinal, tailored to that argument. This also improves the bound for the [closed 87-bit term](../REVIEW-87.md).

[Same-input threshold](537-gap.md) · [New upper bound](538-first.md) · [Replay of 533–538](533-replay.txt)

[Lean theorem for the literal program](../Church/Branch.lean) · [Lean successor and length bounds](../OrdinalBridge/Bridge/Branch.lean) · [Finite certificate generator](../hydra_branch.py) · [Independent replay](../check_buchholz.py) · [Original launch](354-launch.md) · [Staircase theorem](353-stairs.md)

## Result

~~~
H = λg a b y.y g g a b y
P = λm.m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ separately. Use full β-normalization without η. Write $p(n)$ for the index of the resulting numeral at positive inputs, $s(n)$ for the number of saved outer applications in the [tree calculation](356-reserves.md), and $L(n)$ for the least number of ordinary one-redex β-contractions on any path to a full normal form. Thus $p(n)=n^{n^{s(n)}}$.

Use [the project's Buchholz sequences](352-branches.md), $B_i=D_0 D_i0$ and $E(t)=F_{B_t}(t)$ for $t\ge2$. For $n\ge5$ set

$$
i=n-4,\qquad m=n^n,\qquad b=n^m,\qquad N=n^{b-1},\qquad f=F_{B_i}.
$$

**Theorem.** For every $2\le x\le m$,

$$
f^{[N]}(x)\ \le\ n^{s(n)}\ <\ L(n).
$$

In particular [the shift is four](../OrdinalBridge/Bridge/Branch.lean) for the diagonal comparison, $p(t+4)>E(t)$ at every $t\ge2$. Even the much smaller budget $m$ in place of $N$ yields the following bounds.

| Input | Row reached | Lower bound on the shortest path |
|---|---|---|
| 5 | $B_1=\varepsilon_0$ | Strictly more than 3,125 calls of the row starting at 3,125 |
| 6 | $B_2=\mathrm{BH}$ | Strictly more than 46,656 calls of the Bachmann–Howard row starting at 46,656 |
| 7 | $B_3=\psi_0(\Omega_3)$ | Strictly more than 823,543 calls of this row starting at 823,543 |

Here “calls” denotes function iteration in the numerical comparison. The count of β-steps exceeds the **value** of that iterate. The indices are interpreted in [Endpoint](../OrdinalBridge/Bridge/Endpoint.lean). The branch convention matters.

## 1. Why compiling a smaller ordinal helps

For $i\ge1$ the first limit rule gives

$$
B_i[x]=D_0 D_{i-1}^{[x]}1,\qquad
F_{B_i}(x)=F_{B_i[x]}(x).
$$

The repeated constructor means nesting. The final unit is $1=D_0 0$. The largest index on the right is only $i-1$. A code at ceiling $i-1$ needs raw labels up to $i$. The old direct code for $B_i$ needed $i+1$. The price of removing the highest label is a path whose length depends on $x$.

A fixed code for $B_i[x]$ would justify one request. The next request in an iteration could be much larger, and the same smaller ordinal would no longer suffice. The following **fixed five-node tree** solves that problem.

## 2. A generator for the requested code

Use $X_0=M$, $X_{j+1}=H X_j$, and $j[T_1,\ldots,T_r]$ to mean $T_r(\cdots(T_1 X_j))$. Bare numbers denote leaves. Write $S$ for the leaf 1. Let $\nu(V)$ count saves on $V M M M$. Use $\succeq$ for comparison by the [contextual projection rules](342-projection.md). In particular $\nu(M)=n^n$, $\nu(V M)=n^{\nu(V)}$, and $\nu$ respects projection.

Put $a=i+1$ and define

$$
U=a[a[a]],\qquad Q_i=i[a[a[a],S]].
$$

The outer child of $Q_i$ is $U$ with an extra last child $S$ at its root. In $Q_i V$ this spare is at depth three. Its third residual ancestor is **the operand $V$**.

**Generator lemma.** For any base $n\ge2$, index $i\ge1$, tree $V$ and $2\le x\le\nu(V)$, if $k=i+x+1\le n^{\nu(V)}$, then

$$
\nu(Q_i V)\ge F_{B_i}(x).
$$

**Proof.** Fan on the spare to leave exactly $k$ copies of $U$ under the root $i$. This is allowed by the hypothesis on $k$. Expand the last bare $a$ on the last branch. Its third ancestor is $i$ with the other branches. Retain the earlier branches only in the copy, lowering the two surviving ancestors inside the active branch to $i$. The root, these two ancestors and two decrement links give five nodes labelled $i$ followed by the copied root. Repeat inside the copy. The result has $1+5k$ consecutive nodes labelled $i$ beginning at depth one, with $V$ unchanged.

Spend these nodes as follows.

| Part | Nodes | Labels |
|---|---:|---|
| List root | 1 | 1 |
| Outer $D_0$ | $5i$ | Five each of 1 through $i$ |
| $x$ nested $D_{i-1}$ | $5x$ | $i$ throughout |
| End and preparation for return | 3 | $1[1[S]]$ |

All fit since $1+5k=1+5i+5x+5$. Trim the unused tail. Fan on the last leaf to give two bare ones as children of the first of the three end nodes. At this node keep one spare and fan on the other to leave three copies. Preserve one intact, trim two to $S$, and continue upwards. This is the [ordinary return](353-stairs.md#down-and-back), requiring only fans of size at most three. It leaves the compact unit $1[S]$ and a spare at every structural node. Remove the extra spare at the list root.

We now have a ready list for $B_i[x]$ applied to the original operand $V$. The [staircase theorem](../Church/Finite.lean) gives $\nu(Q_i V)\ge F_{B_i[x]}(x)=F_{B_i}(x)$. This proves the lemma.

At $n\ge5$ and $i=n-4$, the width condition is automatic. Indeed $i+x+1=n+x-3\le nx\le n^x$ for every $x\ge2$.

## 3. Build the generator once

More generally start with $X_h M M M$ at height $h\ge5$, base $n\ge2$, and set $i=h-4$. The following launch gives $Z M M M$ for $Z=M^{[z]}Q_i$ and any $0\le z<b$. The $M$'s in $Z$ are nested on the left of the argument, so $M^{[2]}Q_i=M(M Q_i)$.

1. Expand at depths three, four and five, deleting the copied ancestor on the first two moves. The path beginning at depth three reads $h-1,h-2,h-3,h-3,0$.
2. Fire the zero. At least two leaves of label $a=h-3$ appear at depth six. Fan on the last of them to produce **three** copies of their parent, each with at least one child. At depth four trim to $a[a[a],S,S]$.
3. Fan on the last spare at depth five. The paying operand is $M$ with $\nu(M)=n^n$, allowing $z+1\le b$ copies. Keep the first intact, lower the other $z$ to bare zeros and lower the depth-three root to $i$. The first copy retains the spare that will read the next argument.

Thus $\nu(Z)\le s$ for the initial save count $s$. Append one further $M$. By literal Church iteration,

$$
Z M =_\beta Q_i^{[n^z]}M,\qquad
\nu(Q_i^{[n^z]}M)=n^{\nu(Z)}\le n^s.
$$

For the 61-bit term take $h=n$ and $z=b-1$. Call the generator $N=n^z$ times. The initial request may be any $x\le\nu(M)=m$ with $x\ge2$. Each new operand affords the preceding guaranteed value, and each row advances its argument. Induction proves the first inequality of the theorem.

For the length bound put $u=n^s\ge m$. The [depth estimate](../OrdinalBridge/Bridge/Length.lean) gives $p(n)+3\le 2^l(1+\max(16,n+3))$ for every full normalizing path of length $l$. If $l\le u$, then for $n\ge5$ the right side is at most $2^u2^n\le4^u\le n^u=p(n)$, impossible. Finally $p(n)>u$ and one can request $x=n-4$ for each $n\ge6$, proving the shift-four comparison.

## 4. A larger successor bound

One call at $m$ already supplies request $N$. Indeed the [comparison cost](358-uniform.md) of finite row three is four, and $3<B_i$. Since $F_2(y)=y2^y$, three of the $m$ applications inside $F_3(m)$ suffice for

$$
f(m)>F_3(m)>2^{2^{2^m}}>N.
$$

For the last inequality, $\log_2 N < m n^m\le m 2^{m^2}<2^{2^m}$ since $m\ge3125$. Request $N-1$ on the next call. The $N-1$ remaining calls now give

$$
F_{B_i+1}(N-1)\le n^s<L(n).
$$

For $n\ge6$, request $N-2$ instead. After $N-2$ further calls the guarantee is $y=F_{B_i+1}(N-2)$. The last call gives $n^y<f(y)\le n^s$ by [the one-call estimate](../OrdinalBridge/Bridge/Hydra61.lean), since $i\ge2$ and $y\ge n$. Therefore $s>F_{B_i+1}(N-2)$. The successor here is $B_i+1$, distinct from $B_{i+1}$.

## 5. The three-copy function and the 87-bit closed witness

The same construction applies to the 68-bit function with three copies of $g$ in $H$. Its starting path needs one fewer preparation step and the stored branch supplies six nodes per copy. The new [linear theorem](../Church/Branch.lean) treats both cases. In particular with three copies the index is $i=n-3$ for $n\ge5$, so the 68-bit function beats $E(n-3)$ from five. This does not order the two functions at the same input.

The [closed source](../REVIEW-87.md) has height 16 and base two. Thus $i=12$, $\nu(M)=4$, $b=16$. The first request $x=3$ costs $k=12+3+1=16$, exactly the budget. The row at least doubles, so subsequent requests are at least six and $13+x\le2^x$ from there on. Take $z=15$ and obtain the following bound on the unshared BLC size of its full normal form.

$$
5\cdot2^{(F_{B_{12}})^{[32768]}(3)}+6.
$$

This is a lower bound on the same closed witness. The [previous estimate](354-launch.md#at-87-and-94-bits) used four iterations at row $B_{11}$ starting at four. To compare from a common starting value, one may also spend the first call reaching at least six and restart at four. Width 17 is affordable at the new operand, giving 32,767 iterations at $B_{12}$ from four. The latter restart is an observation about the argument. The [formal theorem](../Church/Branch.lean) uses 32,768 iterations from three. This does not order two programs from their lower bounds.

## Replay and limits

~~~sh
python3 -B hydra_branch.py
lake build Church.Branch
(cd OrdinalBridge && lake build Bridge.Branch)
~~~

The [generator](../hydra_branch.py) checks the first branch against [the ordinal recursion](../buchholz.py). The [separate replay](../check_buchholz.py) verifies the primitive edits using applications. The test makes the launch with $z=n$ at 5, 6, 7, 8 and 12 and checks the first and second branches at requests $2,n,n+1$ for each. The 87-bit examples use both $z=2$ and $z=15$. Four invalid cases must be rejected.

| First branch | Width | Raw moves | Fans | Trims |
|---|---:|---:|---:|---:|
| $B_2[6]$ | 9 | 9 | 43 | 52 |
| $B_3[7]$ | 11 | 11 | 53 | 64 |
| $B_{12}[3]$ at base two | 16 | 16 | 78 | 94 |

These are finite projections. The checker uses the fan theorem and never evaluates a vast numeral. For the unbounded proof, [BranchCode](../Church/BranchCode.lean) builds the requested ordinal code. [BranchLaunch](../Church/BranchLaunch.lean) produces the generator and turns its branches into a path. [Branch](../Church/Branch.lean) proves the iteration rule, including the 87-bit estimate. [BranchFuel](../OrdinalBridge/Bridge/BranchFuel.lean) pays for the enlarged request. [Bridge.Dynamic.hydra and shift_four](../OrdinalBridge/Bridge/Branch.lean) check the bounds on the counter, the literal output, every normalizing path and the shifted diagonal. The [depth residue obstruction](354-launch.md#why-these-particular-labels) still limits a long uniform path to label $n-4$. The new method saves one level by constructing a branch of the desired row. It does not show how to beat $E(n)$ on the same input.
