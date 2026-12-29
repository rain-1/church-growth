# 451. Transferring the wrapper calculus to longer words

**Three 57-bit programs have full normalization proofs beyond the comparison portfolio.** The same argument covers every placement of a single b at input two. At input three the launch of wrapper 136 generalizes to a family of nested blocks. The tests recover a theorem about four inner applications at 61 and 73 bits. The two results have very different scopes. This experiment supplies **no new full answer among the 68 outstanding wrappers**.

## Family and experiment

Use [427](427-composition.md), with both a and b present in w.

~~~text
Δ       = λu.u u
B       = λa b c.w[a,b;c]
X       = λx.x^[k] B
P_{k,w} = Δ X
~~~

Words act by right-nested application. Bracketed powers repeat application, other powers concatenate composition words. The source also arises by applying $G_w=\lambda n.\Delta(\lambda x.n\,x\,B)$ to the Church numeral k. The question is existence of a full β-normal form without η. Weak heads are known throughout this family.

The [script](../orbit_transfer49.py) starts from literal BLC, extracts k and w, checks exact re-encoding and the Church-input reduction, then runs two independent tests. One looks for an actual occurrence of the blocks behind [446](446-orbit.md) or their relatives. The other tries to discharge *all* readback obligations by an algorithm based on [434](434-shifts.md). Neither receives the row identifier or previous verdict as an argument.

| Panel | Sources | Matched grammar | Nested block found | Full proofs by levels |
|---|---:|---:|---:|---:|
| Remaining wrappers | 68 | 2 | 1 | 0 |
| Other wrappers in the original 150 | 82 | 2 | 0 | 0 |
| Composition family through 61 bits | 331 | 331 | 4 | 157 |
| All length-seven words at k = 2 | 126 | 126 | 0 | 7 |
| Length seven, k = 3, baaaaaa | 1 | 1 | 1 | 0 |

The first two panels overlap the third by four sources. Rows 14 and 136 match among the 68. Rows 13 and 140 match among the controls. Both controls have earlier proofs that this solver misses. The length-seven panels are a separate stress test outside the 61-bit grid. They are structured extensions of the training examples, so these fractions do not estimate success on random programs.

The reference for the grid is the union of finite calls, the segment pilot of [429](429-separator.md) and the two recursive-type runs of [432](432-semantic.md). It covers 179. Of our 157, 154 overlap and three extend the union to 182. The three are $k=2$ with **aaaba, aabaa, abaaa**. Their certificates have two scans followed by one level witness at 18, 8 and 2 respectively. On the longer k = 2 panel the seven hits are exactly the seven positions of one b. We make no priority claim relative to other methods.

## Why a single b suffices at input two

In the notation of 429, write $D(v)=B\,v$. On argument word t a B wraps t in one box. A $D(v)$ returns $w[v,t]$ by concatenation. A rigid N may have any already normalized operands. Every operand consumed by a rigid still has to normalize. A singleton represents itself and a longer word denotes its composition on a fresh variable.

Take R the rigid normalizers and H all normalizers, working modulo β-conversion as in 432. All carriers lie between R and H. Every arrow is a carrier, by testing on a fresh variable for the upper bound. Let $E(A)=A\to A$, $T_n=E^n(R)$, and put

$$
 S_0=\{u\mid \exists d\ge 0\ \forall n\gg0,\ u:T_n\to T_{n+d}\},
 \qquad S_{j+1}=E(S_j).
$$

$S_0$ is the shift carrier of 434. Composition adds shift witnesses, hence every $S_j$ is closed under composition. Whenever A is such a carrier, B takes A to $E(A)$, because both arguments in A make $w[v,t]$ a composition in A. Applying this to $T_n$ for $n\ge1$ proves $B\in S_0$ with shift one. Applying it to $S_j$ proves that B raises the level by one.

Words built from rigids and boxes with **no bare B at any depth** lie in every $S_j$. First, they lie in every sufficiently high $T_n$ by induction on box depth, so have shift zero. Then use induction on j, since a box on a member of $S_j$ belongs to $S_{j+1}$ and rigids are in every carrier.

Now take $w=a^i b a^j$, $i+j>0$, and $d=D(B)$. A box on v acts by $t\mapsto v^i t v^j$. The launch at input two gives $d^{2i} B d^{2j}$ since $X B=D(d)$ and $X(X B)=D(d)(D(d) B)$. Acting on a fresh N gives

$$
 B^{2i^2}D(V)B^{2ij},\qquad V=B^{2ij} N B^{2j^2}.
$$

Acting once more on a fresh q gives

$$
 D^{2i^2}\left(V^i D^{2ij}(q) V^j\right).
$$

Inside the outer boxes every factor belongs to $S_0$. The entire expression lies in $S_{2i^2}$. Two fresh-variable tests prove full normalization of the source. Zero powers denote omitted factors, so both edge positions are covered. This argument has no bound on i or j.

### Inferring the level without a cutoff

Under the following sufficient rules the set of possible levels of a word is empty, a singleton or all nonnegative integers. A rigid has every level. Give bare B level zero. Boxing a member at j produces a member at $j+1$, and a word with no bare B anywhere also has level zero. Composition requires a common level. Consequently all bare B leaves must have the **same box depth** for this derivation to succeed. Without any such leaves the level is free.

A second rule tries to act on a fresh rigid starting at some level j. A right-to-left traversal raises the current level at B, leaves it at N, and requires each box's payload to belong to the current level. Such a box preserves that level. If a payload forces level h after q bare B's have acted, the required starting level is exactly $h-q$. Intersecting these constraints and testing nonnegativity solves the level problem. This describes derivations in the rule system. Other semantic types could exist.

If neither proof succeeds, scan on a fresh rigid, split at every top-level N and require proofs for all distinct nonempty segments. This is sound uniformly over the normalized decorations of N by 429. A certificate records the scan tree and each terminal rule with its level. Replay uses a single-level recursion separate from the level inference. It shares the parser and scan semantics.

## How much of 136 travels?

For $k=3,w=b a^r$, let $m=3r^3$, $U=d^{3r^2}$. Here $D(v)$ acts by $t\mapsto t v^r$. We recover [431](431-combs.md) at $r=2$. In general $X B=D^3(B)$, so $X(X B)=B(D^2(B))^{3r}$. This last word acts by $t\mapsto D(t U)$. Thus the launch and the next two scans give

$$
\begin{aligned}
 W_0&=D(D(D(BU)U)U),\\
 W_1&=N[D(D(BU)U)U]^r,\\
 W_2&=N[B^m(D(BU)U)^r]^r.
\end{aligned}
$$

After a leading N continue with its suffix on a fresh neutral. Since U appends $B^m$, one $D(BU)U$ appends $J=B^{m+1}(UB)^{r-1}U$. Thus $W_3=\Phi^{[r]}(N)$ where $\Phi(t)=D^m(t J^r)$. Opening the outer m layers gives a leading neutral followed by $r^m$ copies of $\Phi^{[r-1]}(N)J^r$. The rightmost J therefore acts first on a fresh rigid.

Write $C(v)x=v(D^m x)$, $F_1=C(N)$ and $F_{j+1}=C(D(F_j))$. The action of J on N yields $D^{m+1}(F_r)$. For every even m, [433](433-mixed.md) gives $F_2\in E(S)$ for its carriers $U'=S\to R$, $S=U'\to L$, $L=(L\to H)\to R$. These names are local to this argument. The open equation is

$$
 F_{j+1}g\,h\,z =
 (F_j^{[r]}h)\big((D^{m-1}g)^{[r]}z\big).
$$

A g preserving a carrier A lifts to $D(g)$ preserving every $A\to Q$ by precomposition. An odd number of lifts therefore exchanges preservation of S and $U'$.

* Take $g\in E(S), h\in S, z\in U'$. At $j=2$ the head is in S and its operand is in $U'$. The result lies in L, proving $F_3\in E^2(S)$.
* Take $g\in E(U'), h\in E(S), z\in S$. At $j=3$ the head is in $E(S)$ and the operand in S. The result lies in S, proving $F_4:E(U')\to E^2(S)$.

This proves normalization through the fourth inner function. At $r=4,m=192$ that reaches the payload $F_r$ of the first J action. At $r=6,m=648$ two more steps precede that payload. The last arrow does not give an iteration rule for $F_4$. Even a normalizing payload alone gives no general permission to place it under arbitrarily many boxes.

The output labels distinguish three levels of evidence. **shape** records the decomposition only. **inner-four** checks the open equation and parity template for this four-function argument. **orbit** checks equality with the actual two-copy block of 431 and replays the [phase schedule](447-synthesis.md) at height 24, where 446 proves arbitrary iteration of the inner operator. That label occurs only on the original wrapper 136. None is a full verdict.

## Reproduction and limits

~~~sh
python3 -BO test_orbit_transfer49.py
python3 -BO orbit_transfer49.py > /tmp/orbit-transfer49.tsv
cmp /tmp/orbit-transfer49.tsv results/orbit-transfer49.tsv
~~~

In the [published ledger](../results/orbit-transfer49.tsv), only a nonempty proof column claims full normalization in this run. The script replays every such JSON tree. The [tests](../test_orbit_transfer49.py) also reject missing branches and altered levels. They check the two-scan identities up through seven a's and all panel counts. The reference uses the archived CSVs and the three extra segment hits recorded by 429. The segment solver runs again on the three additions.

The solver has no explicit height cutoff. The level search allows four scans, 30,000 units per word and 300,000 across visits, with the original segment machine's own limits. It skips $k>4$ and words longer than five at $k>2$. The separate nested-block test covers $1\le r\le6$. It checks the third scan directly through four and uses a linear append-and-wrap implementation through six. A miss can reflect any of these restrictions. The semantic arguments are handwritten with executable checks. No normal-form size, divergence result or new Lean verification is claimed.
