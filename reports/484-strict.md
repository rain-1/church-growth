# 484. The same iterator twice reaches the last step before ω·2

**The strict champion through 40 bits takes 39 bits.** One extra bit admits a second spelling with exactly the same outputs. We claim this relative to the [strict census](213-finish41.md). The growth argument for the winner itself is independent of the census.

~~~text
W t a = a t a a

000101000110100110000001010110110101010    39 bits, rank 60037474
λm.(λu.u u) (m W) m

0001000101101011001100000010101101101010   40 bits, rank 88688070
λm.(λu.u u m) (m W)
~~~

Both programs reduce to $P=\lambda m.(m\,W)(m\,W)m$. The expensive expression $m\,W$ only has to be written once. Both original census entries used the routine `carrier` proof of numericality. Neither was an open case.

Use literal Church numerals $C_n=\lambda f x.f^{[n]}x$, full β-normalization without η and the [hierarchy of note 167](167-landmarks.md). The score is the largest index returned through input n. A strict source must return a numeral on every input including zero. The corresponding unshared output size in bits is five times the index plus six. Write $p(n)$ for the index of $P\,C_n$.

For $n\ge6$,
$$
\boxed{F_{\omega+n-1}(n)<p(n)<F_{\omega+n-1}^{[2]}(n)
 < F_{\omega+n}(n)=F_{\omega\cdot2}(n).}
$$

Every other strict source through 40 bits has a record below $F_{\omega+c}$ eventually for some **fixed** finite c. This singles out both winning spellings. In particular the least strict budget to beat $F_{\omega+k}$ eventually is **39 bits** for every fixed $k\ge2$, and the least to beat $F_{\omega\cdot2}$ is **41 bits**. Use the [38-bit ceiling](84-ceiling38.md), [its two-call comparison](167-landmarks.md) and [the 41-bit witness](172-minimum.md) for the other endpoints.

## The first copy of W has a different job

Hold $M=C_n$ fixed. Define $X_0=M\,W$ and $X_{i+1}=W X_i$. The answer is $X_n M$. On numeral $C_v$ for $v\ge n\ge2$,
$$
X_1 C_v=C_v X_0 C_v C_v=(W^{[nv]} C_v) C_v .
$$
Here $W^{[nv]} C_v$ means nv applications of W to the seed $C_v$. The two multiplicities n and v multiply because $X_0$ itself is an n-fold composition. After this one step, $X_i$ has a numerical action.

Indeed define a transformation of numerical functions by
$$
B(g)(y)=y^{\,g^{[y]}(y)} .
$$
If t acts as g on numeral indices then $W t$ acts as $B(g)$. In $C_y\,t\,C_y\,C_y$, the first two operands give the y iterations, and the final numeral gives the base of the power. The seed $C_v$ acts as $g_v(y)=y^v$. Thus the exact recurrence is
$$
x_1(v)=(B^{[nv]}g_v)(v),\qquad x_{i+1}=B(x_i),\qquad p(n)=x_n(n).
$$

All calls are finite by induction on the iteration counts. At zero, $C_0 W=I$ so $I I C_0=C_0$. At one, $C_1 W=W$ by β because W is an abstraction, and $W W C_1=C_1$. This proves strictness. On the tail, increasing n or v increases the clocks and the seed or leaves them unchanged. B preserves pointwise inequalities and strictly increases increasing expansive functions at arguments at least two. Thus the tail increases and the record equals the output there.

### A two-call bound uniform in both iteration counts

Put $Dg(y)=g^{[y]}(y)$, $A(y)=F_\omega(y)=F_y(y)$. On any tail starting at $u\ge6$, take g mapping that tail into itself. If $g\le h^{[2]}$ for an increasing $h\ge F_5$, then
$$
B(g)(y)<(Dh)^{[2]}(y).
$$
Two calls of $Dh$ buy $y+h^{[y]}(y)$ calls of h. The iterations use at most $2y$ and the final power needs at most one more since $h(z)>z^z$ for $z\ge6$. This gives the inequality with room to spare. Also $B(g)>Dg$ when g is increasing and expansive.

For $y\ge v\ge n\ge6$, $F_0(y)<g_v(y)<F_5(y)$. Apply the inequalities nv times and evaluate at v. For $z=A(v)>nv+6$,
$$
A(v)\le F_{nv}(v)<x_1(v)<F_{nv+5}^{[2]}(v)< F_z(z)=A^{[2]}(v).
$$
This is a bound on the **whole function** $x_1$ on $v\ge n$. Apply the same inequalities $n-1$ more times, starting this time with $h=A$. That proves the boxed bound, since $F_{\omega+n}$ makes n calls of $F_{\omega+n-1}$.

Replacing the first $m W$ in the expanded P by $Q(m)W$ and the second by $L(m)W$ gives an infinite family. Take Q and L to be nonempty application trees of m with respective numerical indices q and l. The inner clock becomes $l(n)v$ and the outer index becomes $q(n)-1$. The upper proof still works eventually because the fixed tree l is primitive recursive and $A(v)>l(n)v+6$ uniformly for $v\ge n$ sufficiently large. [The recognizer](../strict_degree.py) `diagonal` checks the expanded syntax. This generalization concerns the tail. At one both trees are $C_1$. At zero a leaf is $C_0$ and each application of trees acts by $C_0\,t=I$, $I\,t=t$. If Q gives I, the result is $W\,(L\,W)\,C_0=I$. If Q gives $C_0$ and L gives I, the result is $W\,C_0$, a one-binder miss. Thus strictness holds exactly when **both** trees give $C_0$.

## What bounds all other answers?

Call a bound **low** here if it is eventually below some fixed $F_{\omega+c}$, c finite. A finite collection of low bounds has a common such bound. Fixed arithmetic, composition and a fixed nesting of counted loops on data preserve this property. For example, with $h=F_{\omega+c}$ an upper bound on the count, seed and one transition, $(Dh)(h(y))$ pays for the scan from size y, and $D^{[2]}h(y)$ dominates that. Use the maximum of the current data sizes and keep exact exponents. A larger fixed row absorbs all finite early answers.

We also use the [independent clock argument](300-clocks.md). A routine on integer or word data can be replaced by a new routine, via a fixed recipe with calls to its predecessor and counted loops on data. With $F_j$ bounding the previous routine, each such update costs at most a fixed number of **finite successor levels**, uniformly in j. A finite tuple works with one joint bound on all future arguments. If the number of replacements is primitive recursively bounded in the original size y, the resulting level $d(y)$ is primitive recursively bounded too, so
$$
F_{d(y)}(y)<F_{A(y)}(A(y))=A^{[2]}(y)
$$
eventually. The same applies to a square of routine entries through height $h(y)$, filled one at a time in a proved order, if h is primitive recursive. A fixed recipe on the resulting data is low. In particular, a fresh such table can be built on a new **integer** input each lap of a counted data loop. Rebuilding it with an arbitrary previous routine as a parameter on each lap would need a different argument. This is precisely where P escapes.

[The audit](../strict_degree.py) rechecks the packed 39- and 40-bit counts and exceptional ranks via [note 172](172-minimum.md). It joins the old unknowns to the [first](../results/ordinal40.csv) and [closing](../results/strict41-finish.csv) ledgers in order, by rank, case and full program. Only strict successes compete. These were the first applicable arguments on the computation host.

| Bound or case | 39 bits | 40 bits |
|---|---:|---:|
| Arithmetic and structural arguments | 7,890,390 | 14,584,408 |
| Earlier program with the same reduct | 781 | 989 |
| Exact probes | 334 | 679 |
| Cancellation | 6 | 11 |
| Data words | 1,220 | 2,862 |
| Independent clocks | 633 | 922 |
| Limited carrier | 17 | 45 |
| Integer feedback | 4 | 9 |
| Individual cases from the first ledger | 3 | 23 |
| Individual closing proofs | 7 | 40 |
| P | 1 | 1 |
| **Strict** | **7,893,396** | **14,589,989** |

### Uniform rules

* For the arithmetic group of [note 172](172-minimum.md), reconstruct exact numerical and letter-chain slots on a successful calculation. The direct evaluator, β simplifications and finite shape cycles use fixed arithmetic and data loops as in [note 53](53-ceiling.md). Stack and structural arguments use explicit counts, finite orbits, erasure, or descent to a lower block. The ordinary [depth calculation](51-depth.md) on input blocks of size y has at most quadratically many stages in y. It is low by the independent clock argument, even when used in a counted loop on data. These arguments use no iteration changing an arbitrary stored routine. The earlier-program route uses β confluence and the 38-bit ceiling.
* The [exact observations](44-observations.md) report 0, n or $n^n$ on the tail. The [balanced and double-copy arguments](89-history.md) return the indicated zero or numerical operand.
* For [data words](285-word-budget.md) we **disable map invariants throughout**. Ordinary word operations cost at most $F_{\omega+1}$. The finite proof then uses only a fixed number of successor transformations on this bound by part 1 of that budget argument. The broader `maps=True` conclusion would be too weak. The [independent clock prover](300-clocks.md) already gives a low bound. In [limited carrier](66-feedback.md) the cost in finite levels is primitive recursive because every loop replacing a map is independently bounded, including nested loops. Forward β simplification preserves outputs. For η variants we use only a conditional estimate. A literal $C_k$ with $k\ge2$ is already βη-normal, and βη confluence identifies its index as in [note 285](285-word-budget.md). Zero and one need only the constant bound one.
* The thirteen **integer feedback** sources have the form $M\,(\lambda b.b\,T\,s\,u)\,M$ with s and u each b or M. Thus on an integer b of index v we build $T^{[v]}s$ and apply it to u. On numeral functions g the six possible T operations in [the checker](../strict_degree.py) are
$$
g(y)^y,\quad g(y^y),\quad y^{g(y)},\quad B(g)(y),
\quad (B(g))^{[y]}(y),\quad (B(g))^{[n]}(y).
$$
Each costs a fixed number of finite levels. The v updates start afresh from a numerical seed of index at most $\max(n,v)$. This gives a low bound on a single integer update. The outer n iterations pass only integers.

### The 26 individual cases in the original positive ledgers

These are local case numbers in the [39](../results/39/resolutions.csv) and [40](../results/40/resolutions.csv) ledgers. Write $N=C_v$, $Z=C_0$, $I x=x$, $K a b=a$ and $R a b=b a$. A displayed update $X'$ is repeated n times unless another count is specified. We only need sufficiently large inputs.

* **39.138, 40.307, 312, 345, 710.** The three `rank-Z` tests return zero by the [right-rank rule](../rank44.py). In 710 the constructor $X\mapsto X(\lambda c.c X c)$ adds at most one [right rank](85-stacks-and-probes.md) per step. In 345 use [the square on two heights](94-pairs.md). Both tables use at most quadratically many stages in $n+2$.
* **39.3 and 40.7, 8, 80, 81, 83–87.** Starting at $K x$ the update $X'b=b(X b)$ gives $b^{[n]}x$, so 39.3 gives n. Both 7 and 8 supply I to their tower and recover x, since $X'I=X I$ for both $b(X b)$ and $b X b$. The cases 80, 81, 83, 86 and 87 have an unused first output binder and therefore index zero by strictness. In 84 and 85 the seed is $\lambda c.c f$ under that binder f. On $C_v$ this is the v-fold composition of f. The length function $l(v)$ starting at v updates respectively to $v\,l(v)$ and $l(v^v)$. Evaluate at n.
* **40.783, 884, 886, 894, 1004.** Case 783 already passed the limited carrier test and is included here as an overlap. In 783, $X' N=N(R N) X$ appends v copies of N to X. In 884, $X' N=N(R N)(N X N)$ appends them to $X^{[v]}N$. Both build numerical maps from M in $n^n$ and n updates respectively. Their final uses are a further numerical application or n appends of M. For 886, $X'b=b X I (X b b)$ from I preserves $X I=I$, so $X' N=X N N$. The last operand simplifies to $M M M$. For 894, $X'b=b X(K Z)K$ gives $X' K=X K$, hence Z from $K Z$. In 1004, $X'b=b U(K b)b$ ignores X, with $U d e=e d(K e)e$. At b=M, $U d(K M)=K M$ for every d, so $(U^{[n]}(K M)) M=M$ for $n\ge2$.
* **39.312.** $X'b=X(b b(K X))$ starts at I. The first update gives $X N=X Z=X(K X)=Z$. These persist. Indeed $X'N=X'Z=X(K X)$ and $X'(K X')=X(X(X(K X)))$.
* **40.642 and 647.** Put $Y=X(K X)$ from $X_0=K M$. In 642, $X'b=b(Y b)$ gives $Y'=X'$ since $(K X')t=X'$. On numerals this uses $y'(v)=y(v)^v$ from $Y_0=M$. In 647, $X'b=b b Y$ gives $Y'=X'Y=Y Y Y$. The last $X' M$ also just uses numerical powers.
* **40.808, 814 and 816.** On $Y N=X N N$ their updates are $N(Y N)$, $(Y N) N$ and $N Y N$, respectively, taking $Y=\lambda d.X d d$. Start at $X_0=M$ and read out $Y_n M$. The third update iterates the previous numerical function v times on v.
* **40.994.** Put $U c d=d d c(K d)d$ and $X'=X X U(K X)X$. The initial $X=K M$ is fixed for $n\ge2$. Indeed $U c(K^2 M)=K^2 M$ for arbitrary c, so $(U c')(K M)=c'^{[n]}(K^2 M)(K M)=K M$ whenever $c'=U c$. Now $X'=U^{[n]}(K X)X=X$. The final M gives M. The actual iteration count $n^n$ does not matter.

### The 47 closing proofs

Use the cases printed by `--verbose`. Here the exact strict proofs after [note 172](172-minimum.md) make a difference. For instance the wide word estimate on 39.281 by itself would be insufficient, but that program [fails at three](188-columns.md).

* **39.258, 276, 295, 347, 361, 372, 380.** The [right-base and commuting proofs](170-blocks.md) use a square through n or an ordinary numerical recurrence. The [descending stacks](188-columns.md) use heights through n. [The other three](171-races.md) give zero, n and n.
* **40.281, 584, 586, 589, 591, 828, 836, 896, 900, 910, 919, 928.** The [observation](99-observations.md) proofs each use one induction tower with a product of pure input-tree clocks. A guaranteed column can be computed given the numerical slots and power counts of its pattern. Its output carries ordinary data, including any nested constants. The finite update derivation performs fixed arithmetic and data loops with calls to the old columns. A power with a fixed shape or two-cycle outside that tower repeats the corresponding data update. Thus one tuple replacement per tower level or pair of levels suffices. For 586 and 828 [pull the iteration through](119-precompose.md) first. This retains the pure clock and uses respectively observations or a square of [levels](81-squares.md).
* **40.495, 540, 623, 740, 786, 818, 854.** The [reversal calculations](205-odd.md) use heights at most $2n+n^n$. In 540, once $2n-1$ is built, $y M y$ cannot raise the maximum. Repeating the result of a precomputed tower on numerical operands in 495 keeps the same height ceiling.
* **40.520 and 521.** The [block equations](155-blocks.md) leave M or M with n appends of M.
* **40.174, 393, 394, 648, 676, 677, 809, 812, 813, 824–827, 857, 903, 909, 995.** Use [the exact calculations in note 171](171-races.md). The identities and the ordinary numerical maps have at most n update stages. For 676 store the old integers and numerical routines $a_j$ together. Stage i computes $r_i$ by scanning the i earlier instruction groups, each a counted loop using those routines and $f_i$. It then installs $a_i$ and $f_{i+1}$ from $r_i,f_i$. Thus one stage uses a fixed nesting of data loops even though the $r_i$ have no small a priori bound. For 909 the two actions at $(i,h)$ involve $X_i$ and an S tower of height h. The first direction at $i+1$ uses the preceding stage up to height $h+1$ and ordinary S tower applications. The second direction then uses the first and smaller h at the same stage. Begin at $X_n M$. It suffices to fill $0\le i\le n$, $0\le h\le n-i$, together with the ordinary S square through $n+1$. The argument of a repeated call keeps its right base, so repetitions change counts without adding heights.
* **40.916 and 925.** In [916](194-reversals.md) the operator at stage i preserves height. A call of the earlier stage needs at most one extra height. Again a triangle suffices, here through $n^n$ stages, with ordinary reversal operations through $n^n+1$. The [shrinking stack at 925](192-double.md) also uses n stages with at most one extra wrapper on a previous-stage call.

This accounts for all strict programs at both lengths. Every nonwinning record has a fixed low bound, so the two identical moving rows eventually beat them all. The finite census admits a common eventual cutoff. We give no practical estimate for that cutoff.

## Reproduction and limits

~~~sh
python3 strict_degree.py --verbose
python3 -m unittest test_strict_degree
~~~

The [tests](../test_strict_degree.py) check both compressed sources, the small inputs, the two multipliers with W held rigid and several of the exceptional identities. The coverage run uses the prior [strict census](213-finish41.md). It checks the archive and the case split without rederiving every historical semantic label. A label denotes a published mathematical argument. This is a computer-assisted proof, with no Lean verification. It concerns a free numeral input and the eventual record of strict numeral outputs. It gives no closed-term Busy Beaver claim, unrestricted champion or bound on β steps.
