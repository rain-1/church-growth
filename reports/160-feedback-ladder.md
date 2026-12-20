# Four bits beat any fixed seed tree

[The exposition](159-fast-growers.md) ends by making the 37-bit champion itself the step of an iteration. Here we prove that one more feedback level eventually beats **every fixed seed tree** at the preceding level. This gives a comparison algorithm for an infinite family.

## Syntax and scope

Apply a closed program to each Church numeral starting at zero. Use full β-normalization without η. Only the program counts toward the bit budget. Require a numeral on every input, and compare the largest unshared BLC output size through input $N$ for all sufficiently large $N$. The score for index $y$ is $5y+6$.

For a nonempty binary application tree $Q$ with every leaf the variable $a$, set

```text
V_Q t a = a t Q(a) a

H_0,Q = (λb. b b) V_Q
H_1,Q = (λb. b (b b)) V_Q
H_2,Q = (λb. b (b (b b))) V_Q
```

Continue the right-associated chain, adding one copy of b per level. The source at level $k$ with $m$ leaves has $25+4m+4k$ bits. The binding of b shares the constructor in the **source**. We still charge for every copy of the output.

Take $Q(a)=a\,a$. Level zero here is a 33-bit diagonal, distinct from the [33-bit champion](39-diagonals.md). Level one is the proved winner through 38 bits. Level two is the 41-bit program `01000110011001101000000101011011001101010`, at zero-based census rank 225915566. Its [census](90-census44.md) verdict is always numerical. That verdict alone does not rank it.

## Exact equations and totality

At zero write Z for the zero numeral and I for the identity. As in [note 42](42-tree-clocks.md), every tree returns Z or I and each application acts as implication, with Z false and I true. On zero, V_Q applied to any first argument gives Q(Z) Z. This returns Z exactly when Q(Z) is I. We admit exactly those trees. At one the tree returns the one numeral. Direct β reduction gives the one numeral at level zero and then at every subsequent level.

For $x≥2$, let $q(x)$ be the tree index. A leaf gives $x$, and applying indices $u,v$ in that order gives $v^u$. An accepted tree has at least two leaves, so $q(x)≥x^x$. Write $f^{[r]}$ for $r$-fold composition.

Following [note 66](66-feedback.md), use $H_{k,Q}$ also for the numerical function. For each call at level zero, fix its input $x$ and build the rows

$$
h_0(y)=y^{q(x)},\qquad
h_{j+1}(y)=y^{h_j^{[y]}(q(y))},\qquad
H_{0,Q}(x)=h_x(x).
$$

Indeed $C_x$ iterates the constructor on $C_{q(x)}$, then the map so constructed receives $C_x$. The right-associated source gives $H_{k+1,Q}=V_Q\,H_{k,Q}$ by one outer contraction and β conversion. Therefore

$$H_{k+1,Q}(n)=n^{H_{k,Q}^{[n]}(q(n))}.$$

At every fixed input the row induction uses only finite iteration of already numerical maps. The same holds by induction on $k$. This proves existence of the stated β-normal forms. The rows are increasing and exceed their argument for $y≥2$. Each successor exceeds the preceding row there. Increasing the seed never decreases a row. Consequently all the numerical functions are increasing and unbounded on this tail, so eventual index comparisons transfer to records.

## The estimate that makes the comparison work

Use $A_0(y)=y^2$ and $A_{j+1}(y)=A_j^{[y]}(y)$ for $y≥2$. For any fixed admitted Q,

$$A_x(x)≤H_{0,Q}(x)≤A_{2x+2}(x)$$

for all sufficiently large $x$. The threshold may depend on the tree.

For the lower bound, $h_0$ dominates squaring and the next row makes $y$ calls from at least $y$. For the upper bound, $A_1(z)=z^{2^z}≥z^z$. Each application in a fixed tree therefore costs at most one $A_1$ step on a running upper bound. With $m$ leaves, $q(y)$ costs at most $m-1$ steps. For $y≥x≥\max(2,m)$, both $q(y)$ and $h_0(y)=y^{q(x)}$ fit under $A_2(y)$.

If $h_j≤A_r$ on this range with $r≥2$, one $A_r$ call covers $q(y)$, $y$ calls cover the loop, and another covers the final power. These $y+2$ calls fit in two $A_{r+1}$ calls, hence in one $A_{r+2}$ call. This proves the estimate uniformly in the level.

## The two-call comparison

For **any fixed pair** Q,R we claim that eventually, for every fixed $k$,

$$H_{k,R}(n)< H_{k,Q}^{[2]}(n).$$

At level zero put $z=H_{0,Q}(n)$. Eventually $z>2n+2$, so the second call reaches at least $A_z(z)>A_{2n+2}(n)$. This proves the base case.

Suppose the claim holds at level $k$. Compare $H_{k+1,Q}(n^2)$ with $H_{k+1,R}(n)$. On the Q side there are $n^2$ calls of $H_{k,Q}$ starting from $q(n^2)$.

1. Spend one call to exceed $r(n)$, the starting value on the R side. This suffices because every level dominates $A_n(n)$ eventually, whereas $r(n)≤A_2(n)$ eventually.
2. Spend two calls for each of the $n$ calls of $H_{k,R}$. The induction hypothesis applies throughout since all states are at least $n$.
3. For $n≥3$, the budget $1+2n$ fits in $n^2$. The remaining calls can only help, and the final power has the larger base too.

Thus $H_{k+1,Q}(n^2)>H_{k+1,R}(n)$. The first call of $H_{k+1,Q}$ at $n$ already exceeds $n^2$, proving the two-call claim. In fact the starting threshold can be chosen independently of $k$ for fixed Q,R by the same induction.

**Now compare different levels.** A single $H_{k+1,Q}(n)$ already exceeds two calls of $H_{k,Q}$ from $n$. Therefore one higher level wins against every fixed seed tree at level $k$. Repeating gives the result for all unequal levels.

At equal levels use the eventual order of $q,r$. For example, if $q>r$ eventually, induction on the rows gives strict dominance at level zero because the base exponent is strictly larger and all the inner starts are larger. The outer recurrence propagates that inequality through every feedback level. Equal tree indices on a tail similarly give identical answers on a tail. The [tree comparator](42-tree-clocks.md) gives the trichotomy.

In particular, at **41 bits** one can either change the 37-bit winner's seed to `a (a a)` or add one more feedback level. The latter wins, and the proof allows an arbitrarily large fixed tree on the losing side. This is a family comparison, not a census of all challengers. A tree chosen afresh for each input would also be a different question.

## Replay

[feedback_ladder.py](../feedback_ladder.py) generates the compact sources and compares two programs. It returns unsupported for unrecognized syntax and for trees failing zero. [Tests](../test_feedback_ladder.py) check the census entry, the leading records, lengths, comparison dispatch and actual small reductions. The inequalities above are mathematical arguments, without formal verification.

```sh
python3 feedback_ladder.py
python3 feedback_ladder.py 01000110011001101000000101011011001101010 0100011001101000000101011011001101010
python3 ranges.py lookup 01000110011001101000000101011011001101010
python3 -m unittest test_feedback_ladder
```
