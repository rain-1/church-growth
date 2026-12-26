# Reassociating three terms beats the hyper-Ackermann diagonal in 45 bits

Normalize fully by β without η. Require a literal $C_k=\lambda f x.f^k x$ at **every** Church input starting at zero. Count the bits of the program alone. Use the x-fold successor rule and fundamental sequences of [note 167](167-landmarks.md), so $J(n)=F_{\omega^\omega}(n)=(D_n s)(n)$ with $s(x)=x+1$.

Here is a strict program whose index $p(n)$ satisfies
$$J(n)<p(n)<J(J(n))\qquad(n\ge6).$$

```text
000101010110011000000001010110111011010101010
H h f y = y h f y
P n     = n (n H) n n n
```

Compare the earlier 45-bit near miss. A change of parentheses turns exponentiation into multiplication.

| Program body | Number of H steps for $n\ge2$ | At zero |
|---|---:|---|
| $n\,H\,n\,n\,n$ | $n$ | $C_0$ |
| $(n\,n)\,H\,n\,n\,n$ | $n^n$ | $I$ |
| $n\,(n\,H)\,n\,n\,n$ | $n^2$ | $C_0$ |

In the last line the inner n applies H n times. The outer n repeats that whole operation n times. At zero, $Z=C_0$ discards its argument, returning $I=\lambda x.x$. Thus
$$Z\,(Z\,H)\,Z\,Z\,Z=I\,Z\,Z\,Z=Z\,Z\,Z=Z.$$
At one $C_1 H$ reduces to H since H is an abstraction. The answer reduces to $H\,C_1\,C_1\,C_1=C_1$ by β alone.

## A product rule for arbitrary clocks

Let $Q_1,\ldots,Q_k,C$ be nonempty binary application trees of the input variable, with $k\ge1$. Build

$$\lambda n.\ \big[Q_1(n)(Q_2(n)(\cdots(Q_k(n)\,H)\cdots))\big]\ n\ C(n)\ n.$$

At a positive input the tree indices $q_i,c$ are computed by replacing a leaf by n and an application with indices u,v by $v^u$. A numeral applied to a composition power multiplies the number of copies. Thus the bracket acts by $q=\prod_i q_i$ iterations of H. In particular $P$ has two singleton factors and $q=n^2$.

For $n\ge2$ put $g_n(x)=x^{c(n)}$ and hold n fixed. As in [note 162](162-transformers.md), set
$$
(T_0g)(x)=g^{[n^x]}(x),\qquad
(T_{j+1}g)(x)=(T_j^{[x]}g)(x).
$$
Here square brackets count iterations. The second formula iterates a transformation of a function. Indeed $H\,C_n\,g\,C_x=C_x\,C_n\,g\,C_x$ applies g exactly $n^x$ times, and the next H iterates the previous transformer x times. The exact output index is $(T_{q-1}g_n)(n)$. This proves full numerical normalization by induction on the level, using only finite iterations at each step.

At zero every tree is Z or I. Encode these by false and true, so application is Boolean implication. In the bracket every I preserves its operand. A single Z anywhere among the factors resets the bracket to I, which every remaining factor preserves. Thus precisely the **conjunction** of the factor bits preserves H. If the bracket is I, the answer is Z. If it is H, the answer is $H\,Z\,C(Z)\,Z=C(Z)\,Z$, which is Z exactly when $C(Z)=I$. At one every tree is $C_1$, giving $C_1$ as before. This decides strictness for the entire family.

## Why the product wins

Write $L_j=D_j s$. The uniform transfer lemma of [note 167](167-landmarks.md) states that $L_j<T_jg_n<L_j^{[2]}$ on $x\ge n$ for every $j\ge1$, when n is at least six and at least the seed leaf count. Only the seed enters this comparison. With $q=n$ it gives the old strict loss to J. For two or more factor leaves altogether, $q\ge n^2$ since $v^u\ge uv$ for $u,v\ge2$. Hence $q-1\ge n$, and

$$J(n)=L_n(n)\le L_{q-1}(n)<(T_{q-1}g_n)(n)<L_{q-1}^{[2]}(n)<L_q(n).$$

Every product here is built with a fixed number of multiplications and exponentiations. Starting at n, each operation costs at most one $F_3$ step on a running bound, since $x^x<F_3(x)$ eventually. Thus $q\le F_4(n)<J(n)$ for all sufficiently large n, directly for $n\ge6$ for the quadratic. This gives $L_q(n)<L_{J(n)}(J(n))=J(J(n))$. The positive tail increases in n by monotonicity of the clocks, the seeds and the transformers. The inequalities therefore also compare running maxima. The unshared BLC size of $C_k$ is $5k+6$.

The [comparator](../tromp_ladder.py) orders strict members by q first and c second. A larger q eventually wins by [the one-level separation](162-transformers.md), which uses only growth of the seed clocks and the fact that both depths tend to infinity. Products and tree powers are compared exactly in [hereditary base n](33-towers.md), now using multiplication in addition to exponentiation. The original seed tie-break applies unchanged.

With a total of a leaves among the factors and b in the seed, the source costs $33+4(a+b)$ bits. A matching-input win requires $a\ge2$, so 45 bits is optimal in this family. At that size the only factor shapes winning on the tail are one double leaf or two singleton factors, and only the latter passes zero. With [the earlier census](172-minimum.md) the **global** minimum for this stronger property lies between 41 and 45 inclusive.

## A uniqueness theorem for every placement of one H

There is a larger family where the minimum can still be established by hand. Take any binary application tree with exactly one H leaf and arbitrarily many leaves n, under a single outer $\lambda n$. H is expanded literally. We allow all parenthesizations. The strict 45-bit quadratic program above is the **unique** strict winner against J of size at most 48 bits in this family.

Follow the path from H towards the root of the body. Every sibling is an application tree in n alone. Write L if the sibling is on the left, so it iterates the current expression, and R if the sibling is on the right, so we apply the current expression to that tree. We work first with $n\ge2$.

### Three right arguments

With at least three R steps the path starts
$$L^*\,R\,L^*\,R\,L^*\,R.$$
Write a,b,d for the **products** of the numerical indices in the three runs of L, with empty product one. Write B,C,E for the indices in the three R steps. All six depend on n. Each left run raises the current function to its indicated composition power, even if the current function builds other functions.

Define $T_j^B$ by replacing $n^x$ in $T_0$ with $B^x$ throughout the recursion. The exact stages are

| After | Current value |
|---|---|
| First L run | H repeated a times |
| First R | $T_{a-1}^B$, acting on numerical maps |
| Second L run | $(T_{a-1}^B)^{[b]}$, acting on numerical maps |
| Second R | $P=(T_{a-1}^B)^{[b]}g_C$ where $g_C(x)=x^C$ |
| Third L run | $P^{[d]}$, acting on numbers |
| Third R | A numeral of index $P^{[d]}(E)$ |

These entries mean equality of the indicated actions on numerical operands, by the iteration proof above. The final entry is an actual literal Church numeral up to β. Thereafter every extra step is an ordinary numerical power in one direction or the other.

With fewer than three R steps the expression cannot be a numeral. To see this, append enough copies of $C_n$ to bring the count to two R steps and then append a variable **numeral** $C_x$ for $x\ge n$. The table produces $P^{[d]}(x)$, which is at least $(T_0^B g_C)(x)=x^{C^{B^x}}$ since each higher transformer dominates the preceding one on increasing maps above squaring. A numeral at the putative earlier output, after the fixed extra copies of $C_n$, can only give another fixed numeral or I. On $C_x$ these give I, $C_x$ or $C_{x^k}$ for a fixed k. This contradicts the growth just obtained as x varies at **fixed n**.

### The two ways to win

* If $a\ge n^2$, even the first transformation $T_{a-1}^B g_C$ exceeds $D_n s$ on the tail. This follows by $T_j^B\ge D_j$ and $g_C>s$.
* If $a=n$ and $b\ge n$, then $P(n)>(D_{n-1}^{[n]}s)(n)=J(n)$ by the same comparisons.

The third right argument is at least n. All repetitions and subsequent numerical powers only increase the result. The remaining possibilities are $a=1$, or $a=n$ and $b=1$. Indeed any nonempty L run with one leaf has product n and any run with two or more leaves has product at least $n^2$.

Here is why neither remaining possibility wins, even with unlimited **fixed** syntax after the first two R steps. Every tree index, product and $B^x$ is bounded by $F_4(x)$ for $x\ge n$ on a sufficiently late tail, since each multiplication or power uses at most one $F_3$ step. Thus the two-call lemma of [note 167](167-landmarks.md) applies unchanged to $T_j^B$. Its only requirement on the base count in this estimate is the $F_4$ bound.

Put $L=L_{n-1}$. In both remaining cases $P(x)\le L^{[2]}(x)$ on $x\ge n$ eventually.

* For $a=n,b=1$ this is the uniform upper estimate of note 167 with the modified base.
* For $a=1$, iterate the level-zero estimate b times from $g_C\le F_5$. We reach $F_{b+5}^{[2]}(x)$. With $z=F_\omega(x)>b+6$ this is below $F_z(z)=L_1^{[2]}(x)$ by ordinary finite-index monotonicity.

Now E costs at most one call of L from n. Every step after the third R costs at most one further call since all its sibling indices are below $L(n)$ and $x^x<L(x)$ on the tail. For r such steps the output is bounded by $L^{[2d+1+r]}(n)$. This is strictly below $D_0(D_0L)(n)$ since two calls of $D_0L$ already provide $n+L^{[n]}(n)>2d+1+r$ applications of L. Finally $D_0(D_0L)(n)\le J(n)$ since $J(n)=(D_{n-1}^{[n]}s)(n)$ and at least two iterations remain after the first one gives L. This proves an eventual loss, also for the running maximum since J strictly increases and absorbs any finite initial segment.

### Counting the winning shapes

Every potential winner therefore needs three R siblings and at least two leaves among the L siblings preceding the second R. With m leaves n the program length is $25+4m$, so the budget through 48 permits at most five. At equality the three R siblings must each be a singleton, with no trailing steps. Exactly three candidates remain.

| Body | At zero | Reason for the win on positive tails |
|---|---|---|
| $(n\,n)\,H\,n\,n\,n$ | I | $a=n^n$ |
| $n\,(n\,H)\,n\,n\,n$ | $C_0$ | $a=n^2$ |
| $n\,(n\,H\,n)\,n\,n$ | I | $a=n,\ b=n$ |

The last row gives $Z\,(Z\,H\,Z)\,Z\,Z=I\,Z\,Z=I$ at zero, even though its positive tail beats J. Only the middle program is strict. This argument covers a single literal copy of H in an application tree. Other combinators, extra binders and compressed occurrences via β-redexes remain outside its scope.

## Checks

```sh
python3 landmarks.py 000101010110011000000001010110111011010101010
python3 -m unittest test_product_clock test_landmarks test_ait.Examples.test_boundary
```

The tests use literal β observations at zero and one for 256 triple-factor and seed combinations. Replacing H by a rigid letter checks the effective quadratic and mixed iteration counts at inputs two through five. The [one-H recognizer](../tromp_ladder.py) also checks the position of every numeral leaf. Among all 351 shapes through 48 bits, 297 have too few right arguments, 51 eventually lose and the three listed above eventually win on the positive tail. These finite checks complement the mathematical arguments above.
