# 393. The 49-bit search with a literal Church two

**Result.** In the class of all closed 49-bit BLC terms containing the literal subtree $M=C_2=\lambda f x.f(f x)$, we reduced the search for an improvement over [Melo](385-melo.md) to at most **118 other programs**. The [next pass](396-residual.md) reduces this to 63 alternatives in 58 groups. The [119-row residual list](../results/literal49.tsv) includes Melo as a positive control. It is the output of this particular filter. Some rows have separate analyses already, including the 47-bit reference under a binder from [389](389-census.md).

We compare full β-normal forms without η-reduction, counting unshared BLC bits. Programs with no normal form cannot improve the score. The class includes sources starting with any number of lambdas, multiple copies of M, arbitrary permutations, dynamically constructed operations and sources that erase the numeral. The test for membership is syntactic. A program that builds its first $C_2$ only during reduction need not be included.

| Outcome | Exact 49-bit sources |
|---|---:|
| Directly normalized within the first budget | 20,576,438 |
| Independently checked lazy-flow divergence | 37,219 |
| Bounded by abstract evaluation | 14,299 |
| Strict application divergence lemma | 73 |
| Directly normalized with additional fuel | 10 |
| Residual, including Melo | 119 |
| **Total** | **20,628,158** |

The useful mathematical question here was how to reject an enormous **normalizing** candidate without computing its size. We found a cheap test that forgets almost every bit of a numeral. It remembers just enough to follow an orbit modulo four. On a different family, a qualitative property of positive numerals gives divergence under arbitrary compositions.

## Disjoint enumeration

The [C++ census](../literal49.cpp) uses a recursion with remaining cost $n$ outside the numerals, current binder depth $d$ and exactly $m$ pending M leaves. With $n=0,m=1$ emit M. Ordinary variables use $m=0$ and costs from 2 through $d+1$. A binder costs two bits and increases depth. An application costs two bits and splits both remaining budgets. Exclude an ordinary binder construction that would recreate M from its constituents. This gives a unique derivation for every eligible syntax tree, by structural induction. Three copies already cost at least $48+4$ bits, and M has no proper occurrence of itself.

There are **20,625,766** sources with one copy and **2,392** with two. The independent distinguished-hole count gives 20,630,550, as expected from counting each double occurrence twice. The generator stores only the short subtrees, then streams the rest.

The direct evaluator uses closures. With a waiting argument a binder extends its environment. Otherwise it emits a binder and supplies a rigid variable at that level. A rigid head emits its index at the current depth and recursively normalizes every waiting argument. Every occurrence contributes separately. The first budget is 8,192 transitions and the later one 300,000. The largest completed sizes at these budgets were 10,740 and 124,934 bits respectively. A cutoff retains the input. All 51,720 first-pass cutoffs contained exactly one literal M.

## A number can disappear while its action survives

The [Python pass](../literal49.py) operates on descriptions with the following interpretations. A description may have many representatives. We use β-convertibility and retain the original input's unique normal form whenever existence is proved.

* R represents a rigid head with already normalizable arguments.
* 2 represents $C_2$. N represents $C_n$ where $4\mid n$ and $n\ge4$.
* A lambda closure holds syntax and descriptions for its captured environment.
* $I(f,n)$ represents $\lambda x.f^{[n]}x$, where the count is described by 2 or N.
* $P(a,k)$ represents $a$ under at least $k$ unused binders. The exact number of binders is hidden.

A variable reads the environment and an ordinary lambda makes a closure. The literal M enters as 2. Applying a closure evaluates the body with the argument prepended. Applying R requires a full-normalization proof for the argument and returns R. To read back a function, supply a fresh R and read back the result. A padded value only needs readback of its payload. One application of a padding with lower bound above one reduces that bound by one. The final uncertain binder is a cutoff.

The numeral rules are uniform over representatives. $C_a C_b$ gives $C_{b^a}$, which belongs to N for the available indices. $C_a I(f,b)$ gives $I(f,ab)$, again with count in N. Otherwise $C_a f$ gives $I(f,a)$. Repeating a function that wraps its input in $r$ unused binders gives at least $2r$ or $4r$ unused binders. We also trim unused trailing environment slots. The simplification $\lambda x.V x=V$ is allowed only if $x$ is absent from V and the description of V guarantees a lambda. In that case it is a β-equality obtained by substituting the lambda under the binder.

**The orbit test.** To apply $I(f,n)$ to $a$ for an unknown count in N, start with the description $s_0$ of $a$ and compute $s_{i+1}$ by abstract application of $f$ to $s_i$. Stop on a recurrence $s_{j+h}=s_j$ with $0\le j\le4$ and $h\in\{1,2,4\}$. Every $n\ge4$ divisible by four leads to the description

$$
s_{j+((4-j)\bmod h)}.
$$

Each arrow in the finite orbit is a derivation valid for every representative of its input descriptions. Induction therefore permits arbitrarily many trips around the cycle. Concrete sizes, functions and even the hidden counts of the iterators may keep changing. For instance $H=\lambda x.x M x$ sends $C_t$ to $C_{t^{2^t}}$. Its action on N is a self-loop. A numerical equality test would never close that orbit.

The first application of this calculus bounded 14,262 programs. Another 16 were handled after shrinking β-redexes, 12 after exposing required subgoals and nine after parallel β-development. These transformations preserve the result by confluence. Under a binder, rigid variables can share the abstract mark R because none can trigger a β-redex. A rigid application normalizes precisely when all its arguments do.

## Why an abstract success loses to Melo

We need an upper bound on the representative sizes. It would be insufficient to prove only that all the abstract operations terminate. Use the rows from [386](386-melo.md)

$$
G_0(x)=x^2,\qquad G_{j+1}(x)=G_j^{[x]}(2).
$$

On arguments at least two these rows increase with the index and the argument. We will use the uniform budget of 2,000 paid operations in one successful abstract derivation.

Measure each *concrete representative* by the following parameter. For R take its normal-form node count. For a numeral take its index. For a closure take the maximum of body node count and the parameters of all its captured representatives. For I and P take the maximum of the operand parameter and the **actual** count, including every ignored binder. For a readback result measure normal-form nodes. Always start with a bound $m\ge400$ covering all current inputs and the syntax being evaluated. The finite reductions only hand the calculus terms of at most 400 nodes.

A derivation of height $d$ bounds its output parameter by $G_{2d+2}(m)$. Here each call of evaluation, application or readback costs one level. To verify the induction, all local arithmetic at bound $z\ge400$ is covered by one call of $G_1(z)=2^{2^z}$. This includes $z^z$, products, adding a binder or application, reading back a numeral with $2n+3$ nodes, and adding the actual padding count. Capturing an environment uses a maximum. An ordinary rule needs at most three child estimates in sequence and one local arithmetic step. With $G_k$ bounding children, four calls fit inside $G_{k+2}(m)$.

For an orbit, the child proofs along its edges can be reused by the preceding argument. Starting at $m$, each concrete application costs at most one call of $G_k$ at the current bound. The original count is at most $m$. Thus even $m$ applications fit inside $G_{k+2}(m)$. In detail, the final call of $G_{k+1}$ in $G_{k+2}(m)$ has argument at least $2m$ by repeated squaring from two. It supplies at least $2m$ calls of $G_k$ from two. The first $m$ reach the desired starting bound, leaving $m$ for the orbit. This also covers the ordinary four-call case. The bound is deliberately coarse.

Consequently any accepted readback has at most $G_{4002}(400)$ nodes. The forced-subgoal variant uses at most 40 visits to expressions of at most 400 nodes, emitting at most 400 nodes outside its child proofs per visit. If the total node count is $s$, the BLC length is at most $s(s+1)$ since the binding depth is at most $s$. These additions and the quadratic readout fit below $G_{4010}(2)$ by repeated squaring and $G_{4002}(2)>400$.

Finally let $F(x)=2^{G_x(2)}$. By [386](386-melo.md), Melo's index is $F^{[A_6/2]}(2)$ where $A_6=2\uparrow\uparrow6=F(2)$. Even $F(F(2))$ exceeds $G_{4010}(2)$ since $A_6>4010$. Hence all these programs lose by normal-form length.

## A divergence lemma for strict application

The following three operators are small enough to appear in many differently wrapped sources. Put $B=\lambda z.M$.

$$
J=\lambda x.x(x M x),\qquad
J'=\lambda x.x(x B x),\qquad
J''=\lambda x.x M x x.
$$

**Claim.** Any one applied to any one, including itself, has no weak-head normal form. This remains true for an infinite family obtained by iterating the operators a positive Church number of times.

Call a set backward closed when closed under expansion by a forced weak-head step. Define $\mathcal N$ to consist of closed terms $n$ with the following property for every set $A$ of closed terms and backward-closed set $D$. If $f$ sends $A\cup D$ into $D$ by application, then $n f$ sends $A$ into $D$. Every positive Church numeral has this property by finite iteration. The class $\mathcal N$ is backward closed because a forced head step persists under extra arguments.

It is also closed under application. For $n,m\in\mathcal N$, fix $A,D$ as above. The set $E$ of maps from $A\cup D$ into $D$ is backward closed. The definition of $m$ with initial set $A\cup D$ shows $m$ sends $E$ into $E$. Applying the property of $n$ with initial and target set $E$ proves $n m$ sends $E$ into $E$, which suffices.

Let $\mathcal P$ be generated by $J,J',J''$ and $n p$ for $n\in\mathcal N,p\in\mathcal P$. Each $p$ maps $\mathcal N\cup\{B\}$ into $\mathcal N$. For the three generators on numeric arguments use application closure and the fact that $x B y$ belongs to $\mathcal N$ for $x\in\mathcal N$ and arbitrary $y$, since $B$ sends everything into $\mathcal N$. On $B$ itself the first two reduce to M and the last reduces to $M B B\to^*M$. The induction step follows from the definition of $\mathcal N$.

Let $D_k$ consist of terms that cannot reach a lambda in **fewer than** $k$ forced head contractions. These sets are backward closed and $D_0$ contains everything. Every $p\in\mathcal P$ preserves each $D_k$, since each generator immediately demands its input as head and the iteration clause preserves such maps.

We prove $p q\in D_k$ for all $p,q\in\mathcal P$ by induction on $k$. For the successor, induct also on the construction of $p$. At a generator the first contraction gives respectively

$$
q((q M)q),\qquad q((q B)q),\qquad ((q M)q)q.
$$

Each is again an application of two members of $\mathcal P$, so the outer induction buys the required step. For $p=n p_0$, the inner induction and preservation show that $p_0$ sends $\mathcal P\cup D_{k+1}$ into $D_{k+1}$. The property of $n$ completes the proof. Thus no finite head cost suffices.

The checker recognizes the generator pairs on demanded head paths, also after shrinking redexes. A head diverger remains one with further arguments. Under binders and in required arguments this excludes full normalization of the original term. The 73-source count concerns **full** divergence, since the containing program may already have returned an outer lambda.

## Replay

From the repository root, with [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside this project, run

~~~sh
python3 -BO literal49.py ../lambweh > /tmp/literal49.tsv
diff -u results/literal49.tsv /tmp/literal49.tsv
~~~

The driver builds both C++17 programs in a temporary directory. It checks every successful [lazy-flow](https://github.com/rain-1/lambweh/blob/02892adf2bd04c4620a14285cc6d58a410018ec7/reports/138-lazy-flow.md) certificate against local post-fixed-point constraints independently of the search binary. It accepts no numerical conclusion on a timeout or unknown. The finite computations and handwritten arguments are separate from the Lean proofs of selected earlier comparisons. This search gives no unrestricted 49-bit maximum.
