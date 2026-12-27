# 347. The 61-bit hydra reaches the large Veblen ordinal at six

**At input six the lower bound is already six iterations of the large Veblen diagonal, with room for many more. Each additional input unlocks another level of the construction.** The proof is about the value of the returned numeral.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Take $C_n=\lambda f x.f^{[n]}x$, full β-normalization without η and $M=C_n$. Set $X_0=M$, $X_{t+1}=H X_t$. By [340](340-paths.md), $D M=X_n M M M$ returns a positive literal $C_{p(n)}$ at every positive n. D returns the identity at zero. The [five 65-bit strict relatives](341-nine.md) return $C_0$ there and have at least the same lower bounds.

## The scale

Use the [ordinal conventions of 345](345-klammer.md). Start with $f_0(t)=\omega^t$. At level i let $T_i(t)$ put a single 1 at **position t** in Schütte's ordinal-indexed Veblen construction over $f_i$, with $T_i(0)=1$. Set

$$
 f_{i+1}=T_i,\qquad L_i=\text{first fixed point of }f_i,
 \qquad\Lambda=\sup_{i<\omega} L_i,\quad\Lambda[x]=L_x .
$$

Here $\Lambda$ is notation for the limit in this study. At a successor the fast-growing hierarchy iterates the previous row x times starting at x. The $L_i$ branches use x applications of $f_i$ to 1.

**Theorem.** For $n\ge5$,

$$
\boxed{p(n)> F_{L_i+1}(x)
\qquad 0\le i\le n-5,\quad 2\le x\le n^n.}
$$

| Input n | Highest label kept in the extracted code | Guaranteed ordinal $L_{n-5}$ before the extra successor |
|---|---|---|
| 5 | 2 | $L_0=\varepsilon_0$ |
| 6 | 3 | $L_1$, the large Veblen ordinal |
| 7 | 4 | $L_2$, the first closure under symbols through level one |
| 8 | 5 | $L_3$ |
| 9 | 6 | $L_4$ |
| 61 | 58 | $L_{56}$ |

For example, the code extracted at six may request $x=6^6=46{,}656$ and so obtains **46,656 consecutive calls** to $F_{L_1}$ starting at 46,656. These are inequalities. The exact numeral remains unknown.

The [same-input proof](348-barriers.md) shows that the large Veblen diagonal strictly beats even the strongest comparison from [344](344-growth.md) at every argument from three. We also obtain

$$
p(n)>F_\Lambda(n-5)\qquad(n\ge7).
$$

The shift is real in this proof. We have no same-input $F_\Lambda(n)$ comparison for D and no matching upper bound. Some nearby programs do reach the unshifted diagonal.

## A sibling keeps the high label

More generally let the starting term be $X_t M M M$ for any $n\ge4$ and $t\ge5$. Select any $0\le i\le t-5$ and put $h=i+2$. Use the [tree rules and contextual order](342-projection.md). In this notation S is the bare 1, and U is $1[S]$. The [compact code](346-trigger.md) for $L_i$ is

~~~text
R = 1[h, U, S]    position 1 at level i, entry 1
A = 1[R, S]       the corresponding principal summand
C = 1[A, S]       a one-item list
~~~

Here is how to obtain it. The initial raw path has labels $0,0,0,t$.

1. Expand at depths 3, 4 and 5, dropping the copied ancestor on the first two expansions. The path is now $0,0,0,t-1,t-2,t-3,t-3,0$. The last zero is the copy of the trimmed node at depth two.
2. Spend that zero. Depth five now has n children labelled $t-3$. **Leave the first one alone.** Expand the last, creating two $t-4$ links and a copied ancestor at depth eight. Trim that copy to zero and fire it.
3. At depth six trim the active node to $1[S,S]$. Its label and the labels of its children were at least one. Spend the extra S as zero, making n copies of U. The first, untouched $t-3$ is still there. Keep it as h, one U intact, a second as spare S and a third as another disposable S. The node at depth five can therefore become R with an extra S.
4. Spend the extra as zero, making n copies of R. At depth four keep A with one extra S. Fan on that extra at depth five to make $n+2$ copies of A. The third residual ancestor is M and its budget $n^{n^n}$ suffices.
5. Trim depth three to C with n additional zero children. These are n nested applications of M to C. All three original observing zeros remain above it.

In short, for $Z=M^{[n]} C$ we have

$$
 X_t M M M\succeq Z M M M .
$$

This launches one level per unit of height. Expanding every high child would have lost the label we needed.

## Three observing arguments suffice

Recall that $\nu(V)$ counts saved outer applications in the observation $V M M M$, whose output index is $\mu(V)=n^{n^{\nu(V)}}$. By [342](342-projection.md), $\nu(V M)=n^{\nu(V)}$. In particular

$$
 \mu(Z)=n^{\nu(Z M)},\qquad Z M=_\beta C^{[n^n]} M .
$$

We obtain the extra argument for the iteration from the observation itself. The initial budget is $\nu(M)=n^n$. Given $2\le x\le n^n$, apply [346](346-trigger.md) to the first x successive calls of C. Request x on the first call and the previously guaranteed lower bound on each subsequent call. This gives

$$
\nu(Z M)\ge F_{L_i}^{[x]}(x)=F_{L_i+1}(x).
$$

Extra calls can only increase the observation. The contextual inequality on finished numerals compares their indices, since a finished numeral of index p has observation $n^p$. Thus the index of the starting term is at least $\mu(Z)>\nu(Z M)$. This proves the theorem, with $t=n$ for D.

## Every fixed row below the limit

There is a separate, direct comparison with **each** $\alpha<\Lambda$. Fix a finite [code](346-trigger.md) for it of height H edges, maximum degree w and largest label b. For

$$n\ge\max(5,H+1+b,w+1)$$

the output $p(n)$ exceeds $F_\alpha(x)$ for every $2\le x\le n^n$.

Indeed do $H+1$ successive positive expansions from depth three dropping the new copied ancestor every time. The labels from depths 3 through $H+3$ are at least b, with one additional leaf at $H+4$. Trim the latter to zero and fire it. Keep $n-1$ of the repeated leaves and use one more as a zero to repeat their parent. Continue up to depth three. This constructs a complete tree of height H and degree $n-1$ there with labels at least b. Prune to the desired code. The same three-argument readout now gives the claim with a single call. No ordinal monotonicity assumption enters this comparison.

## A second input leaf removes the shift

Take the [single-operator grammar](317-census.md) with $H_{3,2}$, at least four right applications on the marked path, and k input leaves among the initial left siblings, $k\ge1$. The numerical height t is the product of those siblings' indices. A pure input tree with j leaves has index at least $n^j$ for $n\ge2$. For the induction step the application of indices u to v gives $v^u$. With a leaves on the operator side and b on the argument side, $b n^a\ge a+b$. Hence $t\ge n^k$.

After saturation the other siblings can only increase the result compared to $X_t M M M$, by the ordered-seed proof in [344](344-growth.md#more-than-six-programs). Thus **for $k\ge2$ and $n\ge4$** the calculation can afford $i=n$ since $n^2-5\ge n$. In particular its index exceeds $F_\Lambda(n)=F_{L_n}(n)$ at the same input. A stronger available choice is $i=n^2-5$ and $x=n^n$.

One strict 69-bit example is

~~~text
λm.m (m H) m m m m m
000101010101011001100000000001010101011011110111101110110101010101010
~~~

Here the height is exactly $n^2$. The extra final m keeps the positive answers numerical and fixes the zero case. At zero the 65-bit prefix returns the identity, which sends the last $C_0$ to itself.

The [new census](../results/hydra-klammer.csv) through 100 bits splits the previous 6,082,374 sources into disjoint classes.

| Initial leaves | Guaranteed level | Sources | Strict at zero as well |
|---|---|---:|---:|
| One | $n-5$ from five | 2,684,605 | 905,138 |
| At least two | $n^2-5$ from four | 3,397,769 | 1,196,942 |

There are two 65-bit sources in the second class, both returning the identity at zero. The first strict examples in that class have 69 bits. These are syntax counts within this grammar. Different sources may define the same function. We make no global shortest-program claim.

## Reproduction and scope

~~~sh
python3 hydra_klammer.py
python3 hydra_klammer.py --csv | diff - results/hydra-klammer.csv
python3 -m unittest test_hydra_klammer test_hydra_veblen test_hydra_programs
~~~

[Launch and compiler](../hydra_klammer.py) · [Classifier](../hydra_programs.py) · [Ordinal arithmetic](../klammer.py) · [Tests](../test_hydra_klammer.py)

The launch has four genuine positive expansions, four zero repetitions, nine prunings or label edits and one fan. Taking the first branch of $L_i$ at x costs x expansions, $2x+1$ fans and $6x$ zero repetitions besides pruning in the compact compiler. The script replays selected launches and first branches through input 61. The tests independently count the classes by marked paths and check the zero reductions for the extra-argument variants of both 65-bit clocks.

These are projections and handwritten inductions. The checks use finite projections and do not compute the full β trace or provide a Lean certificate. The output comparison also holds for running maxima against any of these fixed reference functions eventually, since the argument range includes all earlier inputs from the stated threshold and the finite initial prefix is eventually absorbed.
