# Hold a power base still for one block

[Synchronizing loops](../synchronize38.py) placed **48 more 38-bit programs** after the [664-case checkpoint](https://github.com/rain-1/church-growth/tree/8639fdb/results/records38). Of these, 23 agreed with known formulas and 25 gave new positions. The first open growth row moved from 96 to 112. The [updated atlas](226-records38.md) incorporates this pass.

Assume the strict census. On input $C_n$ including zero take the full β-normal form without η. A numeral of index k has unshared size $5k+6$. We compare indices on sufficiently large inputs. The running maximum takes account of earlier inputs as in note 226. The comparisons here are increasing on the relevant tail.

## Fixed, frozen and moving arguments

Take $t,k\ge2$ depending only on n. Start at n. Do t blocks of k steps each. Write x for the value at entry to a block and y for the moving state. Use an update $G(b,y)$ consisting of products and powers of n, b, y with both b and y occurring. Compare the three choices

| Choice of b | Rule |
|---|---|
| n | Use the original input at every step |
| x | Keep the parameter through k steps, then refresh it |
| y | Use the current state at every step |

For $n\ge2$ every subexpression is at least two. Every product and power is strictly increasing in each operand, so G increases strictly in b and y. Also $G(b,y)>y$ since y occurs under at least one operation. Each trajectory therefore increases. At the start of every block $n\le x\le y$ within the middle trajectory. Monotonicity carries the two weak comparisons from step to step, even across a change of block. The third trajectory pulls ahead on the **second step of block one**. The second pulls ahead of the first on the **first step of block two**. These strict inequalities persist.

The checker synthesizes the two outside formulas by substitution and accepts either the explicit block loop or the flattened count tk. It verifies both counts grow, including a fixed decrement if present. No application of this theorem requires estimating the height of even one intermediate numeral.

For [row 2502](../results/records38/resolutions.csv), $G(b,y)=b^{y^{y^2}}$ and $t=k=n$. The fixed-base comparison was the missing inequality. The earlier upper bound came from a separate height calculation. Repeating this across the atlas produced 21 placements, including 2118 and 2120 where the new program is the lower neighbor. A further improvement to a bound need not give a new placement.

## A change of variable for row 96

Put $P=n^n$, $A(z)=n^{z^n}$ and $B(z)=n\cdot n^z$. The candidate gives $(A^{[P-1]}(n))^P$ and its last unresolved opponent gives $B^{[P]}(n)$. One side takes a whole extra iteration. Nevertheless the two computations remain in exact correspondence. Set $\phi(z)=n z^n$. Then

$$
\phi(n)=B(n),\qquad \phi(A(z))=n\cdot n^{n z^n}=B(\phi(z)).
$$

Thus with $z=A^{[P-1]}(n)$ the comparison reduces to $z^P>nz^n$. This holds from $n\ge2$. The new search extends [the earlier conjugacy test](33-towers.md) with a multiplier and exponent simultaneously. It tries $\phi(z)=c z^k$ for $k$ among $n,n^2,P$ and $c$ among n and k. It checks prefixes of zero to two steps, then the update identity in a fresh formal variable. The two orbits must pass the power checks, use the same increasing clock up to fixed offsets and take one step per tick. Keeping a bounded suffix for the different offsets reduces the comparison to final expressions in a common state above every fixed tower in n. Only row 96 needed this rule.

## Two other terminal powers

Let $E(z)=n^z$ and $F(z)=z^z$.

* In row 109 the slower block from x returns $A(x)=E^{[x]}(x)$. The faster block gives $B(x)=x^{E^{[x-1]}(x)}$. From $x=n$ they agree. After that first block the current state x exceeds $n^d$ eventually for any fixed expression d formed with products and powers of n. This follows by bounding that expression by a tower of fixed height and observing that the first block has height n. At the last block, even from the smaller common start x, $B(x)>A(x)^d$. Monotonicity covers any previous lead. Here the slower computation gets $d=P$ at exit and still loses.
* In 2700 and 2709 compare $x^{F^{[k]}(x)}$ with $F^{[k]}(F(x))$. Put $z=F^{[k]}(x)>x$. The latter gives $z^z>x^z$. Strict monotonicity carries this through all outer iterations. The inner counts are $n^2$ and P respectively.

## Equalities from counting the same operation

The exact part of the algorithm canonicalizes iteration counts as integer polynomials in opaque subexpressions, grouping products independent of their order. A run stores the step on a fresh variable, the seed and this count. Concatenate adjacent runs of the identical step by addition. A repeated fixed-base power inside the step multiplies the count by its multiplicity. An initial or terminal application with the same base counts as one step, as does a matching initial self-power for F. Nested binders keep their scope, and shadowed names are rejected. The older label `tower(n,3*n-1)` counts its starting n as a level, hence $3n-2$ steps.

For example, row 231 does $3n+1+3(n-1)=6n-2$ base-n powers from n. Its opponent does $2n+2(n-1)+2n$ powers. In row 2682 the base is the block's initial x. The terminal power after x double powers can be moved to the seed since both expressions apply the same map $2x+1$ times. No such move is valid merely because two different maps both add a power level.

The search first checks for equal forms against the branch table. Otherwise it restricts the new comparisons to previously bounded gaps of at most twenty key increments in the ordered list. A proof against an intermediate key tightens the corresponding bound. The [two-neighbor rule](227-cuts38.md) then applies. The procedure can leave a true comparison open if even one intermediate key resists.

## Replay

Run `python3 records38.py` and `python3 -m unittest test_synchronize38 test_records38`. The [comparison ledger](../results/records38/certificates.csv) carries the labels `identical runs`, `frozen above fixed`, `scaled conjugate`, `growing exit base` and `last self-power`. The tests include reverse comparisons and cases where the count or binder side conditions fail. This is a mathematical proof of the rules plus a computational application to the stored expressions. It assumes their previous extraction and has no proof-assistant verification.
