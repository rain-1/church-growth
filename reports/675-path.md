# 675. Counting constructors along a single path

[Height prover](../height675.py) · [The 342 sharpened rows](../results/size677/earlier.csv) · [Championship](677-podium.md)

Use closed BLC terms on free input $M=C_n=\lambda f z.f^{[n]}z$. Measure unshared BLC size of the full normal-order β-normal form, without η. Write $F_0(x)=x+1$, $F_{r+1}(x)=F_r^{[x]}(x)$, $A(n)=F_n(n)$.

In the first size audit, [654](654-positive.md) gave 132 programs at 31 bits and 210 at 32 bits a ceiling of $A(A(n))$. That was enough to dismiss them against J. It leaves them entirely capable of beating [Q](672-short.md), which reaches finite row $n^2/2+O(1)$. Here we show **all 342 have size eventually below $A(cn+c)$** for a common fixed c. This decides the 31-bit comparison and lets us place Q even in the larger race.

| Rule | 31 bits | 32 bits |
|---|---:|---:|
| Path bound | 125 | 188 |
| [Slope](665-words.md) | 1 | 0 |
| [Finite arrows](667-contracts.md) | 6 | 12 |
| [Clock-independent orbits](674-words.md) | 0 | 6 |
| Four direct calculations below | 0 | 4 |

## A degree for a word derivation

Use the [hereditary word operations](665-words.md). A word is a composition of numerals, neutrals, constants $K v$ and right applications $R v$, where $K x y=x$ and $R x y=y x$. Distinguish a bare neutral from a composition with its own binder. Height counts K and R on a deepest chain of payloads. Application and composition preserve the maximum height bound. A new constant or right application adds one. The lemma in 665 bounds any primitive recursive number of operations with primitive recursive initial data and height $h(n)$ by a fixed number of successor rows over $h(n)$, provided $h(n)$ grows at least linearly (enlarge the bound if necessary). Unary indices and copying are included.

We refine the [syntax expansion of 654](654-positive.md#words-with-exact-readout). At run time a map can copy its operand many times. For height it suffices to assign each expanded operation a cost along a **single path**. In the static expression for an operation, count 1 for each K or R constructor along the path and take maxima at application and composition. We may overcount, charging a constant even for ordinary applications. Substitution of an expression for any number of leaves adds its maximum path cost just once per path. Include costs of discarded arguments too by keeping all subcomputations in the maximum.

Here is a precise interpretation of the pair $(d,k)$ returned by the path calculation. Starting with words of height at most H, suppose the distinguished old map, when present, incurs at most L additional height on words of any height, including intermediates. Then the fixed expression uses height at most
$$ H+C n^d+kL $$
for a source-dependent C. No such restriction is placed on the sizes of terms of those heights.

* An ordinary variable or literal has fixed cost. Applying the old map adds one to k. At an application add the two k bounds and take the larger degree. This even pays for direct lambda substitution, supplying the argument before the body. Under a linear abstraction the parameter path compiles to a fixed number of compositions, constant letters and right applications on the independent subexpressions, paid for by increasing C. Constants and linear abstraction are the only binder constructions needed by [the word checker](../words.py). The checker also permits opening outer binders on fresh neutral words.
* At a syntactic iteration on a word seed, allow the external numeral or a fixed positive literal as count. The step must have no calls to the distinguished old map in this rule. Multiply the step bound by n or by a constant and add the seed contribution. This raises the step degree by one or zero respectively. When the body consists solely of variables and applications with no map calls, it can only apply words, so its contribution to **height** is zero regardless of count. The count still affects the number of operations. Unrecognized clocks make the path test fail.
* An unseeded word iteration starts with a fresh neutral. For a lifted or seeded map the zero-level action is a neutral head or application of the seed word. It adds at most the initial seed height. If the step uses the previous map with $k\le1$, we have $L_{i+1}\le L_i+C n^d$. Thus a clock of n adds at most one degree. We never infer this estimate solely from having a single variable name for the old map.

The procedure first requires a successful word derivation. It counts even potential step applications on the raw syntax conservatively. Linear abstraction follows the unique parameter path, with independent subexpressions charged according to their own bounds. A potential loop compiled instead as a composition needs only its fixed syntax and independent subexpressions, already covered by the same estimate, including a fixed additive cost for a pure step. Syntactic expansion still has primitive recursive total cost to *build the recipe* as in 654. Thus a degree at most one gives a linear height bound for the whole evaluation, hence the claimed ceiling by 665.

For example, the update $X'b=b(X(R b))$ has just one old call. The bound holds even if an old map uses its argument many times. By contrast $X'b=K(X(X b))$ would give a coefficient of two. This latter program at 31 bits instead has a successful finite arrow derivation.

## The other proofs

Numbers here refer to [earlier.csv](../results/size677/earlier.csv) within the stated length, separately from the numbering of the 79. The slope rule at 31.61 is 665. The 18 arrow hits use the primitive recursive size estimate of 667. Six 32-bit programs have the same steps and seeds as 674 with a larger clock. The lemma there includes all fixed application trees of the free numeral as clocks. The prover records the relevant 674 row for each.

Here are the four remaining 32-bit sources. Use $B=n^n$, so $M M=C_B$. All four bounds are primitive recursive.

* **68.** Iterate $x\mapsto x(K^2 x)$ from M for B steps. The states are M, $K^2 M$, $K M$, then M again. An outer M fixes constants or gives $C_B$.
* **79.** From a fresh q iterate $X'b=b(X(R b))$ for B steps. On fresh b the result is b applied to $q(R^{[B]} b)$ with the latter supplied the further arguments $R^{[B-2]}b,\ldots,b$ in descending order. Indeed $X'(R^j b)=X(R^{j+1}b)(R^{j-1}b)$ for $j>0$. Restore both binders. This is explicit syntax of polynomial size in B, including unary indices.
* **105.** The step $x\mapsto x(R x)$ from $K M$ reaches M immediately. Use [the numeral and list orbit](06-families.md) for the other $B-1$ steps. From a numeral of index p the next two steps give an appender of p numerals, then a tower of p's of height $p^2+p-1$. These counted arithmetic operations and both readouts are primitive recursive.
* **164.** Since $M K x=K^{[n]}x$, the step $x\mapsto x(M K x)$ from M builds n wrappers around M. The remaining $n-1$ steps peel exactly one each. The result is $K M$.

## Sharpening four of the new rivals as well

Here use the 32-bit numbering in [rivals.csv](../results/size677/rivals.csv). Of the first 25 in [673](673-seeds.md), only 12, 13, 14 and 21 needed further work to go below a quadratic row.

* **12 and 14.** The first step from $K M$ gives M. In 12 the following two-step return on numerals is primitive recursive by [281](281-six.md#indirect-evaluation), with a primitive recursive readout of the intermediate composition of neutral-preserving operators. In 14 apply the list calculation above for $n^2-1$ steps.
* **13 and 21.** Use $B_u b=b u b$. In 13 one step drops the wrapper on M, then $x\mapsto x B_x$ raises the right rank by exactly one. In 21 start at identity and use $x\mapsto B_{x x}$. Again the increase is one, since application preserves the right rank. Both fit the [rank-sum estimate](654-positive.md#the-remaining-rank-rules). Explicitly take rank zero to be identity or a positive numeral and use positive powers of $B_u$ one rank above u. A single letter on v computes $(v u)v$ by two calls whose rank sums are each one lower. Identity acts directly and a numeral repeats an operand. A power scans its original copies with right rank preserved. Each rank sum therefore costs at most a fixed number of successor rows. Reading a power repeats the neutral operation from a fresh variable after reading its payload. Sums through $2n+2$ suffice, giving $A(cn+c)$ as claimed.

Run **python3 -B race677.py** then **python3 -B -m unittest test_race677**. The first command rescans the archive using the original 652 first pass to recover the 342 terms. The checker records the methods and tests selected identities. The inductions are handwritten, and the degree bounds need not be tight.
