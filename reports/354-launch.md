# 354. A 61-bit program reaches a Buchholz diagonal

> **Lean update.** [Report 355](355-lean.md) gives the checked results, proof files and replay commands. The original account follows.

The [61-bit program](340-paths.md) reaches the diagonal of [352](352-branches.md) with an input shift of five. A strict 69-bit program reaches it on the **same input**. We also obtain a bound at a particular index above Bachmann–Howard for [the 87-bit closed candidate](349-closed.md).

These are handwritten lower bounds with replayable finite projections. The ordinal labels use the explicit branch rule of 352. We make no claim of matching numerical functions defined with different fundamental sequences.

## The functions

~~~text
H2 g a b y = y g g a b y
H3 g a b y = y g g g a b y

61    D m = m H2 m m m m
65    T m = m H2 m m m m m
68    E m = m H3 m m m m
69    Q m = m (m H2) m m m m m
~~~

Use full β-normalization without η on $M=C_n=\lambda f x.f^{[n]}x$ and denote output **indices** by lower-case letters. Write $B_i=D_0D_i0=\psi_0(\Omega_i)$ for the ordinal terms of 352, $\mathcal B=\psi_0(\Omega_\omega)$ and $F^B_{\mathcal B}(x)=F^B_{B_x}(x)$. Here $D_i$ in a subscripted ordinal expression means a constructor, separate from the program D.

| Program | Output at zero | Proven comparison |
|---|---|---|
| D | identity | $d(n)>F^B_{\mathcal B}(n-5)$ for $n\ge7$ |
| T | $C_0$ | $t(n)>F^B_{\mathcal B}(n-5)$ for $n\ge7$ |
| E | identity | $e(n)>F^B_{\mathcal B}(n-4)$ for $n\ge6$ |
| Q | $C_0$ | $q(n)>F^B_{\mathcal B}(n)$ for $n\ge3$ |

All four give literal numerals on every positive input by [315](315-hydras.md) and [340](340-paths.md). At zero use $C_0 F=I$. D and E reduce to four copies of $C_0$ applied leftwards and give I. T adds one more. In Q the first application gives I regardless of the argument, and the remaining five zeros give $C_0$. On a positive input the extra final M replaces an index p by $n^p$, which increases it for $n\ge2$. The positive clock for Q iterates H2 exactly $n^2$ times.

The bounds apply to individual inputs. The underlying result lets the requested row and argument be selected separately. In particular no monotonicity in the ordinal index is needed to pass from the construction to these inequalities.

## A long path with a high minimum label

Let $X_0=M$, $X_{a+1}=H_c X_a$, for $c\in\{2,3\}$. Start at $X_h M M M$ with $n\ge2$. Write

$$
 l=h-4\ \ (c=2),\qquad l=h-3\ \ (c=3),\qquad
 b=n^{n^n}.
$$

Suppose $l\ge2$. The following construction yields a path of $1+(c+3)k$ consecutive nodes with labels at least l starting at depth three, for any $1\le k\le b$. We use the tree orientation and fan lemma of [353](353-stairs.md).

**Make k three-node branches.** For two copies expand at depths three, four and five, dropping the copied ancestor in the first two. The path from depth three now reads

~~~text
 h−1   h−2   h−3   h−3   0
~~~

Fire the zero to give n children of label $h-3$ at depth six. Two suffice. The next fan can leave the other copies in place for pruning afterwards. For three copies expand at depths three and five, deleting the copied ancestor each time. This gives

~~~text
 h−1   h−1   h−2   h−2   h−2
~~~

Use the last positive leaf as a fan to give two children at depth six. In both cases the labels down to depth six are at least $l+1$. Fan at depth six to repeat the depth-five node with one child. Keep the first copy and trim the second to S. Fan at depth five to make k copies of the three-node path rooted at depth four. The paying argument is M, so b copies are available. Trim to

$$
 l[\underbrace{U,\ldots,U}_{k}],\qquad U=(l+1)[(l+1)[l+1]].
$$

**Use each branch once.** Expand the last leaf. Its third ancestor is the root with the earlier branches still present. After expansion discard those earlier branches in the original, keeping them in the copy. Lower the two surviving ancestors of the fired leaf to l. They and the c new links give $c+2$ labels l before the copied root, followed by its remaining branches. In depth coordinates the new root is at distance $c+2$ from the first child of the original root, hence $c+3$ from the original root. Repeat inside that copy. The path length follows.

### Why these particular labels?

In the calculus of raw moves, fans and pruning used here, at every depth $d\ge3$ the label is at most

$$
 \max\left(0,\ h-\left\lceil
 \frac{(d-3)\bmod(c+3)}{c-1}\right\rceil\right).
$$

Induct on the moves. A new decremented label lies from zero to $c-1$ levels below the old leaf, so the ceiling can increase by at most one. A copied subtree shifts by exactly $c+3$, preserving the residue. Copies from the first three depths have zero labels there, and deeper descendants again preserve their residues. Repetition and pruning do not increase labels at any surviving depth. Thus any path spanning a full period has minimum label at most l. The construction attains it. This is a sharp limit on this path-building method. It gives no upper bound on growth via other encodings.

## Turning the path into a program for a row

Select $1\le i< l$ and require

$$
 k=\left\lceil\frac{5(i+2)+2}{c+3}\right\rceil\le b .
$$

At top index i the code P for $B_i$ is a list containing a $D_0$ staircase of $5(i+1)$ nodes followed by a $D_i$ block of five. Lower the first path node to the list root and the next $5(i+2)$ labels to their prescribed values. The last two available nodes give $1[S]$. Fan at the end to supply two S leaves to the final node. Now use the return rule of 353 to restore every spare. When repeating the child of the list root keep the first full copy, a spare and n additional zeros. This uses $n+2\le b$ copies. All three original observing arguments survive.

For $Z=M^{[n]}P$ we have therefore projected the term onto $Z M M M$. Since $Z M=_\beta P^{[n^n]} M$, the index p of the original output satisfies

$$
 \boxed{p\ \ge\ n^{\nu(Z M)}
 \ \ge\ n^{(F^B_{B_i})^{[n^n]}(x)}
 \quad (2\le x\le n^n).}
$$

The first inequality uses the readout of [342](342-projection.md). For the second, spend the initial budget $\nu(M)=n^n$ on the first request x, and use each successive lower bound as the next request, as permitted by 353.

For D choose $h=n,i=x=n-5$. For E choose $h=n,i=x=n-4$. For Q choose $h=n^2,i=x=n$. In each stated range $i<l$ and $k\le i+3\le n+3\le b$. This proves all four claims. For D the same construction at every sufficiently large n can also use any **fixed** $i\le n-5$ with request $x=n^n$.

## At 87 and 94 bits

For the closed programs use $(\lambda m.m\,m\,m\,H_c\,m\,m\,m\,m)\ C_2$. The 87-bit two-copy literal is in [349](349-closed.md). The three-copy version is the 94-bit [wiki example](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions). In both, $C_2 C_2 C_2=_\beta C_{16}$ gives $h=16$ and $b=16$.

| Bits | c | l | i | k | Length available | Length needed including the list root and two end nodes |
|---:|---:|---:|---:|---:|---:|---:|
| 87 | 2 | 12 | 11 | 14 | 71 | 68 |
| 94 | 3 | 13 | 12 | 12 | 73 | 73 |

In particular

$$
 \boxed{\mathrm{BB}_\lambda(87)\ \ge\
 5\cdot 2^{(F^B_{B_{11}})^{[4]}(4)}+6.}
$$

Likewise the 94-bit term uses $B_{12}$. Both are ordinal indices **above Bachmann–Howard**. Indeed [351](351-collapse.md) gives $\mathrm{BH}\le\psi_0(\varepsilon_{\Omega+1})\le\psi_0(\Omega_2)=B_2$, by monotonicity of the Buchholz closure sets. And $B_2<B_3<\cdots$ by the OT order. The interval previously reached in [350](350-audit.md) lies below BH. The comparison in that report with the actual 82-bit entry still holds. Comparing two numerical lower bounds across the different sequence systems would need a further argument.

Both bounds also allow a request at the diagonal itself. Every positive row of 352 is at least doubling by induction, since a limit branch is nonzero and $F^B_1$ doubles. Request 4, then 8. The third call can now request i, either 11 or 12, and the fourth can request the resulting lower bound. Thus these programs beat $F^B_{\mathcal B}(11)$ and $F^B_{\mathcal B}(12)$ respectively under these conventions. We are not claiming priority, a comparison between the actual outputs, or an exact value of BBλ.

## Compiling a requested row directly

Given any countable finite-index OT a including zero, [buchholz_blc.py](../buchholz_blc.py) emits a closed BLC program. Build the listing P of 353 with the largest index occurring in a as the top, taking zero for the empty list. Use the following schematic term, with $P(m,h)$ obtained by interpreting a raw atom j as $h^{[j]}m$ and applying the children in their specified order.

~~~text
λn.(λm.(λh.P(m,h) m m m) H2) (λf x.f(f(n f x)))
~~~

The seed is the literal numeral for $N=n+2$ up to β. This avoids the exceptions at zero and one. The emitted program returns a literal numeral for **every** Church input by 340, with index $N^{\nu(P M)}\ge N^{F^B_a(N)}$ using $M=C_N$ and request N in 353. H3 works by the same argument using 315. This compiles a provable majorant. It does not evaluate the exact fast-growing function. Output size depends on the full syntax of a and ordinary Python recursion and memory limits apply.

~~~sh
python3 buchholz_blc.py 2
python3 buchholz_blc.py 11 --copies 3
~~~

For arbitrary OT lists the Python API is equally direct.

~~~python
import buchholz as b
from buchholz_blc import compile_blc

print(compile_blc(b.step(b.diagonal(2), 3)))
~~~

At two copies the direct programs for $B_2$ and $B_{11}$ take 567 and 2,817 bits. The tiny fixed programs above get their staircases by expanding the term itself, and have a different input convention.

## What changed

The distinction between two and three copies is quantitative in this construction. The extra link improves the path minimum by one at equal height. It also makes the fan exact after lowering to label one. The ability to carry a context was already present with two copies. [Patcail's question on the last page](https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/export?format=pdf#page=26) was the motivation for checking this distinction.

~~~sh
python3 -O verify_87.py
python3 -O hydra_buchholz.py
python3 -m unittest test_buchholz
~~~

[Launch](../hydra_buchholz.py) · [Replay](../check_buchholz.py) · [Tests](../test_buchholz.py)

The 87-bit launch uses 18 raw moves, 84 trims and 68 fans. The 94-bit launch uses 14 raw moves, 87 trims and 74 fans. The tests replay finite certificates and exercise the branch compiler at increasing requests. The transfinite and numerical inductions remain handwritten and would benefit from independent review.
