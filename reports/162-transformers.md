# A 41-bit program that iterates the rule for making rules

Take the H in Tromp's [wCubed.lam](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/wCubed.lam) and its [derivation](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/wCubed). Let the input supply all four numbers. The result is already in our [41-bit census](../results/41/summary.csv), at zero-based rank **212276627**. The census proved numericality. Here is a growth comparison.

```text
H h f y = y h f y
R n     = n H n n n
00010101011000000001010110111011010101010
```

**R eventually beats every fixed program on the [feedback ladder](160-feedback-ladder.md)**, including the 37-bit champion and our previous 41-bit example. Even letting a primitive recursive function of the input choose the feedback level is insufficient, for any fixed accepted seed tree.

We measure the largest unshared BLC size of the full β-normal form through input N, starting at zero, without η reduction. A literal Church numeral $C_a$ scores $5a+6$. The theorem gives a lower bound at 41 bits. The maximum over all strict programs at that size remains open.

## What happens at two?

Let $f(y)=y^2$. Build the operation $T$ on functions defined by $(Tg)(y)=g^{[2^y]}(y)$, where brackets count compositions. At input two we have

$$R(2)=(T(Tf))(2)=(Tf)^{[4]}(2).$$

One step sends $y$ to $y^{2^{2^y}}$. The first step reaches **65,536**. The second step already needs an exponent of $2^{2^{65536}}$. There are two more steps to go. At three, the rule that makes T into a more powerful operation is itself repeated. We can describe all inputs with finite recursions.

## The family and its boundary

Let Q and C be nonempty binary application trees of copies of the input variable. Consider

```text
R[Q,C] n = Q(n) H n C(n) n
```

The trees stand for direct syntactic substitution. The letters C and $C_i$ distinguish a tree and a literal Church numeral. With a and b leaves respectively, the cost is $33+4(a+b)$ bits. The original R uses one leaf twice.

At zero every tree evaluates to $Z=C_0$ or $I=\lambda x.x$. Application acts as implication on the bits false and true, respectively. If Q returns Z, the answer is `Z C(Z) Z`, hence Z. If Q returns I, the answer is `H Z C(Z) Z`, hence `C(Z) Z`. This last result is Z precisely when C returns I. Strict numericality therefore requires **Q false or C true** at zero. Failure gives a normal form of four bits. At one both trees reduce to $C_1$ and the whole term reduces to $C_1$ by β alone.

Fix $n\ge2$. The numerical indices $q(n),c(n)$ of the trees are obtained by interpreting a leaf as n and an application with indices u,v as $v^u$. Work on increasing functions on $y\ge2$ that dominate squaring. For the duration of this call keep n fixed. Define

$$
f_c(y)=y^{c(n)},\quad
(T_0 g)(y)=g^{[n^y]}(y),\quad
(T_{j+1}g)(y)=(T_j^{[y]}g)(y).
$$

The brackets on $T_j$ count transformations of a **function**. The exact answer index is

$$R_{Q,C}(n)=(T_{q(n)-1} f_c)(n).$$

Indeed $C_y C_n$ has index $n^y$, so `H n` acts as $T_0$. If h acts as $T_j$, then `H h g y` iterates h on g exactly y times and evaluates the resulting function at y. This gives $T_{j+1}$. Finally $C_{c(n)}$ acting on $C_y$ gives index $y^{c(n)}$. Each level uses only finite repetitions of maps already proved numerical on this domain. Induction therefore exhibits full β-normal forms for every input, regardless of the zero bit.

## Comparing any two trees in each position

Each $T_j$ preserves increasing functions above squaring, is monotone in the function and n, and strictly increases its operand pointwise. To check the inductive step, increasing y increases both the argument and the number of transformations, each of which increases the current function. Two useful consequences are $T_{j+1}g>T_jg$ and preservation of strict inequalities on any final interval, since every intermediate argument stays in that interval.

The [tree comparison](42-tree-clocks.md) orders q and c by eventual index. Compare q first. For equal depths compare c, using the strict preservation just proved. For unequal depths we must show that even an arbitrarily large fixed seed tree loses to one extra level. Write $s(y)=y^2$ and let d denote the competing seed index. For all sufficiently large n and $y\ge n$,

$$f_d(y)=y^{d(n)}\le A_2(y)\le (T_1s)(y),$$

where $A_0=s$ and $A_{r+1}(y)=A_r^{[y]}(y)$. Indeed $A_1(z)=z^{2^z}\ge z^z$. Each internal tree node takes at most one $A_1$ step on a running bound, and the final power costs one more. Eventually the y steps in $A_2$ suffice. Also $T_0$ makes at least y calls, so iterating $T_0$ y times on s reaches at least $A_y(y)$.

For $j\ge1$ this gives $T_j f_c\ge f_d$ throughout that tail. In $T_{j+1} f_c$ spend the first transformation to reach $f_d$, the second to reach $T_j f_d$, and a third to win strictly. The smaller depth eventually has $j\ge1$. This proves the lexicographic rule even for distinct trees with equal numerical indices. Every member is increasing and unbounded on the positive tail by the same monotonicity arguments. Thus the index order gives the eventual running-maximum order.

## Why an entire feedback ladder loses

Fix a feedback seed tree B, with numerical index b, accepted as in [note 160](160-feedback-ladder.md). Write $F_k$ for its k-th feedback function. The earlier theorem supplies, eventually,

$$F_0(y)\le A_{2y+2}(y),\quad b(y)\le A_2(y),\quad
F_{k+1}(y)=y^{F_k^{[y]}(b(y))}.$$

For this comparison only, **freeze the parameter of all transformers at 2**, writing $U_j$ for these smaller operators. Put $Y_i=U_1^{[i]}s$. We claim that for every k on one common tail,

$$F_k(y)<Y_{k+2}(y).$$

First $Y_1(y)\ge A_y(y)$. Since $Y_2(y)\ge Y_1(Y_1(y))$ and $Y_1(y)>2y+2$ eventually, the base follows. Now put $g=Y_{k+2}$. The function $U_1 g$ provides at least $2^y$ calls of g from y, by comparison with $U_0 g$. Spend one to reach at least b(y), y more to simulate the feedback calls and one to cover the last power. Indeed if the current argument is z, then $g(z)\ge A_1(z)>z^z\ge y^z$. All $y+2$ calls fit for $y\ge2$. The starting threshold depends only on B.

Consequently $U_2s(n)=Y_n(n)$ already beats every fixed $F_k$ eventually. We can go further. Let $p$ be any primitive recursive rule giving a nonnegative level. Set $z=(U_2s)(n)\ge A_n(n)$. By [the diagonal bound](39-diagonals.md), eventually $z>p(n)+2$. Then

$$
(U_3s)(n)\ge ((U_2s)^{[2]})(n)=Y_z(z)>Y_{p(n)+2}(n)>F_{p(n)}(n).
$$

Here $U_3s$ makes n applications of the transformer $U_2$ to s, and $U_2g$ dominates two ordinary calls of g. Every new family member dominates $U_3s$ once $q(n)\ge4$. For an irregular schedule p, all sufficiently late competitor values are individually smaller than the increasing winner, and the finitely many early records are eventually overtaken. This proves the claim for running maxima.

## Replay

[The comparator](../tromp_ladder.py) takes two BLC programs. It recognizes both families, tests the zero condition and uses the tree order. Unsupported inputs give no verdict. The [tests](../test_ait.py) exercise 81 pairs of small trees at both boundary inputs, the census entry, feedback levels through selected examples up to 100 and negative controls. The mathematical inequalities are hand proofs.

```sh
python3 tromp_ladder.py
python3 tromp_ladder.py 00010101011000000001010110111011010101010 01000110011001101000000101011011001101010
python3 -m unittest test_ait test_feedback_ladder
```
