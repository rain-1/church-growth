# 467. Nine copies beat forty at the same 57 bits

Here is the best 57-bit source in a class of programs that expand a single 33-bit operator into a tree. It beats the best 55-bit source in this class and loses to the best 59-bit source. The [full list](../results/trees60.tsv) includes a shortest source for every tree obtainable through 60 bits.

~~~text
M = λf z.f (f z)
H = λf y.y M f y
L = λu.u u u
(λx.x (x H)) L
010001100110000001010110000001110011101011010000101101010
~~~

We score the unshared BLC syntax of the full β-normal form, without η. Write applications left to right with brackets for iteration. Use the rows from [466](466-ladder.md). An H leaf has label zero. An application of trees labeled i and j has label $c_i(j)$. A tree labeled k has score $33+28k$.

## Making a copy count

The source reduces to $L(L H)$, hence three copies of $L H$ applied left to right. Each of those three copies has the same label $u=c_1(0)=65536$. Let $v=c_u(0)$ and $w=c_v(0)$, the labels of the four- and five-leaf left spines. The new label is

$$
 c_t(u),\qquad t=c_u(u)>v.
$$

Both coordinates increase the result strictly, so $c_t(u)>w$. The first two copies use u **both** to choose a row and to supply the initial argument of that row. The third copy promotes that result to a row index again.

Compare another literal 57-bit source, $(\lambda x.x\,x)F$ with $F=\lambda x.x(x(x H))$. It gives $F(F(F H))$. Each F triples the number of copies and adds one, giving 4, 13 and finally **40**. The first call gives label 3, the second $p=c_3^{[3]}(0)$ and the third $c_p^{[3]}(0)$. But $c_{i+1}(0)\ge c_i^{[4]}(0)$, so

$$
 p<c_4(0)<v,\qquad c_p^{[3]}(0)<c_{p+1}(0)\le w.
$$

The 40 copies even lose to the five-copy left spine. The rotation theorem of 466 concerns trees at **fixed leaf count**. Here we pay for the program that builds the tree.

## Comparing labels without expanding them

Use the following two rules whenever $i<k$. They follow from the four-call inequality, monotonicity and $c_i(j)\ge i+j+1$.

* If $j\le k$, then $c_i(j)<c_k(l)$. Indeed $c_{k-1}(0)\ge k$ and $c_k(0)$ allows at least three further calls of $c_{k-1}$.
* If $j\le c_i^{[2]}(0)$, then $c_i(j)\le c_i^{[3]}(0)<c_{i+1}(0)\le c_k(l)$.

In particular $t<w$ by the first rule with $i=u,k=v$, then $c_t(u)<c_w(0)$ by the same rule with $i=t,k=w$. This places the new construction below the six-copy left spine, hence below even level six of the [61-bit reference](383-triple.md) by 466.

The [comparator](../short60.py) uses these rules recursively on pairs of trees. Identical trees compare equal. A proper subtree has smaller label, as does a pair bounded coordinatewise with at least one strict inequality. All premises are checked recursively with a depth limit of 12. Failure returns unknown. For **each** budget from 33 to 60 there was a tree strictly above every other available shape. No tie-breaking on unknown pairs is necessary.

| First budget | Winning expansion | Label |
|---:|---|---|
| 33 | H | 0 |
| 43 | two H leaves | 1 |
| 47 | three in a left spine | $u$ |
| 51 | four in a left spine | $v$ |
| 55 | five in a left spine | $w$ |
| 57 | three left triples | $c_t(u)$ |
| 59 | six in a left spine | $c_w(0)$ |

The budget means **at most** this many bits. The listed winners are unique as shapes, with no uniqueness claim for program spellings.

## Which compression schemes are covered?

Take every closed one-hole source $C[H]$ of at most 60 bits. Retain it when replacing H by a fresh variable h makes $C[h]$ reduce to a binary application tree with only h leaves, including just h. Substitution of the closed H gives a reduction to the corresponding H tree, so [466](466-ladder.md) applies. Other uses may depend on the behavior of H before the surrounding code finishes. [470](470-return.md) gives an example outside the tree class.

The [generator](../pure60.cpp) reserves one distinguished leaf of cost zero and enumerates outside costs 0 through 27. Ordinary variables, binders and applications pay their usual BLC costs. Literal twos remain available independently of the distinguished leaf. The separate counting recurrence in [literal49.py](../literal49.py) checks each budget. H itself cannot fit twice.

* Of **1,027,872** contexts, **24,410** give a pure tree. The closure machine emits the rigid head and recursively checks its arguments. A binder with no operand rules out a pure tree at that position. All positive results agree with an independent Python normalization of $\lambda h.C[h]$.
* **441** checks hit the 3,000-transition or 512-depth cutoff. Each has a validated lazy-flow certificate excluding a full normal form of $\lambda h.C[h]$. This excludes a pure expansion. The status of $C[H]$ need not follow from the failed rigid probe.
* The **72** shapes consist of all 65 binary shapes through six leaves and seven more, with leaf counts 7, 7, 8, 9, 9, 15 and 40. The file uses prefix notation, `h` for H and `a` for application. A 1 in the last column marks a budget winner.

This is a computer-assisted maximum for this expansion class only. The comparison rules are handwritten and the enumeration uses the implementations below.

## Replay

Use Python 3, g++ with C++17 and the [Lambweh checkout used in 464](464-orders.md). The search validates the lazy-flow proofs before accepting the partition.

~~~sh
python3 -BO short60.py trees ../lambweh > /tmp/trees60.tsv
diff -u results/trees60.tsv /tmp/trees60.tsv
~~~
