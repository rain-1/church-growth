# 319. A copy moves exactly five levels

Can deleting a copy make termination harder to prove? In [note 315](315-hydras.md) we followed a generalization of Tromp's operator by a terminating hydra game. The proof required at least as many new copies as trailing arguments. The first open case in the [census](317-census.md) has only two copies and three arguments.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, $X_{i+1}=H X_i$. On positive inputs D gives $X_n M M M$. D gives the identity at zero.

**Result.** With any positive numeral as seed and any positive numerals as the three arguments, $X_h$ returns a positive literal numeral for $0\le h\le3$. We can also add arbitrarily many positive numeral operands on the left at each stage as specified below. [Note 320](320-window.md) gets through height four. [Note 321](321-domains.md) gives the six source programs and relates their entire domains.

## The invariant

More generally use $d$ trailing arguments and $c$ copies. In the tree convention for an application $U V$ append U as the last child of the root of V. An atom of label i means $X_i$. Each atom remembers its own positive seed. The top d layers, meaning depths zero through $d-1$, must be labelled zero.

Follow the rightmost leaf. A zero leaf of numerical index k at depth at least two is removed and its residual parent repeated k times. This is $C_k B A=B^{[k]}A$. At depth one save the outer numeral and remove the leaf. At the end restore these powers, using $C_k C_m=C_{m^k}$ for positive indices. At a positive head b, call its d-th ancestor w. Let W be the subtree at w without the last child. Replace the head by W applied to c copies of $X_{b-1}$, leaving the old arguments in place. In tree form this gives a chain of c new nodes over W. This follows directly from

$$
X_b\,a_{d-1}\cdots a_1\,y
=y\,\underbrace{X_{b-1}\ldots X_{b-1}}_{c}\,a_{d-1}\cdots a_1\,y .
$$

At depth j the new copy of W starts at $j+c$. Its old location was $j-d$. **Every node of the copied tree moves exactly $d+c$ levels.** Repeating a parent changes no surviving depth. Thus every old label retains its depth modulo $d+c$, even when it is copied.

## A finite sufficient test

Take a set of possible pairs (depth residue, positive label). Close under
$(r,b)\mapsto(r+j,b-1)$ for $0\le j<c$ when $b>1$, reducing positions modulo $d+c$. There are finitely many pairs for any finite initial tree. Seek strictly positive integer priorities $P(r,b)$ with the following strict inequalities.

1. Each pair outranks the pairs it generates.
2. Each pair also outranks every allowed positive pair in residues $r+c,\ldots,r+d-1$. This range is empty for $c\ge d$.

The second rule protects the part of W now visible near the head. All zero nodes have priority zero. These inequalities are equivalent to acyclicity of a finite directed graph. A sink receives 1, any other vertex receives one plus the maximum of its successors' priorities.

**Why it works.** Paint each node by the maximum priority among itself and its descendants at distances less than d. At an expansion of priority B the new subtree's painted root is strictly below B. All outside paints can only decrease. All priorities in W itself are preserved, and all its paints are unchanged except for the root where a child was removed. Zero steps have exactly the old simulation.

For completeness let the nearest ancestor painted below B be at distance $d+s$. It exists since the painted root is zero. Use the nested move from [note 315](315-hydras.md) with $1+\max(0,c-s)$ contexts, each re-rooted at $B-1$. Prune side branches and contract intermediate nodes of the outer contexts into their roots. In the innermost context keep W and $\min(s,c)$ nodes over it, contracting the extra prefix if needed. All contracted children had paint at least B. The $p$-th retained node above W, counting from one, has to see the inserted priorities and the part of W within its window. For $p<s$ the old node there saw that part and was at least B. For $p\ge s$ the nearest lower ancestor already saw that part, so $B-1$ suffices. If $s>c$, the new top was re-rooted at $B-1$ and rule 2 protects it. At $s=0$ the re-rooted w also suffices. Lower to the exact target. This gives a nonempty descent for every raw step, proving termination by the root lemma of note 315.

## Three heights in two copies

Measure residues relative to the initial positive level. Starting with $(0,3)$ at $d=3,c=2$ the complete positive table is

| Residue | Raw 1 | Raw 2 | Raw 3 |
|---|---:|---:|---:|
| 0 | 2 | 3 | 4 |
| 1 | 1 | 2 | |
| 2 | 1 | | |

In particular a 1 at residue zero can expose another 1 at residue two. The proof has room for that move. This certificate works for **any saturated finite tree** with positive pairs in the table. The numerical indices, number of siblings, and zero subtrees can be arbitrary.

At height four these rules have a cycle. For example $(0,1)$ outranks $(2,2)$ by exposure, which outranks $(3,1)$ by insertion, which outranks $(0,1)$ by exposure. This excludes only this priority scheme.

~~~sh
python3 -c 'import hydra_phase as p; print(p.infer(3, 2, [(0, 3)]))'
python3 -m unittest test_hydra_phase.Certificates.test_phase
~~~

[The solver](../hydra_phase.py) produces priorities and checks the graph inequalities separately. [The move compiler](../hydra_stack.py) constructs finite descents for supplied examples. The unbounded conclusion for each accepted set of pairs is a mathematical proof.
