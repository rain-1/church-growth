# 535. Eight units in four edges

[Lean inequalities](../Church/FieldCost.lean) · [Path proof](340-paths.md) · [The sibling argument](534-caps.md)

Can one tighten the upper bound for the 61-bit hydra simply by changing the cost of each path? Even if going up and down interact arbitrarily, eight strict integer comparisons intervene in the space of four edges. This explains why the sibling information in [534](534-caps.md) is useful.

## The question

Take $H=\lambda g a b y.y\,g\,g\,a\,b\,y$, $P=\lambda m.m\,H\,m\,m\,m\,m$. Supply the Church numeral $M=C_n=\lambda f x.f^{[n]}x$ separately. Use full β-normalization without η and write $p(n)$ for the literal output index at $n\ge1$. The [existing termination theorem](356-reserves.md) applies. We study which integer inequalities can certify a step in a particular comparison with a terminating tree game.

Write $X_0=M$, $X_{b+1}=H X_b$. The application tree attaches the operator as the last child of the operand. Starting from $X_n M M M$, an active zero repeats its residual parent or saves one application at depth one. At a positive head of label $b+1$ we have

$$
X_{b+1}\,A\,B\,W\longrightarrow^* W\,X_b\,X_b\,A\,B\,W.
$$

Draw the active path downwards. Each capital letter includes its earlier children. The final copy $W'$ preserves all those earlier children and omits the original active child.

~~~text
before     W → B → A → head
after      W → B → A → L₀ → L₁ → W′
~~~

Both links $L_0,L_1$ have label $b$. Each old source in the copied subtree has moved down five edges.

## The cost model

For a receiver $s$ and source $t$ let $(i,j)$ be the lengths of the upward and downward parts of the shortest tree path from $s$ to $t$. Give $s$ the maximum over sources $t$ of

$$
m\,\mathrm{label}(t)-C(i,j)
$$

for any integer-valued table $C$. We impose two of the tests used in the [path argument](340-paths.md#the-geometry-of-a-copy).

1. To put the first new link strictly below the old intermediates $A,B$, compare each relevant contribution at $L_0$ strictly with that of the corresponding *same old source* at both intermediates. For a copied source compare with its original.
2. To protect receivers in $W'$, compare the contribution of the second new link to that of the old head at the corresponding old receiver. Require a weak decrease.

These tests are imposed on the individual contributions, before taking maxima, for all local shapes. They can be stronger than a comparison of the maxima. We need only the instances below.

**Theorem.** Under these tests $m\ge8$. The conclusion is independent of whether $C(i,j)$ separates into an upward and a downward cost. It does not require the table to be monotone.

## The proof fits on one path diagram

Take a source $j$ edges into one of the indicated residual subtrees, with $j=0$ allowing the root itself. In the first row the source at $L_0$ is seen inside the new copy. In the other rows it is on the original side. The source label cancels and the direction reverses because costs are subtracted.

| Source | From $L_0$ | Old receiver | From that receiver | Required inequality |
|---|---|---|---|---|
| $W'$ | $(0,j+2)$ | $A$ | $(2,j)$ | $C(0,j+2)>C(2,j)$ |
| $B$ | $(2,j)$ | $A$ | $(1,j)$ | $C(2,j)>C(1,j)$ |
| $A$ | $(1,j)$ | $B$ | $(0,j+1)$ | $C(1,j)>C(0,j+1)$ |

Splice together the first row at zero, all three rows at one and two, and the last row at three. The resulting chain has eight strict inequalities.

$$
\begin{aligned}
 C(2,0)&< C(0,2)<C(1,1)<C(2,1)<C(0,3)\\
       &< C(1,2)<C(2,2)<C(0,4)<C(1,3).
\end{aligned}
$$

Now take a receiver that is an earlier child of $W$. Its old path to the head went up one edge and down three. Inside $W'$ the path from its copy to $L_1$ goes up two. Test 2 gives

$$
 mb-C(2,0)\le m(b+1)-C(1,3).
$$

Thus $m\ge C(1,3)-C(2,0)\ge8$. The choice $C(i,j)=U(i)+3j$ with $U(0)=0,U(1)=4,U(2)=5$ gives the consecutive integers from 5 through 13 in the display. Eight is exact for these tests. The example alone is insufficient to certify an entire simulation.

## Phases and nonlinear prices

One might use a different cost table for each source phase $r$, the source depth modulo five. For fixed $r,i,j$ this also determines the receiver phase. Allow an arbitrary integer weight $w_r(b)$ in place of $mb$. The copied source keeps its phase, so the same chain applies separately to every $C_r$ provided the source tests are imposed uniformly across the phases.

The new link $L_1$ is one level deeper than the old head. With phase addition modulo five, test 2 becomes

$$
w_{r+1}(b)-C_{r+1}(2,0)
 \le w_r(b+1)-C_r(1,3).
$$

Put $g_r(b)=w_r(b)-C_r(2,0)$. We obtain $g_r(b+1)\ge g_{r+1}(b)+8$. After five applications the offset cancels, giving

$$
w_r(b+5)\ge w_r(b)+40.
$$

A fixed phase adjustment therefore cannot buy a smaller long-run coefficient within these tests.

## Scope and replay

[Five moves](536-five.md) gives a different obstruction for the new sibling method, which can get down to four units.

[Report 534](534-caps.md) permits a controlled increase at the copied root when the order of the waiting siblings supplies the needed margin. It uses additional reserve coordinates and need not compare each source separately. The obstruction leaves that argument intact. It says nothing about the actual ratio of $p(n)$ to $E(n)$, or about whether all the local configurations can occur in a single run.

~~~sh
lake build Church.FieldCost
lake env lean Church/FieldCost.lean
~~~

Lean checks the integer gap, slope, equality example, one-step phase inequality and five-step consequence. The interpretation of the path lengths and the choice of sufficient conditions are the mathematical argument above. No evaluation of the hydra is required.
