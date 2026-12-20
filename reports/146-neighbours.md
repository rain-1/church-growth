# Looking one level to either side of the diagonal

[Cases 169 and 174](../results/cases41.csv) start from X₀ = K M, with M = Cₙ and K a b = a. They return Xₙ M. The updates differ in where they use the second copy of b.

    169    Xᵢ₊₁ b = b (b Xᵢ) K
    174    Xᵢ₊₁ b = b Xᵢ (b K)

**Theorem.** Both always return a Church numeral in full β-normal form. We use no η conversion. Powers denote functional iteration and Kʲ v denotes j constant wrappers around v.

## Case 169 counts down a level at a time

For n ≥ 2 and a numerical argument N = C_q with q ≥ n,

    Xᵢ₊₁ N = Xᵢ^(q²) K       in general
    Xᵢ₊₁ K = K Xᵢ
    Xᵢ₊₁ (K v) = v K.

For i > 0, iterating Xᵢ on K first gives K Xᵢ₋₁, then K Xᵢ₋₂ and so on, until K X₀. Step i+1 gives X₀ K = M. For i = 0 the first step already gives M. Induct on the height up to n. There are enough iterations to reach M, and further applications of Xᵢ to M preserve M by induction. The answer is exactly M at these inputs.

## Case 174 has two different kinds of neighbour

Use n ≥ 4. In this part N means any numeral of index q ≥ n. The claim now holds at **every height**. The elementary equations for i ≥ 1 are

    Xᵢ K = Xᵢ₋₁
    Xᵢ (K v) = v v
    Xᵢ N = Xᵢ₋₁^q (N K).

We will prove Xᵢ N numerical, but the third equation eventually asks for self-application. Put

    Bᵢ = Xᵢ Xᵢ             Lᵢ = Xᵢ Xᵢ₊₁
    Dᵢ = Xᵢ Xᵢ₋₁           (i ≥ 1).

Besides numerical preservation at level i ≥ 1, maintain the following assertions.

* Dᵢ is numerical. Xᵢ repeated at least twice on K or Xᵢ is numerical.
* Lᵢ is Xᵢ^r for some r ≥ n. For i ≥ 2, Bᵢ is Xᵢ₋₁^r for some r ≥ n.
* Xᵢ Bᵢ₋₁ and Xᵢ Lᵢ are numerical.

The proof below gives an order for establishing them. Nothing about the action of the next row is assumed in the formula for Lᵢ.

### Initial row

B₀ = M. We have X₁ N = M, D₁ = M M, B₁ = K M and L₁ = M M X₁. Indeed B₁ = X₀ X₀ (X₀ K) X₀ and L₁ = X₀ X₁ (X₀ K) X₁. Thus X₁² K and X₁² X₁ are both D₁. To see the claim for L₁ use the general power calculation below.

### Reaching a numeral from a tower of constants

At row i ≥ 2 let j = i−1. In Xⱼ^q (N K) the first step gives K^(q−1) Xⱼ₋₁. Each further application to a stack of at least two wrappers removes two. At odd q the stack reaches Xⱼ₋₁ and the next step gives Dⱼ. At even q it reaches K Xⱼ₋₁, then Bⱼ₋₁, then Xⱼ Bⱼ₋₁. Even at q = 4 there is room for the last step. The previous row proves these numerical and preserves the result for all remaining iterations.

### Building the next row

For i ≥ 2 expand the second operand as well as the first to obtain

    Dᵢ = Bᵢ₋₁ Xᵢ₋₂
    Bᵢ = Dᵢ Xᵢ₋₁
    Lᵢ = Lᵢ₋₁ Xᵢ₋₂ Xᵢ.

D₂ is M. Thereafter Dᵢ is a long iteration of Xᵢ₋₂ on itself. This gives the asserted form of Bᵢ. Similarly Lᵢ₋₁ Xᵢ₋₂ is a long iteration of Xᵢ₋₁ starting with Dᵢ₋₁, so Lᵢ has the asserted form. Xᵢ² K = Dᵢ. For the self-application use Bᵢ = Xᵢ₋₁^r to get

    Xᵢ Bᵢ = (Xᵢ₋₁^r Xᵢ₋₁) (Xᵢ₋₁^r K).

Both factors are numerical by the previous row. This proves the iterations from K and Xᵢ by numerical preservation. Now at every i ≥ 1,

    Xᵢ Lᵢ = (Xᵢ^r Xᵢ₋₁) (Xᵢ^r K)

is numerical by Dᵢ and those iterations. Finally X₂ B₁ = M M. For i ≥ 3 let k = i−2. Then

    Xᵢ Bᵢ₋₁ = (Xₖ^r Xₖ₊₁) (Xₖ^r K).

The first factor visits Lₖ then Xₖ Lₖ, so it too is numerical. This closes the simultaneous induction.

Run `python3 -m unittest test_round16.Mathematics.test_examples` and `python3 round16.py`. [The recognizer](../returns41.py) accepts numerical suffixes, and arbitrary products of homogeneous clocks in 174. Replay checks the smaller inputs separately. The calculation bounds the number of steps to a numerical class, without bounding the cost of each such step.
