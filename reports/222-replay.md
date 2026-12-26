# Both programs return one. One follows four nodes, the other 58

[Gamma](220-gamma.md) and [Arity](221-arity.md) have the same literal normal forms on zero and one. Their tree structure already differs sharply on one. We can measure it without counting administrative β reductions.

## A small exact cost calculation

Take the well-founded trees and full β convention of [note 220](220-gamma.md). Define $h(Z)=0$ and $h(J(t))=1+h(t_1)$. The readout D at $C_1$ follows exactly those branches since its argument is iterated once. We count the internal tree nodes on that path. The cost of **constructing** each node is additional.

For $P(a,b)=a\,H\,W\,b$ the height of the result depends only on the two heights $r=h(a)$ and $s=h(b)$. Write it as $p_r(s)$. W contributes one node at the leaf. At each higher level branch one retains a single copy of the preceding result. Thus $p_0(s)=s+1$.

At the next row the fold starts at its original argument of height s. For each of the s nodes on branch one it constructs an inner node, calls the preceding row once, then constructs an outer node. Consequently

$$
 p_{r+1}(s)=\big(v\mapsto 1+p_r(1+v)\big)^{[s]}(s).
$$

This proves the dependency claim by induction. Since $U$ has height one, Gamma at one has height $p_1(1)=4$. The first two recurrences simplify to

$$
 p_1(s)=4s,\qquad
 p_2(s)=4^s s+5(4^s-1)/3 .
$$

At input one Arity has built $H_2$. The inner node raises the seed height from one to two, the next operation uses that tree twice, and the outer node contributes one. Thus its height is $1+p_2(2)=58$. The full normal form at the end of either path is the eleven-bit numeral $C_1$.

We tested the count directly. In place of D and the two final inputs, supply the handler $\lambda g.S\,(g\,C_1)$ and leaf $C_0$ with S ordinary Church successor. The measured values were **4 and 58**, and the second-row values for heights zero through three were **0, 9, 57, 297**. This readout counts nodes along a chosen path. It gives neither total evaluator steps nor the size of a shortest termination proof.

## What the automatic prover recognizes

[gamma.py](../gamma.py) matches the full de Bruijn syntax of the two operators, allowing two independent changes.

* Replace the outer iteration by $Q_1(\ldots(Q_k\,\mathrm{step})\ldots)$ with a nonempty list of application trees whose leaves are the input.
* In the readout $D\,n\,n$ after the tree, replace the **first** n by any such tree.

For $n\ge2$ an application of numeral indices a to b produces index $b^a$. The outer clocks multiply their counts so their product q is at least n. The readout seed has index $c\ge n$ and the leaf value at y becomes $y^c$, still strictly above successor on $y\ge2$.

For Gamma, further diagonal applications preserve all earlier padded labels by retention in the second operand. For Arity, $q\ge n$ gives $H_{q+1}$ and we can select $k=n+1$ in the uniform theorem of note 221. Thus the same two strict inequalities hold at matching inputs for the whole family.

At one every tree is β-convertible to $C_1$. At zero every input tree is either $C_0$ or I, by the application table on those two terms. The outer bracket retains the step or acts as I. This means zero or one iterations, always giving a positive tree in either construction. The final zero ignores the seed. Consequently all accepted programs give literal $C_0,C_1$ on the two boundary inputs. Unsupported syntax has no verdict.

## Reproduction

Run in the repository root with Python 3.

~~~sh
python3 gamma.py
python3 gamma_steps.py
python3 gamma.py --csv 5 | cmp - results/gamma.csv
python3 -m unittest test_gamma test_veblen test_veblen_steps test_epsilon test_ait
~~~

Pass a closed bit string to `python3 gamma.py` for recognition. [The archive](../results/gamma.csv) uses the single input leaf as readout seed and every ordered product through five leaves as outer clock. The counts by number of leaves are 1, 2, 5, 14 and 42 per template, giving 128 distinct programs. Each one passed syntax recognition and direct observation of both boundary normal forms. The archive is a template search. It is far from a census of all programs at these lengths.

[The new tests](../test_gamma.py) include the following independent checks.

* Parse named sources and compare them to the compiled operators of 198 and 238 bits.
* Replace the final handler with one that answers a single question, whether a given path ends at a node. Compare against a separately implemented lazy tree recursion on ten sample trees, including four handler levels. All 40 paths of lengths zero through three over branch indices 0, 1, 2 are checked on each tree.
* Compare [the finitary notation calculator](../gamma_steps.py) against [the earlier finite-row rules](../veblen_steps.py). Check that its step from $\Gamma_0$ agrees with the direct recurrence. Exercise 900 reproducibly generated mixed-arity tuples, checking argument bounds, normalization and the ordering of two consecutive approximants.
* Test the absorption condition. For instance $\varphi(\Gamma_0,0)=\Gamma_0$ but $\varphi(\Gamma_0,\Gamma_0)>\Gamma_0$. An early normalization shortcut missed the requirement that **every earlier argument** be strictly smaller than the proposed absorbed value. That condition is now checked explicitly.

The calculator handles finite sums of normal atoms below SV. Tuple concatenation is for already aligned sums only. The recognizer does not depend on running the calculator. Its validity rests on the handwritten fold and cover arguments. No giant output at input two was expanded and none of these claims has been formalized in Lean.
