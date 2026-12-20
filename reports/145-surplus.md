# Cases 126, 140 and 251 forget the height

Write K a b = a, I a = a, R a b = b a and M = Cₙ. These [three programs](../results/cases41.csv) all give Church numerals in full β-normal form on every input, using no η rule. In cases 126 and 140 the answer is exactly C₀ for every n, including the two [directly checked inputs](../test_round16.py) zero and one.

## Case 126 spends more than it saves

`00010101011001101000011000001100110100010` starts at M M, iterates X ↦ X K with clock M (M M), then applies the result to I. For n ≥ 2 set p = nⁿ and h = pⁿ. With [K]ⱼ denoting j consecutive arguments, the state is

    Cₚ [K]ₕ = (K^p K) [K]_(h−2).

The first K makes the iterator, the second is its operand. Each of the next p arguments strips one wrapper. Both p and h have parity n, and h ≥ p+2. The remaining even number of arguments alternates K and K K, ending on K since K K K = K. The final I gives K I = C₀.

The checker compares trees without evaluating them. For n ≥ 2 a parent with indices a,b has index b^a, at least twice either child. So a count containing the seed tree as a proper subtree guarantees the surplus. An additional multiplicative clock or an odd run of three or more K arguments per step also suffices when a factor contains the seed. The checker reduces the suffix on K and requires a numerical tree or literal zero.

## Case 251 spends two arguments per step

`00010101101000010110110110010110100000110` starts from a stack builder.

The seed is (M M) K and each of p updates supplies M M. Thus the state is K^p applied to 2p consecutive M arguments. The first starts the stack and p more strip it. The remaining arguments act on M, so the result is numerical.

More generally start at Cₚ K and append a nonempty fixed list of numerical trees per update. A count at least p suffices if the list has at least two members, the count is strictly larger than p, or there is a further numerical argument. The checker verifies this bound and all remaining operands.

## Case 140 puts the tower on its own diagonal

`00010101011010000001101100010000001110110` builds X₀ = I, Xᵢ₊₁ = R Xᵢ for p steps and gives the result D a b = a a. For arbitrary u,v the open identity R u (R v) = u v follows by two β steps. In particular

    Xₚ D = K (Xₚ₋₁ Xₚ₋₁) = K (I I) = C₀.

[The mirror rule](../returns41.py) tests a fresh variable x in place of Xₚ₋₁ and replaces an exposed x x by the seed diagonal. It also checks the form K (x x) by open β reduction. No substitution is made below a binder. Reduction of the rest must establish numericality without any assumption about x. This permits many other seeds and probes.

Run `python3 -m unittest test_round16.Mathematics.test_examples` and `python3 round16.py`. The test named test_spike checks the two zero outputs at zero and one by direct β reduction. Neither the surplus nor the diagonal argument predicts what happens when its premises fail.
