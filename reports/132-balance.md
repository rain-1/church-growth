# Counting ignored arguments with an unknown clock

Let K a b = a, I b = b, Z = K I = C₀, M = Cₙ. Write Sⱼ = Kʲ I, with S₀ = I. These are β equations, with no η conversion. We want a literal Church numeral in full normal form. All the following proofs apply from n = 2. [Round 14](../round14.py) checks zero and one independently on the original expressions.

## An inverse without looking at the discarded argument

In [case 263](../results/cases41.csv) the seed is Kⁿ M and the update is G x b = x (K b) b. For an arbitrary abstraction u,

    G (K u) = λb.u b = u.

The last step follows by reducing u to a lambda and contracting the application under b. This requires no general η principle. The next n updates therefore recover M. Case 257 does this at height nⁿ and 352 at n² with G x = x I.

[balance41.py](../balance41.py) compares the producer and consumer clocks as multisets of numerical factors. It substitutes K v into the update with v fresh. It requires the result to reduce to v or λb.v b. The base can be Z or any application tree of M's, hence an abstraction, as are all the intermediate stacks. A constant function may discard an arbitrarily complicated argument. Thirty different expressions pass this test.

## Equations on three probes

Let Y = G X. The other rules check open β equations with X and v free, by reducing both sides to a common term. A positive numerical clock C of index h may itself be an application tree of M's. In the repeated tests Xₕ is built by h updates, then **applied h times** to a starting argument.

* **Undo, case 167.** Y Z = X and Y M = Eⁿ X where E a = a Z. Thus Xₙ M = Xₙ₋₁ followed by n copies of Z, reducing to X₀ Z. For seeds I and positive numerals this is Z. For K M it is M.
* **Drop, case 183.** Y I = K (X I), Y (K v) = v and Y M = M (K (M X I)). From a seed I or a positive numeral, Xᵢ I = Sᵢ. Hence Xₙ₋₁ iterated n times on I first gives Sₙ₋₁ and then pops all n−1 wrappers. The outer positive M repeats a constant and Xₙ M = K I.
* **Echo, case 315.** Y I = K (X I), Y (K v) = K (v I), Y C = K (C X I). Again Xᵢ I = Sᵢ, now also allowing seed Z. Positive levels send Sⱼ to S_max(1,j−1) when j ≥ 1. So Xₕ₋₁ iterated h times on I stops at S₁. The first Xₕ on C gives S₂, and the remaining h−1 copies give S₁.
* **Grow, case 329.** X₀ = Z, Y (K v) = v and Y C = C (K (X C)). Thus Xᵢ C = Sᵢ. The first copy of Xₕ on C gives Sₕ and the remaining h−1 copies leave S₁.
* **Fixed, case 317.** Y (K v) = K v. Every positive stage fixes Z without any condition on its seed.
* **Send, case 330.** X₀ = K M and Y b = b (X K). Induction gives Xᵢ b = b (Kⁱ⁻¹ M) for i ≥ 1. Hence Xₕ repeated h times on C appends h copies of Kʰ⁻¹ M. The first is a constant function and survives positive iteration, the rest strip its h−1 wrappers. The answer is M.

The same counting idea gives case 279. Put L a b = a (K b). Each update sends x to Lⁿ x I = x Sₙ. After n updates from M, the first argument makes Sₙ and the next n−1 leave Z.

## A descending diagonal

Case 188 uses Y b = b (b (K X)), X₀ = K M and final argument D a = a a. A positive stage sends K v to v. Also Y D = X X and Y Y = Y X = X (X (K X)). Whenever X is a positive stage the last term is X X. For the seed K M both the seed diagonal and the first positive diagonal give M. The same proof with seed K Z gives Z. Thus any positive number of updates followed by D gives a numeral. The checker allows products of homogeneous clocks here.

Run `python3 -m unittest test_round14.Mathematics.test_balance` or `python3 round14.py`. These are sufficient equations. Failure of an open equation does not establish a counterexample. [The next note](133-boundary.md) treats the cases where the behavior changes near the end of the stack.
