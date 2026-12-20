# Case 276 spends exactly one level per update

[Case 276](../results/cases41.csv) is `00010110000101011000011100001101101011010`. Write M = Cₙ, R a b = b a.

    Tₓ a = x (R a)
    X₀ = M
    Xᵢ₊₁ = Xᵢ T_{Xᵢ} Xᵢ M
    answer = Xₙ.

**Theorem.** The answer has a full β-normal form equal to a Church numeral on every input. For odd n ≥ 3 every intermediate state X₁ through Xₙ₋₁ has a normal form that fails the numeral test. For even n ≥ 2 every state is numerical. No η rule is used.

## The trap

My preliminary calculation predicted failure at input 14. It used the wrong tower. When x = Cₚ, Tₓ a = (R a)^p. The next step is (R ((R a)^p))^p. The inner power is **one argument** to R. Even for p = 2 a fresh b receives two copies of λz.z a a. Flattening the two layers into four a arguments changes the term. The final checker includes a negative control for precisely this mistake. No rejection at 14 is used.

Fix n ≥ 2. At a numerical state V = Cₚ of parity n and index at least n, start a block

    B₀ = V
    Bᵢ₊₁ b = b [Bᵢ]ₚ.

Here [u]ₖ means k consecutive arguments. The next program state is Bₚ M because V T_V V iterates T_V on V exactly p times.

## Building the block

Let N range over numerals of the same parity and index at least n. Every Bᵢ Bᵢ is numerical. For even p, Bᵢ N is numerical. For odd p, Bᵢ² N is numerical. Here is the induction from [note 135](135-runs.md).

All properties hold at V. For B with these properties, N B B = B^q B with q the index of N. After B B there are q−1 applications on a numeral. In the odd case q−1 is even, so these pair up. Hence appending pairs of B preserves numericality. For Y b = b [B]ₚ this proves the required action of Y or Y² on N. Also Y Y = B [B]_(2p−1), numerical by the diagonal B B and p−1 further pairs.

Consequently even inputs give a numerical reset at every update. For odd p the first program update from V gives Bₚ M = M [Bₚ₋₁]ₚ. Pairing all but the last argument leaves N Bₚ₋₁, an odd power of Bₚ₋₁.

## Feeding the block back to itself

Suppose X = Bᵢ^r with i positive, p and r odd. Put Y = Bᵢ₋₁ and d = pr. Then X b = b [Y]d. We can now compute the part of the update before the last two arguments.

    X Tₓ = Tₓ Y [Y]_(d−1)
         = X (R Y) [Y]_(d−1)
         = R Y [Y]_(2d−1)
         = Y Y [Y]_(2d−2).

The diagonal and the remaining pairs give a numeral. Therefore X Tₓ X M = N X M, an odd power of Bᵢ acting on M. Again this appends an odd number of Y arguments to M, giving N′ Y. The level has dropped by exactly one. At level zero the result is numerical. At every positive level the bound variable at the head of the single abstraction prevents a second leading lambda.

Starting at M takes one step to level n−1. The clock provides exactly n−1 more steps.

## Executable family

[returns41.py](../returns41.py) allows the same homogeneous numerical tree for the seed and the clock. It also allows any such tree as the last operand in the update, followed after the loop by numerical arguments. The proof uses only parity and the matching height. Run `python3 -m unittest test_round16.Mathematics.test_runs` for the open equation and refusal controls, then `python3 round16.py` for replay including zero and one.
