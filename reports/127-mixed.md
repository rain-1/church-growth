# Why even and odd inputs need different inductions

Consider four [41-bit programs](../results/cases41.csv) with seed X₀ = M = Cₙ. Write R x b = b x and S x b = b (b x).

| Case | Update on x | Answer |
|---|---|---|
| 92 | x I (R x) | Xₙ I M |
| 93 | x (x x) (R x) | Xₙ M M |
| 95 | x x (S x) | Xₙ M M |
| 98 | x M (R x) | Xₙ (K M) M |

**Claim.** All four return literal Church numerals on every Church input, in full β-normal form without η. The program height is n. The numerical exponents appearing inside an update can be vastly larger.

## Even inputs preserve observations

Let N mean an arbitrary numeral of even index at least four. Here is a small certificate for case 93. Maintain

    x N ∈ N                 x x ∈ N.

The initial numeral M satisfies both. In the update x (x x) is numerical, so the new state is Y = (R x)^q for an even q ≥ 4. One step of R x takes a numeral to a power of x. The next gives a numeral because any positive power of x on x first produces x x and then stays numerical. Thus Y N is numerical.

Starting instead from x, one step gives x x, and an even number of steps gives a positive power of x. Finally

    Y Y = (R x)^(q−1) (Y x).

The initial argument on the right is a power of x. An odd number of further steps therefore gives a numeral. This closes both observations. The same calculation gives Y (K M) M numerical, since the first step on K M gives M. The remaining odd number gives a power of x, which sends M to a numeral.

## Odd inputs come back to a numeral

For odd n ≥ 5 the checker finds a three-step orbit of classes. Start at an odd numeral N. In 93 the next state is an odd power of R N. Call it a. Both a N and a a are numerical. The following state b is an odd power of R a. Now R a alternates between numerals and odd powers of a, so b N is a power of a. Also b a is numerical and b b is numerical. Therefore b (b b) is a power of a. To finish the update, apply this power to R b.

The first a appends an odd number of copies of the initial numeral to R b. The first copy yields a power of b. Its application to the next copy yields a power of a, and the third gives a numeral. All subsequent copies and all remaining applications of a preserve numericality. Hence the third update is back in N. Every state passed the two final numerical arguments.

## A decision procedure that can mix proofs

[hybrid41.py](../hybrid41.py) chooses a method independently for each input parity. It uses the symbolic arithmetic of [note 99](99-observations.md), including positive powers with lower bound four. A tower must be outside any additional binder. Its count is at least four and has the input parity.

* For an orbit, check the final answer at each abstract state from height two until a state repeats. Application respects the classes, so the checks cover every later state.
* For induction, collect observations at height zero, one or two. Observations test the state on numerals, itself, its powers, I, zero or constant functions, sometimes with a second argument. Keep only facts still true after **one** symbolic update under the whole current conjunction. Repeat the deletion until the conjunction is invariant and check that it implies a numerical answer.

A branch may therefore use a parity assumption about every numerical exponent while still proving the conclusion at **every sufficiently large height**, independently of the height's parity. A two-step induction tied to the input parity is unnecessary. The search uses the same criteria for all programs. Every positive proof separately checks inputs zero through three.

## A smaller search finds one more proof

The checker can retry with just x N, x I, x C₀ and x (K N). This avoids exhausting the budget on irrelevant self-applications. It picked up the 44-bit source `00010100010111010100000010111010011101000110`. After simplification,

    G a b = (a b) (a b)
    X₀ = G                  Xᵢ₊₁ = G Xᵢ
    answer = Xₙ (K M).

Here X₀ (K M) = K (M M). At zero M M reduces to I, so the answer is K I = C₀. At positive inputs the first update gives M M, a positive Church numeral. Every further update applies the current answer to itself, preserving positive numericality. Only the action of the state on one constant argument mattered.

Run `python3 -m unittest test_round13.Mathematics.test_words` and `python3 round13.py`. In the ledger the first number selects the tower. The next two select even and odd proofs. A negative one denotes the orbit and a nonnegative integer gives the induction start. The four examples use induction on the even branch and the orbit on the odd branch. No growth comparison follows.
