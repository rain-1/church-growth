# Two countdowns inside case 262

[Case 262](../results/cases41.csv) has bit string `00010110000001010101110000011011010001010`. Put M = Cₙ, I x = x, K a b = a and Z = K I. Use full β-normalization without η.

    G x b = x K x b I
    answer = Gⁿ M.

**Theorem.** The answer is Z for n ≥ 1. Input zero also gives Z. The checker uses direct reduction at zero and one.

## The second stack

For n ≥ 2 the first update gives Kⁿ⁻¹ M. At depth d ≥ 4, G consumes four arguments and adds one binder. It sends Kᵈ u to Kᵈ⁻³ u. The final few cases depend on the base.

    G (K M)    = Z
    G (K³ M)   = Z
    G Z        = Z
    G (K² M)   = F      where F b = bⁿ I.

At depth one use M (K M) = K M and M I = I. At depth three use M I = I directly. At depth two both wrappers disappear before b and I arrive, leaving M b I.

When n = 3q+1 or 3q+2, the first countdown reaches depth three or one and the next step gives Z. There is time for that step since each move removes at least one wrapper.

When n = 3q, q ≥ 1, the first countdown reaches depth two after q−1 decrements. Now F K = Kⁿ I, so

    G F = Kⁿ⁻² I.

This is a **new stack with a different base**. Its depth is 3(q−1)+1. Exactly q−1 further decrements bring it to Z. Counting the first update, both countdowns and the two boundary steps gives 2q+1 moves, at most 3q. Z absorbs every spare step.

## Case 264 removes arguments from the other end

Put E b = b I and G x b = x (x E (K b)). Again the answer is Gⁿ M. For n ≥ 2 the first step yields λb.M (b I ... I) with n−1 copies of I, since Eⁿ (K b) consumes the constant on the first step. If X has this form with j ≥ 1 copies, X E = I because E I = I and M I = I. Thus G X b = X (K b), removing one copy. At height n the result is λb.M b, reducing to M by contracting the application of the explicit numeral under the lambda.

## Case 246 hides a square

Take X₀ = M K and Xᵢ₊₁ = M Xᵢ M. The first update gives K raised to n² on M, by n groups of n pushes. A positive-depth constant stack repeated n times is the same constant. Each subsequent update therefore pops one wrapper. Height n² and a final argument leave exactly M. Further numerical arguments preserve numericality.

Run `python3 -m unittest test_round14.Mathematics.test_balance test_round14.Mathematics.test_diagonal`. The [balance](../balance41.py) and [orbit](../orbit41.py) checkers recognize these specific recurrence forms, with small inputs checked independently. The [ledger](../results/round14.csv) uses the rule names `balance-boundary`, `balance-slide` and `orbit-binder`. No general decision procedure for arbitrary countdowns is implied.
