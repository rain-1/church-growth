# Cases 243 and 244 append entire runs

Use M = Cₙ, K a b = a and X₀ = M. Let b [x]ᵣ denote b with r consecutive arguments x, associated to the left. This is different from iterating x on b.

    Xᵢ₊₁ b = b [Xᵢ]ᵣ
    answer = Xₙⁿ (K M) M.

The [original list](../results/cases41.csv) has r = 2 in case 243 and r = n in case 244. The latter constructs an n-fold composition of λb.b Xᵢ. **Both always have full β-normal forms equal to Church numerals, without η.**

## An even number of copies

Fix n ≥ 2. First take r even. Write N for any numeral of index at least two. Prove for every X = Xᵢ that X N and X X are numerical of index at least two. Both hold at height zero. They imply N X X is numerical, since for N of index q it is X^q X, starting with X X and continuing on numerals.

Now Y b = b [X]ᵣ sends N to a numeral by pairing up the copies. Its diagonal is

    Y Y = Y [X]ᵣ = X [X]_(2r−1).

After the initial X X the remaining 2r−2 copies also form pairs. This proves both properties.

The full answer starts with K M followed by nr copies of the previous X. The first is discarded. The odd number remaining leaves a numeral applied to one X, hence a positive power of X. The final M is enough to get a numeral.

## An odd number of copies

When n and r are both odd, restrict N to odd numerals of index at least three. Maintain X X numerical and **X² N** numerical, with the same index restrictions. At height zero these hold. Now N X X = X^q X is numerical because q−1 is even and X X is numerical. Thus Y Y is numerical as before, and Y² N appends 2r copies, also giving a numeral. For the answer, nr−1 is even, so all remaining arguments pair up before the last M.

The [checker](../orbit41.py) allows a numerical seed built from M, any positive tower height from homogeneous clocks, an outer iteration count given by any homogeneous numeral and a numerical final argument. The run length is a fixed positive number times a product of homogeneous indices. An even fixed factor suffices. For an odd factor the rule requires at least one numerical multiplier, so the odd branch occurs only at odd input. This avoids applying the parity argument when the input is even and a fixed odd run is used.

Run `python3 -m unittest test_round14.Mathematics.test_diagonal` and `python3 round14.py`. The ledger records `orbit-pairs` and `orbit-odd-pairs`. Inputs zero and one are checked separately. Neither proof estimates how large the output is.
