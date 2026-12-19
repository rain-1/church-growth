# A loop shared by 1,288 programs

The most frequent residual expression after the first round at 41–44 bits was just 31 bits long.

    0001010110000110000110100011010
    F M = M (λx.x D) (K M) M
    D a = a a         K a b = a

On Church inputs 0, 1, 2 the full β-normal forms without η are C₀, C₁, C₂₅₆. For every input **n≥3 the program has no weak head normal form**. Thus even a lazy evaluator diverges.

This was already a known rejection in the [small census](../results/32/programs.csv.gz). What surprised us was how many times it reappeared. Of the programs still open before [the separate input searches](../retry44.py), 20 at 41 bits, 34 at 42 bits, 399 at 43 bits and 835 at 44 bits reduced to this very expression. These are counts for one bounded simplifier, not counts of an entire equivalence class.

## The second copy forces evaluation

Let M=Cₙ. The iterator appends n copies of D to K M. At zero the remaining argument M releases M. At positive n the first D is discarded, leaving

    M D … D M           (n−1 copies of D).

At one this is M M=C₁. At two we get D (D M). Since D Cₐ=C_(aᵃ) for positive a, the indices go 2 → 4 → 256.

With at least two copies, M D D becomes D^[n] D, where brackets denote composition. Let A₀=D and Aᵢ₊₁=D Aᵢ. Then A₁=D D returns to itself in one head contraction. For i≥1, Aᵢ₊₁ reduces at the head to Aᵢ Aᵢ. By induction the operator has no weak head normal form, hence the application cannot expose a head either. Any remaining arguments leave this unchanged. This explains why the second surviving D forces divergence.

More generally replace K M by K applied k times to M, k≥1. The exact weak head divergence threshold is k+2. With fewer than k copies of D the last M removes one remaining wrapper. At k we have M M, and at k+1 we have D^[n] M, a finite sequence of numerical self-applications. Below k−1 the leftover wrappers prevent a Church result even though evaluation terminates. This separates the threshold for divergence from the first failure of numericality.

## How to find a short proof behind a costly input

Testing for strict numericality in order makes a large output expensive even if the next input has a one-step loop. The retry pass gives separate time budgets to each candidate input of a shared reduct. It tries a repeating head segment and then a finite flow proof of failure to normalize. It needs no successful prefix to justify a rejection. This strategy can find **a** failure without finding the first. The exact threshold above uses the separate induction.

For this term `head36.pump` on input 3 returns entry 5, exit 6, one old operand read and zero stack growth. Run `python3 -m unittest test_census44.Mathematics.test_later_pump` and `python3 audit44.py --proofs`. The latter replays the final pass's recorded rejections without search timers. Flow rejections by themselves do not establish weak head divergence.
