# Reading arithmetic out of a lambda term

Let Cₙ = λf x.fⁿ x. Evaluate a closed program on Cₙ to full β-normal form, without η. A numerical program must give exactly Cₖ for some k ≥ 0 on **every** input. The output index is k, and its unshared BLC size is 5k+6.

All 283,278 numerical programs through 32 bits now have eventual formulas. The ordered [size laws](../results/32/laws.csv) cover 280,994 of them, with indices obtained by subtracting six and dividing by five. This note explains the [remaining 2,284](../results/32/indices.csv). Their formulas apply from input two. A formula need not settle a comparison with every other formula.

## Seven puzzles at 23 bits

These are the first unplaced numerical programs of the old growth atlas. Take n ≥ 2. Each row starts at the integer n and repeats the indicated operation.

| BLC | Repetitions | Operation on x |
|---|---:|---|
| 00010110000110011011010 | n | n^(x²) |
| 00010110000110011101010 | n | x^(nx) |
| 00010110000111001101010 | n | x^(nx) |
| 00010110000101101011010 | n | n^(x^x) |
| 00010110000101101101010 | n | x^(n^x) |
| 00010110000101110101010 | n | x^(x^n) |
| 00010110011000011011010 | n² | n^x |

For example, the first takes the current numeral X = Cₓ to X (X Cₙ). For positive a and b the index of Cₐ Cᵦ is b^a, by iterating the operation of taking a b-fold composition. Twice gives (n^x)^x = n^(x²). The next two programs take X to X (Cₙ X) and Cₙ (X X). These agree by commutativity of multiplication in the exponent. All three steps coincide on their first application, giving n^(n²). At the second step the first program separates from the other two. Indeed n^(x²) > x^(nx) for x > n ≥ 3 since log(x)/x is then strictly decreasing. Both operations are increasing, so the separation persists.

## An interpreter with a symbolic counter

[indices.py](../indices.py) returns an expression built from constants, n, arithmetic, powers and

    iter(k, seed, x → B) = B applied k times to seed.

Inner loops can depend on outer variables. Every loop binds a fresh variable. The checker keeps an expression for each positive index instead of forgetting its value as in [the shape interpreter](28-exchange.md). A numeral used as an operator constructs a composition power. Powers of powers multiply their counts. Identity, zero and positive numerals have separate rules. For example C₀ X reduces to I, whereas Cₐ C₀ reduces to C₀ for a positive.

A lambda closure may be identified as a numeral by applying it to two fresh rigid variables. There must be an abstraction at each opening. Running the body on the fresh seed counts links headed by the first variable. A map λz.fᵏ z can itself be stored with an index, and composition multiplies its index by the repetition count. Each probe uses distinct rigid names. This implements β only, including the distinction between I and C₁.

For an iterator with positive numeral seed, execute one step on a fresh **arbitrary positive** index x. If it returns a positive expression B, induction gives the loop above for the whole iteration. The expression may mention n. The step need only work for all positive x at the same n. The normalizer can also drop a fixed initial step when the remaining count is provably positive, or close a syntactically constant orbit. Constant, additive, multiplicative and fixed-exponent updates admit the usual closed forms. For instance k repetitions of x ↦ x^a give seed^(a^k). The depth and work limits only lose proofs.

This handles 2,244 of the extra programs. The other 40 use the following β identities, implemented as structural patterns in [arithmetic.py](../arithmetic.py). Each all-input acceptance also has separate checks at zero and one or a prior independent all-input shape proof.

## Acting on maps

Write M=Cₙ, K x y=x, D x=x x, R x y=y x and F(x)=x^x. Let T(b,h) be the tower of h copies of b, with T(b,1)=b. Consider (Sⁿ B) M with B equal to I or K M.

| S a b | Action |
|---|---|
| b (a b) | Each step raises the previous index at M to the n-th power. Both seeds give n, ending at n^(n^n). |
| a (b b) | Precompose by D. The answer is B applied to the numeral with index iter(n,n,F). |
| a b b | Each step sends the previous index x at M to n^x. Result T(n,n+1). |
| b a b | The identity on positive numerals is preserved, as is a constant map to M. Both give M at M. |

Two further rows iterate precomposition or postcomposition by a rigid f on I. After n steps both give λz.fⁿ z. Abstracting f yields M.

For A x y = y x I y, self-application A A M gives (Aⁿ I) M. Every iterate fixes I, since A f I = f I I. Therefore the last step with argument M iterates the preceding map on I, yielding I M = M. With A x y = y x (K y) y the seed is K M. For every f, A f (K M) = M (K (K M)) (K M) = K M. At n ≥ 2 the preceding map thus fixes the seed. The final application gives (K M) M = M. The variable being iterated can be enormous while the value at the distinguished seed never moves.

## Counting discarded arguments

K adds one unused binder. D or application to M removes one such binder. Applying either n times to Kⁿ M returns M. Iterating the map x ↦ x M n times on M K and then applying to M gives M as well, since the first argument builds Kⁿ M. Also (Rᵏ X) (K M) = M for every k ≥ 1. An extra M then gives index n^n. Appending I at least twice to K M gives I, so a trailing M restores M.

Write J X = X M and H = Jⁿ. Then H K and H C₀ both have index t=T(n,n−1). Their first two appended operands produce M. Each further one sends x to n^x. Feeding those results into M and then applying to M gives n^(t^n). Applying directly to M M gives (n^n)^t. Applying to two copies of M gives T(n,n+1). The related seed M C₀ equals C₀. Finally H (H (K H)) appends 2n copies of M to K H, dropping one to expose H. The next copy starts the tower with H M of height n+1. The remaining 2n−2 copies give height 3n−1.

For Dⁿ (K² M), two applications strip the wrappers, leaving u=iter(n−2,n,F). The seed M (K² M) is also K² M. Trailing applications give n^u and n^(n^u), while using the result as operand of M first gives n^(u^n) after a final M.

Both x ↦ x (K x) and J' x = x (K M) alternate M and K M. Both n^n and n² have the parity of n. Starting from I under J' enters K M at step one, so subsequent phases agree with starting from M. A final M gives n^n on the M phase and n on the K M phase. For U = (M M) J', U U begins with U (K M) followed by n^n−1 more applications of J'. This gives an odd total of 2n^n−1 steps from K M and returns M.

## Nested operations and lists

Starting at a positive numeral X of index x ≥ 2, X D (K X) strips one binder and then applies F exactly x−1 times to x. Replacing K X by K M changes the seed to n. For X (R X) I the x copies of X appended to I give T(x,x). Starting instead at K X discards the first argument and gives the same result. Replacing R X by R M with seed I gives T(n,x). These operations preserve the lower bound two and are iterated n times.

Finally let P x = x (R x). By [the list lemma](06-families.md), P² on a numeral m ≥ 2 gives H(m)=T(m,m²+m−1). Start at K M, apply P n times, then supply M. The first step gives M. Put m=iter(floor((n−1)/2),n,H). On odd n the final M is applied after a numeral, giving n^m. On even n it heads a list of m operands of index m, giving iter(m,n,x → m^x).

For Q x = x (R M), start instead at I. Two steps give M M. Two steps on any numeral m give T(n,m+1), since the list of m copies of M receives R M as its head. Consequently put m=iter(floor(n/2),1,x → T(n,x+1)). A final application to M after n steps gives n^m on even n and T(n,m+1) on odd n.

## Checks and limits

Run `python3 verify32.py` on goblin after the [census](32-census.md). At inputs 2, 3 and 4 the 2,244 generated arithmetic expressions gave 454 exact comparisons with the normal-form counter, 891 evaluator budget skips and 5,387 arithmetic skips. The proof of an enormous expression is the conversion and induction above. No skipped evaluation counts as agreement. The template arguments require mathematical review.
