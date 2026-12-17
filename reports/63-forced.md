# A computation that has to finish before itself

Four of the [37-bit cases](../results/37/resolutions.csv) diverge in weak head reduction at a small input. Some of the intermediate functions have perfectly good normal forms. The trick is to find the first place where the program **demands** a particular self-application.

Use leftmost weak head evaluation of closed terms. For this proof a halt is the first exposed lambda. The census asks for full β-normalization to a Church numeral without η, so this much divergence already disqualifies a program. Write M=Cₙ and K a b=a. Superscripts on maps denote composition.

## A useful cost rule

If weak head evaluation takes d β steps, any single forward β contraction produces a term needing at most d such steps. One way to check this is to mark that redex. Commute its contraction past the head step. If it is the head step, one step is saved. Otherwise it is inside the lambda body or an argument. The head step is unchanged, and the marked redex has zero, one or several copies after substitution. Contract those copies. Induction on d applies to each successive contraction there, since the remaining head cost was at most d−1. A lambda stays a lambda in the base case. Thus arbitrary finite forward simplifications between head steps are safe for a descending-cost argument.

Also, evaluating A B to a lambda first needs the weak head of A. Say a map is strict here if its application forces the weak head of its argument before returning. A positive composition of strict maps is strict.

## Any nonlinear application tree

Let Q(b) be an application tree with at least two leaves, all b. Take X₀ to be any numeral of index at least two and put

    Xᵢ₊₁ b = Q(b) Xᵢ.

For k≥3 and numerals N,N′ of indices at least two, **Xₖ N N′ has no weak head normal form**.

Indeed Q(N) is a numeral of index q≥2. So we have q applications of Xₖ₋₁ to N′. The first gives a power b=Xⱼʳ with j=k−2≥1 and r≥2. The second demands Q(b) Xⱼ. Every X above depth zero is strict because the leftmost leaf is the operand. So is b. Exposing Q(b) demands b b. Follow the left spine to its first application b A. If A is compound, strictness demands A, and the argument recurses on a smaller tree.

But b b makes a head step and needs Xⱼ b under the remaining strict copies. That requires Q(b) Xⱼ₋₁ and hence b b again. Finite head cost would be strictly smaller than itself. This proves the claim. The proof works with any further operands as well.

[proof37.diagonal_failure](../proof37.py) recognizes arbitrary input trees for the clock, seed and both arguments. At n=3 all are at least three. C131 uses b b, C174 uses b (b b), C175 uses b b b.

## C184 hides the same obstruction behind two constants

    0100011010000001010111001101100011010
    B a b = a (b a) (K b) b
    program = (λx.x x) B

The outputs at 0,1,2,3 have respective indices 0,1,2,3. **At 4 the program diverges.** For M=C₄ put X₀=M and Xᵢ₊₁=B Xᵢ. Expansion of B B M gives X₄ (K (K M)) (K M) M. The head successively needs X₃ (K M), then X₂ M, then X₁ (M X₁).

Let F=X₁. For every numeral N of index at least two, F N=M (N M) (K N) N reduces to N N, since any positive numeral applied to K N gives K N. Hence for b=F⁴, b M is numerical, as is M (b M). We now have

    F b → M (b M) (K b) b →* b b →* F³ (F b).

Here b denotes the actual composition abstraction, obtained by reducing M F. F is strict because M forces its function operand when given a seed, and b M forces b. Thus F b needs itself after positive head cost. This also proves the inner loop for every positive power b of F and any n≥2. The two outer constant probes explain why this instance takes four levels to expose it.

## Other kinds of failure

* C73–75 at two produce Cᵧ K I, and C170 gives Cᵧ K M M, with y≥4 in each case. K repeated y times wraps its seed in y unused binders. Even after the final operand in C170 there are too many.
* C94 and C171 use the reversals Xᵢ₊₁ b=b Xᵢ from M, with an extra abstraction λc.(b Xᵢ) c. On the closed blocks used here the application reduces to an abstraction, so this wrapper contracts by β. Equivalently normalize each application on the particular closed operands before contracting the wrapper. At three we get X₃³ M or X₂³ M. By the odd-input argument of [note 51](51-depth.md) these end at positive depth. C87 iterates a ↦ a R M M three times, R a b=b a. Starting at M the first update gives X₂³. Then X₂³ R = R X₁ X₁ X₁ = (M M) X₁. The next two M operands yield a numeral of odd index z≥3 since X₁ maps odd numerals to odd numerals. The third update returns X_{z−1}³, again at positive depth.
* C99 and C181 use Y₀=M and Yᵢ₊₁ b=b (b Yᵢ). At three with k=27 the two results are Yₖ³ M and Yₖ M M. Both leave a positive power of a positive-depth Y, with one leading lambda followed by a variable head. To see this, Yᵢ N=Yᵢ₋₁ raised to the composition power x² for N=Cₓ. The simultaneous invariant is **Yᵢ² N and Yᵢ² Yᵢ are numerical**. It starts with ordinary numeral arithmetic. Indeed Yᵢ² N applies Yᵢ₋₁ to Yᵢ₋₁ exactly 2x² times. The result is numerical by the preceding double self-action and the even number of remaining copies. For the second, Yᵢ Yᵢ₋₁=Yᵢ₋₁² Yᵢ₋₁ is numerical, so Yᵢ Yᵢ=Yᵢ (Yᵢ Yᵢ₋₁) and one further Yᵢ gives the double action on a numeral. This leaves a single unpaired action in C99, and nine copies of Yₖ₋₁ on M in C181.

These last five one-binder results and four long results are shape failures. The 14 imported certificates at zero use [lambweh](https://github.com/rain-1/lambweh/tree/c14ede91e3620163afc5ed3e2789ea8fa829404a). C6 is full divergence under a binder. The remaining 13 are head divergence.

Run `python3 -m unittest test_tier37` and `python3 replay37.py ../lambweh` on goblin with the indicated checkout. The checker verifies the imported proofs against the actual applications to zero. The structural recognizers check the hypotheses above. The mathematical inductions are by hand.
