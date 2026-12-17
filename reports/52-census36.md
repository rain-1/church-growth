# Nine inputs suffice through 36 bits

For each closed binary lambda program F require F Cₙ to have full β-normal form exactly Cₖ for some k on every n≥0. No η conversion. A counterexample can diverge or normalize to another shape. At exactly 36 bits the [ledger](../results/36/strict.csv.gz) has 11,148,652 programs, **1,321,927 yes** and **9,826,725 no**. Combined with [35 bits](44-observations.md) this gives 2,947,058 yes among 24,325,850 programs.

Every no has a witness at most eight. Exactly one needs eight, by [the depth proof](51-depth.md). Thus 0 through 8 is the shortest sufficient initial segment. This statement concerns mathematical numericality on those inputs. Running for a fixed amount of time does not implement the test.

[extend.py](../extend.py) leaves 385 cases. [The supplement](../results/36/resolutions.csv) includes 308 settled by the existing [carrier](35-carriers.md), [higher-order](37-stacks.md), [power](43-six.md) and [observation](44-observations.md) procedures and related reductions. The other 77 programs simplify to 75 distinct terms. [tier36.py](../tier36.py) pins those trees by digest. C numbers below refer to the supplement. These include manual family proofs as well as automatic checks. The input column on a yes gives a starting input for the tail proof, on a no a sufficient witness, possibly later than the first.

## Negative certificates

[Note 50](50-stack.md) proves C5, C7, C68–72 and C74 head divergent on their recorded inputs. [Note 51](51-depth.md) handles C36, C39 and C53. The finite power calculus detects too many binders in C35 and C63 at seven.

C66 is particularly close to [the champion](39-diagonals.md). Write M=C₃, K u v=u, B t a = a a t a (K a). Then B B M evaluates to X₂₇ (K M) for X₀=M, Xᵢ₊₁=B Xᵢ. Observe Xᵢ on M, K M and K² M, writing 0,1,2 for these values. The first row for X₁ is (1,0,1). Indeed the first probe iterates M on M 27 times then supplies K M. A positive numeral applied to K M returns K M. The second iterates M three times from K M then supplies K² M. The third always gives K M by cancellation.

To update a row, iterate it 27 times from 0 and apply that result to 1. Iterate it three times from 1 and apply that result to 2. Append 1. This follows by substituting each probe into B, using M (Kʲ M)=Kʲ M for j=1,2. The rows are

    101 → 021 → 111 → 001 → 121 → 011 → 101.

Thus X₂₇ gives 1 on the second probe, an extra binder. The check in `table` deals only with the three observations, even though ordinary evaluation can build very large numerals.

## Positive certificates

Throughout take n≥2, M=Cₙ, Z=C₀, P=M M, I x=x, D x=x x, R a b=b a. A numerical value N below has index at least two. Numerical values are closed under application. A positive composition power of K u equals K u. Juxtaposition associates left. The code checks 0 and 1 separately except for the three closed arithmetic families treated for all inputs below.

### Erasing operands

* C1 uses Rⁿ a (K a)=a inside λa.M a. C3 uses (Rⁿ I)(Rⁿ I)=I by cancelling reversals, inside a constant abstraction. In C2 let J append Z. The body self-applies J to the power n². This gives a string of 2n² copies of Z, reducing to I by alternation. Both constant abstractions give Z.
* C4 and C6 reduce to A A with A x=x (x M). Now A M is numerical and A A=A (A M).
* C8 strips n constant binders by D from K to the power n+1 on I, giving Z. C9 builds n binders on M since M (K a)=K a, then strips them. C10 and C14–16,19 strip one at each step from n binders on Z or M. In C19 use (M a) a=a a for constant a. C17 also strips one while a a is constant, and ends with M M. C18 strips two while possible, then stays numerical since the update is a a M. C20 supplies n² copies of M to n binders on M.
* In C13 the first K gives Kⁿ I, the remaining n−1 give K I=Z. In C21 and C26 the last reversal lets K P or K M discard its operand. In C22 and C37, M K supplied n copies of M gives K M. Supplying Z gives M, and iterating K M on M gives M. C38 reverses at the last step against K M, leaving M as the iterated operation.
* C31–33 first produce K to the power n−1 on M, since Kⁿ M consumes one operand and the outer M preserves a constant. The outer a then removes one per step. C41 supplies n identities to K² P then M. After the two erasures P I=I.
* C43 starts at M K. Its first update a M a gives n−1 binders on M. Each further step removes two if possible, with one binder giving M (K M)=K M. The final M clears that binder. With no binders, the update preserves numericality. C44 supplies n²+1 copies of M to M K.
* C48 and C49 start at K M. On N their updates give K N, on K N they give N N and N M respectively. C50 precomposes M with D n times, and D (K M)=M. C51 supplies n+1 copies of K M to M, alternating between K M and M, then supplies M.

### A number can become a list

Write Wₖ(X) z=z X … X with k copies of X. For numerical X this takes numerical arguments to numerals. If a=N has index x, the update a (R a) gives Wₓ(N). On W=Wₖ(X) with k≥2 the same update gives X W followed by k−1 copies of X. Since X W is a power of W, one copy suffices to get back to a numeral.

* C23 starts at K M and moves to M, then alternates as above. A final Z on the right gives Z from a numeral, or a numeral from a list since Z X=I. C52 starts at M and ends with K M then M. A list consumes K M by returning M on its first copy, and a numeral preserves K M.
* In C24 and C27 let J append M. The accumulator stays a positive composition power a of J. In C24 a a is numerical, so (a a) a is another such power. In C27 use (a M) a. Supplying K M or I gives a numeral. C25 uses a power of D instead, updates by (a M) a and ends on K M.
* C28 starts X₀=K M and forms Xᵢ₊₁=R (Xᵢ M). Thus Xᵢ M stays numerical, and Xₙ I gives Xₙ₋₁ M. C29 and C30 start with value M at I and update that value y by M y or y M.
* C34 sends N of index x to Wₓ(M) (K Z). For x≥3 the result is numerical and has index at least n. At n=2 the two updates give I then Z. In C42 start at the nth power of J. The first update a (K a) gives a supplied n−1 copies of M. Thereafter N and K N alternate until the final M.
* C61 supplies n zeros to K² M, then two copies of M. After two zeros the state is M, then Z and I alternate. C62 precomposes M with b ↦ b (K b), which exchanges M and K M. C64 updates the value at M by appending K M, starting at P and alternating K M and M. Both end by supplying M.

### Higher-order actions

C11,40,47,54–56,58 use [note 51](51-depth.md). For C46 and C57 put V(a) b=b (b a). For numerical X, J=V(X) acts numerically on numerical arguments. It also sends any positive power y of J to a numeral since y X is numerical and y (y X) is then numerical.

C57 appends V(M) repeatedly from I. The states after the first are powers of V(M) or numerals by the preceding rule. C46 updates a to a (V(a)) from K M. The first step gives M. From a numeral X of index x the next step gives W=J to the power x. Put T=V(W). Then J T=T (T X). Here T X=X (X W) is a positive power y of J. Now T y=y (y W) is numerical because W is itself a power of J and y W is numerical. Hence W T is numerical. Both programs finish on M.

C45 forms X₀=K M, Xᵢ₊₁ b=b Xᵢ (K Xᵢ). Inductively Xᵢ M=M and Xᵢ (K Xᵢ)=M. Indeed Xᵢ₊₁ M iterates Xᵢ on K Xᵢ, and Xᵢ₊₁ (K Xᵢ₊₁) reduces to Xᵢ₊₁ (K Xᵢ), then Xᵢ (K Xᵢ). C59 and C60 are the S and T constructors of [note 39](39-diagonals.md) acting on I then M. At I both give the preceding self-pair, proved numerical there.

For C65 let B t a=a t (K a) (a a). Then B B M = (Bⁿ (K M)) P. Every B t fixes K N, since N (K² N) N=K N. Thus if t fixes all K N then B t takes N to N, by iterating t from K N and supplying N N. Two levels suffice. For C67 let B t a=t (a t I) a. Then B B M = (Bⁿ⁺¹ I) M. Each level X from I satisfies X I=I, hence (B X) M=X I M=M.

### Closed arithmetic

C12 has two spellings. With Q=C₂ both Q (Q Q) Q and Q Q Q Q give C₆₅₅₃₆. C73 has A x=x Q x. Then A A=A Q A=C₁₆ A, iterating A sixteen times on the input. A Z=Z and A takes every positive numeral of index x to the numeral indexed by x raised to 2^x. C75 normalizes to λx.x (x (x I)) x. Every Church numeral takes I to I, even at zero, so the result is the input.

## Replay

On goblin, with assertions enabled, run

    python3 extend.py 36 --jobs 12
    python3 tier36.py
    python3 -m unittest test_tier36

The growth files used by the last test are committed. See [note 53](53-ceiling.md) to regenerate them. The census uses mathematical arguments and code, without proof-assistant verification. The positive cases above with ordinary numerical or list recurrences are primitive recursive on indices by the indicated finite updates. A repeated append or composition runs a primitive recursive loop over its stored count. Notes 51 and 53 treat variable depth separately.
