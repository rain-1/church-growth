# The numerical order through 35 bits

The [strict census](44-observations.md) brings the cumulative count to 1,625,131 always-numerical programs among 13,177,198 closed terms. The [atlas](../results/35/index.html) places **1,624,985** in **2,131 laws** spanning **2,088 layers**. All **146** [unplaced programs](../results/35/frontier.csv) have index recurrences. The [top 23 laws](45-reset.md) are settled independently of these open comparisons.

A law is equality of output sizes on a tail. Strict dominance means strict inequality on every sufficiently large input. Each ordered branch gives size in unshared BLC bits, using full β-normal forms without η. Expand the branch vectors periodically over residues 0 through 11. Dominance is strict improvement in every coordinate. Layers measure longest strict chains among placed laws. The numbers may change when more comparisons are proved.

## What has to be derived?

[order35.py](../order35.py) reuses the complete through-34 order, including the old expression aliases. For new programs it first tries [symbolic profiles](../strata.py), [arithmetic expressions](../indices.py) and [self-application models](../lifts.py). These are primitive recursive by composition and finite nested iteration. The only fresh iterated profile is g1^n, a power of Fⁿ(n). The older programs that exceed primitive recursion have separate derivations in [note 39](39-diagonals.md).

There are 200 remaining derivations. The [join table](../results/35/derivations.csv) identifies their source. O cases use [note 44](44-observations.md). Bounded β-simplification groups the other 137 into 114 trees M1–M114. Their [model table](../results/35/models.csv) gives the reduced BLC, full recurrence and, for maps, the level update. Its order is pinned by a digest of the trees. These reductions can increase program length. Only original encodings count toward the budget.

All index formulas here apply for n≥8. Values separated by a semicolon in CSV are ordered by increasing input residue starting at zero. Use M=Cₙ, X=Cₓ, Z=C₀, P=n^n, p=⌊n/2⌋, r=⌊P/2⌋. Write K a b=a, I a=a, D a=a a, R a b=b a. Put F(x)=x^x, U(b,k,s) equal to k updates y ↦ b^y starting at s, and T(k)=U(n,k,n). A superscript on a function means iteration. The cost of index k is 5k+6.

## Reading the fixed models

The following reductions justify the fixed entries in [models35.py](../models35.py). They use β-conversion, so the finite computations exhibit normalization by confluence.

* M1 composes n blocks of n uses of the same bound variable. M4 is Aⁿ A M in [note 36](36-loops.md).
* Appending M to a positive numeral is the update y ↦ n^y. From Z the first two copies give I then M. From K D they give D then C indexed by P. From λa.a I they give I then M. M3 starts with D because M (K D) M=D. M5–7 end by applying a positive numeral to Z, giving Z. These rules also give M31–34, M46, M48–51, M53, M65, M95 and M106. In M48 start at K² Cₚ. In M53 start at K³ I. In M50 the iterated operation a ↦ a I takes M to I and stays there. In M95 a positive numeral applied to I gives I. For the outer loops use Cᵥ acting k times on M, giving index n raised to v^k. In M35, M52 and M107 the update a ↦ a (a M) takes Z to I then M, then y to n^(y²).
* M47 is a compact off-by-one trap. Put B a b=a b b. Then Bⁿ(a) b is a applied to n+1 copies of b. Thus Bⁿ(Bⁿ) M is Bⁿ M followed by n copies of M. The first makes M with n+1 further copies and n−1 remain. The index is T(2n).
* M2, M28, M58, M97–98 and M108 use a ↦ a (K a), alternating X and K X for positive numerals, or I and K I. M58 first peels K² M. In M28 the clock is the current x, so the trailing X gives F(x) for even x and x for odd x, preserving parity. M69 uses K² in the update, cycling K M, M, K² M. Its clock n² is zero or one modulo three. The final M gives n at multiples of three and P elsewhere.
* M8 starts at I and alternates Z and M after the first step, which gives Z. M103 and M105 alternate M and K M from M because M (K M)=K M and (K M) a=M. M104 goes from M to K M, then alternates Cₚ and K M. Consume the final M after P steps.
* In M9 let J append M and let the current term be Jᵏ as a composition, initially k=1. Applying it to itself appends k copies to Jᵏ, so the first copy gives T(k) and the remaining k−1 give T(2k−1). The third occurrence in a a a therefore makes J repeated k T(2k−1) times. Finally Jᵏ I gives T(k−1). In M10 the first step gives R M from K M. The self-pair of R X gives X X, increasing the stored index by F. The last I retrieves it.
* For M11–17 and M23–26 use the list Wₓ z=z X … X with x copies, obtained as Cₓ (R X). Acting on I gives index U(x,x−1,x), on D gives U(x,x−1,F(x)), and on itself gives U(x,2x−1,x). D repeated x times on K X gives F^(x−1)(x), and on R X gives F^x(x). An additional application to X raises x to the answer. An enclosing X raises the answer to x. Clocks x² and F(x) follow by composition and self-application. M19–20 use the same clocks with D. M27 replaces the inner step by D via K D. M29–30 compose the outer update n² times.
* M18 first changes K X to X, then the step b (b b) sends y to (y^y)^y. M21 and M22 first change I to X, then b (b X) sends y to (x^y)^y and b b X sends y to x^(y^y). These substitutions give the inner loops printed in the ledger.
* M45 and M114 produce the same constant list Wₙ at each update. M45 applies it n times to M. M114 applies it once and appends another M. M66–67 maintain K Cᵥ with v initially n. Its self-pair exposes Cᵥ so the updates give v^n and n^v respectively. In M68 the last M makes M (K M) a=M. M70 performs n applications of D from K M then appends M. M71 peels two wrappers by D and keeps a positive numeral, then K M and M as arguments give M.
* M89 tracks the index of a M from a=I. Replacing a by a M D updates that index x to F^x(n). In M96 the update a ↦ a (R a) takes X to Wₓ. The next step gives X Wₓ followed by x−1 copies of X. The first copy starts x applications of Wₓ, then x−2 copies remain. Thus a pair updates x to H(x)=U(x,x²+x−2,x). After p pairs the final I and M reset an even state to M. An odd state is a list applied to I then M, giving the displayed odd formula.

## Map reductions and insertions

The six rows marked pairs use [note 41](41-finish.md). The rows with an update use [the compiler](45-reset.md). Start h₀(x)=x^u. In a map formula h[i,u] denotes level i for that row. A seed I or M I acts as x^1 on numerals. Repeating identity from x gives x regardless of the count. In particular M38, M56, M83, M86, M92 and M94 remain the identity.

For the remaining one-call maps, precomposition h(q(x)) gives h₀(qⁱ(x)), while postcomposition q(h(x)) gives qⁱ(h₀(x)). When the argument stays x, freeze x in the update and iterate on the previous value. For example M36 gives hᵢ(x)=x^(x^i), and M37 repeats F n times per outer step. In M59 and M109 evaluating at n gives n raised to u n^i. M60 and M110 yield T(n)^u before any final application. M62 and M112 start at n^u and take n base-n powers before any final application. These identities explain the orbit reductions in the code. Even updates with changed arguments and postcomposition remain primitive recursive by [unwinding](45-reset.md#why-the-open-comparisons-cannot-change-the-lead).

The inserter uses the [finite arithmetic comparison](34-order.md) and [orbit prover](33-towers.md). It accepts new orbits via a proved equality or two strict edges between consecutive old anchors, allowing previously inserted intermediates. Candidate sorting alone gives no placement. The [edge ledger](../results/35/orbits.csv) records the tests. Unresolved expressions keep a blank law ID.

The following extra cuts refine [the earlier ones](41-finish.md).

* Insert n^(n^(p+2)) just after the p+1 analogue and below 2^P by taking logarithms. Also 2^P < 3^P < n^r < n^(r+1) < n^P eventually. Raise n to each to locate the two new branches.
* For j=p or r, T(j)^n < F^j(n) and F^j(n)^n < T(j+1) eventually. For the first, equality at j=2 becomes strict at the next step since logₙ F²(n)>n. For the second keep the stronger T(j+1)>F^j(n)^(2n) starting at j=1, using y^(2n)>2ny logₙ y. Thus n^(T(p)^n) fits between T(p+1) and n^F^p(n). Also T(p+2) lies between n^(F^p(n)^n) and n^(n^F^p(n)). T(r+1) lies below n^F^r(n) and above every polynomial tower speed in the preceding block since r eventually exceeds every polynomial.

## Replay

On goblin, from a checkout including the earlier ledgers, with Python assertions enabled, run

    mkdir -p work
    python3 extend.py 35 --jobs 10
    python3 tier35.py
    python3 -c 'import order34; order34.generate()'
    python3 order35.py
    python3 browse35.py
    python3 -m unittest discover

The third Python command regenerates the previous edition's temporary expression stream. The symbolic order pass uses several GB of RAM. The [membership table](../results/35/members.csv.gz) covers every always-numerical program through 35 bits. The [strict ledger](../results/35/strict.csv.gz) covers only the increment. In the [frontier](../results/35/frontier.csv) expressions are indices. The [laws](../results/35/laws.csv) give sizes. Inductions, special placements and the high-level inequalities are mathematical proofs paired with executable recognizers and tests. They have not been formalized in Lean.
