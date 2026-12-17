# Two outer steps can settle a race between loop nests

We study the index returned by full β-normalization on Cₙ without η. A Church index k means 5k+6 unshared output bits. All inequalities in this note are eventual. C numbers are the 117 comparison cases in [the resolution file](../results/order34/resolutions.csv), in their original order within [the frontier](../results/34/frontier.csv). Integer references are **old branch ranks** in [this table](../results/34/branches.csv), independent of the new law IDs.

Put P=n^n, E(y)=n^y, F(y)=y^y, Tⱼ=Eʲ(n) and U(b,k,s) equal to k updates y ↦ b^y from s. Superscripts on functions mean iteration. The letter E has a different local meaning in the list calculations of note 41.

## How a first-step tie breaks

Take these three outer operations, repeated n times from n.

    U(x,x,n)^x          U(n,x,x)^x          U(x,x,x)^n

The common first output is Tₙ raised to n. Which ones win next? The first inner updates at the next common x are x^n, n^x and x^x. Now x is bigger than every fixed-height expression in n. The second beats the square of the first and the third beats even the xth power of the second. The remaining powers preserve a large gap, paying for the different final exponents. The three cases C49, C51 and C54 are strictly increasing as written.

This method scales because a lead in value becomes a lead in **how many inner updates the next step gets**. [races.py](../races.py) uses the [symbolic power algebra](33-towers.md) twice. It first sets x=n, then uses x as a distinguished state exceeding all fixed-height expressions. It certifies [77 adjacent relations](../results/order34/races.csv) among 78 loop nests, including 13 existing reference laws. No numerical tower samples decide the order.

Here are the conditions and proof for this inventory. The inner clock is x, nx, x², x^n, n^x or x^x. For clock x the steps are the product and power trees in the ledger, of positive height at most two in the inner variable y. For the other clocks they are E, F or y ↦ x^y. Seeds range from n to F(x), and decorations cost at most one extra power. All operations are nondecreasing in x. All states are integer powers of n.

1. At x=n, [ordinary orbit comparison](33-towers.md) supplies equality or a strict lead, hence at least a factor n. For a common clock x this lead suffices forever. Each update from y is bounded above by T indexed by 10y and below by T indexed by y. Indeed each inner step with both arguments bounded by w≥n costs at most four base-n powers from w, by direct substitution. The seed and external x fit with y+2 initial steps. The slack in heights preserves a factor n.
2. After an exact tie, compare the clocks at a common large x. For different clocks within a tied group the longer one wins by an unbounded factor in height. At equal clocks and equal inner speeds, compare seven formal inner steps using the reserve test of note 33 with D=x^10. In detail, treat x and n as constants and use base n for the enclosing towers. The checked bodies have cost at most 10x² by the cost recursion of note 33 (each constant subtree here is at most x² in the step or decoration). After seven updates the inner state exceeds D. A lead exceeding a Dth power, with any extra final height aligned as in note 33, survives all remaining updates. The actual check uses the stronger double reserve of that note. For equal orbits compare decorations directly. A final copy of the step can be moved to the seed, proving for example C58=C102 and C10=C29.
3. In the nx and x² group the possible first states are t=T indexed by n² and f=F iterated n² times on n. We have f>t⁴ by the second and third power steps and preservation. Thus even the shorter clock nf beats t². Once a fourth-power gap holds it persists, since the upper trajectory needs at most y²+2y+2 tower levels and the larger one has at least ny⁴. When the first values tie within the group, differing clocks at step two yield this same reserve. At identical clocks the comparisons above give a fourth-power gap whenever the inner paths differ.
4. For the exponential clocks put t=T indexed by P and f=F iterated P times from n. Again f>t⁴, but **n^t>f^(2n)** by the one-step head start of T indexed by P+1. For the latter inequality start at the first update with T₂>P^(2n). Then E(z)>F(y)^(2n) whenever z>y^(2n) and y≥P. Thus x^n loses to n^x and x^x even with the better first value. In the remaining pair of clocks n^f beats t^t. Each strict clock advantage here leaves at least a fourth-power gap at the next state by tower height. The same gap persists for n^x versus x^x in either direction. Within the x^n group a factor n suffices. At tied first values apply the second-step test as above.

The four successive bands x, {nx,x²}, x^n, {n^x,x^x} are separated at their boundaries. For the first boundary compare the maximal linear-clock first height 2n+O(1) with n². For the second compare n²+O(1) with P. The resulting fourth-power leads persist since the next clock on the winning side always dominates. The last boundary uses item 4. These arguments use this particular syntax and the listed clock bands. Changing the syntax requires checking the hypotheses again.

## A block can hide a whole extra tower level

C97 freezes x for n steps of y ↦ y^(y^x), starting from x, then updates x and repeats n times. For a single block the change of variable z=y^x gives exactly z ↦ F(z). Consequently its value b(x) satisfies

    b(x)^x = F^(n+1)(x).

The first block contributes an extra level at **every** restart. C97 lands between C30 and C59. With Y=Fⁿ(x), C30 returns x^Y, while b(x)=Y^(Y/x) wins since Y>x^x. C59 instead returns Fⁿ(n^x), which at the first step is b(n)^n. A square lead z>y² survives because n^z>F(y)² for large y, hence Fⁿ(n^z)>b(y)². This last comparison is particularly easy to get wrong by considering only the two updates at the same very large argument.

## Checking the other fixed blocks

The following are the cuts in increasing order within each row. Each block repeats n times except where indicated. Old ranks on either side are adjacent in the earlier numerical order. When comparing blocks, one can propagate a reserve z>y^c through successive base-n powers against any step bounded above by n^(y^(c/2)). The same works for double powers by applying the estimate twice. In the applications below a fixed reserve exponent n^4 suffices after the first block when all steps have fixed height and polynomial cost at most n². To pay for a decoration bounded by raising to y, use the reserve **before** the final positive-height step. For example z>y^(n^4) implies n^z>F(y)^(y n^4). This avoids charging an extra height at every boundary.

| Lower | Insertions | Upper |
|---:|---|---:|
| 6352 | C62, C64 | 6353 |
| 6362 | C52 | 6363 |
| 6370 | C55=D9, C6 | 6371 |
| 6376 | C93=C94 | 6377 |
| 6378 | C92 | 6379 |
| 6391 | D11 | 6392 |
| 6398 | C60 | 6399 |
| 6421 | C63=C104, C79, C30, C97, C59 | 6422 |
| 6428 | C96 | 6429 |
| 6429 | C95 | 6430 |
| 6474 | C105 | 6475 |
| 6604 | C106 | 6605 |

* C62 uses U(x,n−1,n). The first block gives T indexed by n−1. Each subsequent block starts with x^n then n−2 positive-height steps, giving n²−2n+1 heights up to bounded error by the reserve estimate. C64 has exactly n²−n base-n powers. Freezing the larger current base at each restart makes 6353 strictly larger.
* C52 adds a final xth power to the frozen block U(x,n,x). The proof of [note 34](34-order.md) against F still works because the lead before the last step covers even this power. C105 and C106 use the undecorated frozen block n² and P times, so the same strict sandwich holds with n³ and nP total heights.
* C55 and C6 raise Fⁿ(x) to n and x respectively. The extra power after block one beats any polynomial-in-n power advantage at the final step of an otherwise plain F trajectory. Indeed the next F converts the factor into a reserve of exponent n^4, preserved until the last update. This beats 6370. The upper neighbor starts at P after the first step, then uses y^(y²), gaining a reserve over F well before the first boundary.
* C93 and C92 start by tying their lower neighbor for n updates, then strictly improve it by replacing a parameter n by x. The upper neighbors use n^(y²) and y^(y²), respectively, except at the very last update. Already early in block one these separate from y^(ny) and n^(y²), respectively, by any fixed polynomial power. Later the frozen x is at most y, so even y^(xy) and x^(y²) are bounded by n^(y³), covered by the reserve. Similarly C96 and C95 tie their lower neighbor for the first block, then improve it. The upper steps n^(y^y) and y^(y^y) gain the reserve early over y^(n^y) and n^(y^y) respectively. Later the steps are between E²(y) and E²(y³).
* D11 and C60 begin with T indexed by n+1 and F iterated n+1 times from n respectively. Subsequent blocks introduce an initial xth-base power x^n before n frozen-base or F steps. This extra power at the first restart produces the reserve over the corresponding trajectory of n²+1 ordinary steps and pays for the final decorations of 6391 and 6398. In the other direction the step n^(y^n) gives T₂ on its first update and gains the reserve over E thereafter. The step y^(Py) gives F²(n) on the first and gains the reserve over F thereafter. Both reserves cover x^n at future restarts by comparing the next step with input x^n, and survive the last step of 6392 or 6399.
* C63=C104 is a frozen block of n+1 steps. This beats the plain T indexed by n²+n and loses to C79 by the F advantage inside the block followed by a base-n power. C30 increases the last base. C97 and C59 were proved above. C59 loses to plain F blocks of length n+1, strictly at the second block.

## Switching operations mid-run

[Eight prefix certificates](../results/order34/prefixes.csv) use the separation test of note 33. Keep the first phase and replace later phases by a fictitious continuation of the same total height. The test only reads a fixed prefix and the remaining height. Both actual tails satisfy the same envelopes, allowing the step to change. An intermediate nth power in C108 or C117 can be folded into the following step. For C50 after the first block z=Fⁿ(n), the first new state is z^n, then n−1 updates y ↦ z^y. The first power is a decoration and all subsequent steps lie between E(y) and F(y).

| Cases | Placement and other side of the proof |
|---|---|
| C50=D58 | Above 6057, F iterated 2n−1 times. At z the nth power gives a lead over z and the first frozen step beats F(z) by a square. Below 6058 by prefix. |
| C41 | T indexed by 2n raised to T indexed by n−1, strictly between 6061 and 6062 by comparing the last exponents. |
| C1 | Above 6062 since switching from E to F after n steps soon gives a power lead over E. Below 6063 by prefix. |
| C2=C35 | Above 6086 by prefix. Below 6087, which keeps F until the very last update. |
| C108 | Above 6130 because an intermediate nth power in the trajectory y ↦ n^(ny) more than pays for dropping the last multiplier n. Below 6131 by prefix. |
| C111 | Above 6191 by prefix. Below 6192 because y ↦ n^(y^n) beats F for the relevant early part of the second phase and thereafter. |
| C33 | The initial 2n−1 E steps, n−1 F steps and one E step have total height 3n−1. Both cuts 6240 and 6241 follow by prefix. |
| C117 | Above 6350 by prefix, below 6351 by speed 4n versus 5n. |
| C40, C109 | Exactly 3n and 4n consecutive E steps. |
| C47, C3, C48, C39 | Between 6562 and 6563. They start with n steps of E, F, F and y ↦ n^(y^n), respectively. The last P−1 steps use y^(ny), E, n^(y^n) and F. A different initial trajectory gains the reserve before switching. With equal starts compare the tails directly. The lower neighbor uses E throughout and the upper has speed 2P. |

## Clocks that are themselves orbits

For these comparisons compare speed times count, using height bounds up to a bounded additive error. Put A(y)=n^(y^n), J(y)=y^(n^y), K(y)=y^(n^(y^n)), t=Tₙ, f=Fⁿ(n), a=Aⁿ(n), j=Jⁿ(n), k=Kⁿ(n), s=T₂. The following rows are in increasing order, starting above every ordinary fixed-height clock.

| Cases | Height up to bounded error |
|---|---|
| C45=C46=C114=C115=C116, C37 | t for both. E then F in order of strength |
| C113 | nt |
| C36, old 6737 | f for both. E then F |
| C34=C44 | nf |
| C110, C38 | a, then na |
| C32=C43 | n T indexed by 2n−1 (product) |
| C112 | 2nj |
| C107 | 2k |
| C31=C42 | 2s J^s(n) |

F gains an arbitrary polynomial power lead over E, as does A over F. Aⁿ(n) fits below T indexed by n+2 by a two-step initial head start and the power reserve. J adds two heights each step, at least as fast as E². K gains an arbitrary polynomial power lead over J by the early updates. The final clock has vastly more than 2n heights. Each entire expression is bounded by a constant number of applications of x ↦ T indexed by x, starting at n, by [the fixed-depth argument](31-leaders.md). This puts them under the half-length list laws.

Run `python3 finish34.py` and `python3 -m unittest test_finish34` on goblin. Symbolic identities and the logged comparisons are executable. The block and boundary arguments are mathematical proofs implemented as specific cuts, without formal verification.
