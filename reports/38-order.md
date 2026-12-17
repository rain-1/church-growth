# The numerical hierarchy through 34 bits

[Offline atlas](../results/34/index.html) · [All 1,304 placed laws](../results/34/laws.csv) · [Members, gzip CSV](../results/34/members.csv.gz) · [231 growth holdouts](../results/34/frontier.csv) · [32-bit law translation](../results/34/remap.csv)

Among closed programs through 34 bits [911,794 always return a numeral](35-carriers.md) on Church inputs. We count unshared BLC bits of full β-normal forms, without η. If the answer is Cₖ, its score is 5k+6. We merge eventual equality and compare by strict inequality on every sufficiently large input. The current order contains **911,563** programs on **1,284 layers** in **1,198 blocks**. An open comparison may change these counts.

| Program bits | Placed | Need an index formula | Have a recurrence, need comparison |
|---|---:|---:|---:|
| ≤32 | 283,278 | 0 | 0 |
| 33 | 220,582 | 52 | 37 |
| 34 | 407,703 | 62 | 80 |

These IDs belong to the numerical subset. Members with a blank law ID are the frontier. Formula validity starts at input eight. Eventual comparison may start much later. Expand each branch vector to 12 residues by repetition. A strict win requires 12 strict inequalities. The unchanged [crossing towers](34-order.md) are now laws 1270 and 1271.

## The leaders among placed programs

| Law | Programs | Numeral index |
|---|---:|---|
| 1304 | 1 | a(Lⁿ(1)) |
| 1303 | 2 | a(J iterated a(1) times on 1) |
| 1302 | 1 | G iterated n^n times on n, the previous champion |

[Self-application as arithmetic](36-loops.md) proves both strict improvements and defines a, J and L. The fastest placed program, `000101011000011010000101101101010`, has 33 bits. Both laws 1303 and 1304 already occur at 33 bits. It is an open question whether the frontier includes faster programs.

## Extending the automatic comparison procedure

[The orbit ledger](../results/34/orbits.csv) gives 1,518 adjacent symbolic proofs covering 1,519 expressions and reference points. The [three methods](33-towers.md) give 69 speed comparisons, 662 power inequalities and 787 changes of variable, including 576 exact identities. These counts quantify the work of this particular ordering algorithm. They are sensitive to the redundant expressions in the input.

Four adjacent comparisons initially defeated the old search for a change of variable. Instead of trying more numerical exponents, read the exponent out of the step. For a parameter k fixed during a loop put

    A(x)=x^(x^k)       φ(x)=x^k       F(x)=x^x.

Then φ(A(x))=x^(k x^k)=F(φ(x)). The old algorithm already checks these identities in hereditary base n. The new rule proposes φ straight from the syntax, even when k is itself a tower. It also proposes F after φ, accounting for an extra step when one loop does two F steps per synchronized unit.

The fourth comparison is a good example. For k=n and X=A iterated 2n times from n, the identity gives X^n = F iterated 2n+1 times from n. This is because φ(n)=F(n). The other loop updates by x^(x^x · x), exactly F twice. With Y=F iterated 2n times from n we compare X=Y^(Y/n) with n^(Y^n). The latter wins since (Y/n) logₙ Y < Y^n. The search discovers the shift and verifies the formal relation. These rules work for arbitrarily long clocks.

Nested repetitions of exactly the same operation add their counts when chained through seeds and multiply them when one block repeats another. In particular n outer steps with seed F(x) and n inner F steps from that seed give n²+n applications of F. A second extension handles x ↦ n x^n starting at n. For P=n^n its final base-n logarithm is P+(P−1)/(n−1), strictly between P+P/n and P+2P/n. This adds an open interval adjacent to a previous cut in [the finite algebra](34-order.md). Scores involving (n+1)^(n+1) use (n+1)(n+1)^n.

One new neighbor of the frozen-base block from note 34 deserves care. Write Tⱼ for j iterations of y ↦ n^y from n. Holding the base fixed for n steps, then updating it to the last value, repeated for n blocks, beats n^((T indexed by n²−1)^n). After the first block the base changes from n to X=T indexed by n. At the next power the logarithm ratio is logₙ X>n+1. A lead of exponent n+1 persists against base n. At the last step this beats even raising the reference exponent to n. The upper neighbor and all other special cuts use the proofs in note 34, with adjacency checked in the new chain.

## Lifting an entire family to longer clocks

Use U(b,j,s) for j updates y ↦ b^y from s, and G(x)=F iterated x times on x. The ordered steps

    U(x,x,n),  U(n,x,x),  U(x,x,x),  F iterated x times from n,  G(x)

retain their order for **any common outer count at least two**, starting at n. The [square-lead proof](34-order.md) separates the first three from the last two on the first update. Inside either tied group there is strict separation on the second, since the common first state already exceeds n^n. Monotonicity and the same inequalities keep the ordering. This places the new quadratic and n^n clocks. Even the slowest of the five beats one G step in two steps, since V(x)=U(n,x−1,n) already satisfies V(V(x))>G(x) for large x. Indeed V(x)>3x and G(x) fits inside a base-n tower of 2x steps. Thus the smallest quadratic clock beats 2n+2 iterations of G, and the smallest n^n clock beats n² iterations of G. This gives both cuts needed in [note 36](36-loops.md).

The shorter n−1 clocks sit above the list laws. Their steps dominate V. After one V update the state exceeds (n^n)², and a square lead survives against the list update E(y)=U(n,y,n). Only floor(n/2) further updates are needed to beat the upper list branch. They sit below n iterations of V, since after a one-step start V(n)>n² and a square lead survives even against G by the same tower-height bound.

## Reproduction

On goblin, run the following with assertions enabled and the earlier 32-bit edition present.

```sh
python3 extend.py 33 34
python3 order34.py
python3 browse34.py
python3 -m unittest discover
```

[order34.py](../order34.py) builds the new order, checking the old ranks remain increasing. The [branch ledger](../results/34/branches.csv) retains older nonnumerical reference points to locate the numerical laws. The nonnumerical universe itself was not rescanned for growth. [lifts.py](../lifts.py) recognizes the additional families proved here. The tests check enumeration and ledger consistency, all second-pass assignments, finite cross-checks and layers. Symbolic identities and inequalities are checked by research code and mathematical arguments, without a proof assistant.
