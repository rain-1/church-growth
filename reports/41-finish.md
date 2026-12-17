# Closing the 231 growth cases through 34 bits

[Offline atlas](../results/order34/index.html) · [Every resolution](../results/order34/resolutions.csv) · [All laws](../results/order34/laws.csv) · [All members, gzip CSV](../results/order34/members.csv.gz) · [Old law translation](../results/order34/remap.csv) · [Incomparable pairs](../results/order34/incomparable.csv)

We take closed binary lambda programs through 34 bits, apply each to every Church numeral Cₙ starting at zero, and require the full β-normal form to be a Church numeral Cₖ, without η. Compare unshared output bits 5k+6. Equal eventually means identical on all sufficiently large inputs. A win requires strict inequality on every sufficiently large input. This is the [strict census](35-carriers.md) with a new growth order. We have no maximum theorem here for arbitrary normal forms or programs with finitely many exceptional inputs.

| Measure | Result |
|---|---:|
| Always numerical | 911,794 of 7,199,335 |
| Programs with a position | 911,794 |
| Distinct eventual laws | 1,445 |
| Layers, measured by longest strict chain | 1,414 |
| Blocks, the connected components of incomparability | 1,246 |
| Distinct law pairs with a strict winner | 1,042,102 |
| Both win infinitely often | 1,084 |
| One sometimes wins, with infinitely many ties | 104 |

The 231 programs add 141 laws. Of the 231, 67 join laws already represented. **Seventeen beat the previous leader.** The [diagonal families](39-diagonals.md) account for all seventeen. [Comparing nested loops](40-races.md) handles the other recurrence comparisons. The old law 1304 is now 1429, and the 32-bit winner is 1427. The new winner is law 1445.

The D and C labels in this series count rows of the [old frontier](../results/34/frontier.csv) separately by status, starting from one. D1 through D114 lacked a formula. C1 through C117 already had one. The program strings are preserved in the new ledger. Read multiple formulas in residue order starting at zero. Formulas hold from n=8, whereas order thresholds may be much larger. The branch table retains only numerical branches and gives either the earlier branch rank or the new label. Repeat each branch vector to length twelve when comparing. Numbers of layers and blocks refer to the numerical class alone.

## Index dictionary and derivations

Let M=Cₙ, Z=C₀, P=n^n, K x y=x, I x=x, D x=x x, R x y=y x. Use p=floor(n/2), r=floor(P/2), F(x)=x^x, U(b,j,s) for j steps of y ↦ b^y from s, and T(j)=E(j)=U(n,j,n). In this note E takes a **height**. Superscripts on functions mean iteration. For the older names see the [dictionary](26-ackermann.md). In the highest families brackets h[i,u] indicate the level and seed in [note 39](39-diagonals.md).

All arithmetic follows from Cₐ Cᵦ giving the numeral indexed by b^a for positive indices. In particular appending M to a numeral of index x gives n^x. If that numeral is instead iterated k times on M the result has index n^(x^k). The last operation on K Cₓ gives x for any positive k.

### An alternating state can change which power gets counted

[pairs.py](../pairs.py) reads an iteration, its seed, its clock, and any trailing arguments from the syntax tree. A clock built entirely from applications of M has the parity of n. The compiler takes pairs of steps, keeping a residual state for odd counts. It applies also to larger clocks and longer argument lists.

For an operation a ↦ a (K (w a)) a numeral X becomes K (w X), and K X becomes X. In this inventory w represents F, x ↦ n^x or x ↦ x^n. A different operation a ↦ M (a (K a)) takes X to K X and K X to M X. It also raises the index to n once per pair, but on the **second** step. Thus from M after 2p steps it gives a numeral of index m=n^(n^p), and after 2p+1 it gives K of that numeral. In D68 the final operation iterates this value n times on M. The index is n^(m^n) on even inputs and m on odd inputs. In D110 two M operands instead give n^(n^m) and n^m.

This handles D28, D29, D35, D67, D68, D79, D80, D89, D90, D99, D102, D109 and D110. The seed K M starts in the wrapped state. The seed M M advances F or x ↦ x^n once. In D35 the seed I gives K M after one step, so the final M gives T(p) on both branches. The [ledger](../results/order34/resolutions.csv) gives the resulting expressions.

The finite cuts follow by taking logarithms. In particular n^p and n^(p+1) dominate 3^n and lose to P divided by any fixed polynomial. Also 2^P < n^r < n^P divided by any fixed polynomial. In [old numerical branch order](../results/34/branches.csv), the cuts for n^(n^p) and its p+1 variant follow 4514, their next n-powers follow 5192, and n^(n^r) follows 5193. The next powers n^(n^(n^(n^p))) and n^(n^(n^r)) lie between 5494 and 5495.

The half-length ordinary orbits lie between all fixed-height formulas and Fⁿ(2). For the latter comparison F iterated floor(n/3) times on 2 already exceeds n. With f=F^p(n) the increasing sequence is

    T(p), f, T(p+1), n^f, F(f), n^(f^n), n^(n^f), n^F(f), F(F(f)).

The one-step head start of T(p+1) beats f by the square-lead argument of [note 34](34-order.md). Compare the remaining exponents directly. The two F trajectories of length r lie between speeds n⁵ and P, old ranks 6500 and 6501.

### Two sorts of lists

Iterating a ↦ a (R a) on index m first builds a list of m copies of Cₘ. Two steps give index H(m)=U(m,m²+m−2,m) by [note 6](06-families.md). Iterating a ↦ a (R M) instead makes m copies of M and two steps give E(m). A list of m copies of Cᵦ applied to M gives U(b,m,n). Repeating it j times from M gives U(b,mj,n). This proves the other nine automatic pair formulas, D12, D23, D27, D39, D47, D66, D78, D98 and D108. In D27 the initial K M returns M in one step.

Here is a way of locating all those branches. Define

    eᵢ=E^i(n),  vᵢ=H^i(n),  bᵢ=E^i(P),  wᵢ=H^i(P).

Then eᵢ < vᵢ < bᵢ < wᵢ < eᵢ₊₁ for i≥1. In fact each adjacent gap eventually exceeds a fourth power uniformly in i. For the base use heights n, n²+n−2, P, P²+P−2 and T(n), respectively. To propagate, both operations from x have height between x and x²+2x from n, up to one power of slack, by note 34. Thus x>y⁴ suffices in either direction. Within one transition, E(x), U(x,x,n), U(x,nx,n) and H(x) increase strictly when x≫n. The first pair separates by the base on the first power. The last pair separates by the count. The gap between H and the preceding trajectory also absorbs all fixed final decorations.

Put e=eₚ, u=vₚ₋₁, v=vₚ, q=bₚ₋₁ and w=wₚ. Then bₚ=E(q). Comparing heights at the preceding step gives this increasing chain including the four old numerical branches.

    n^q
    e, n^e, n^(e^n), n^(n^e)
    U(u,u,n)
    n^v, n^(v^n), n^(n^v)
    E(q), n^E(q)
    n^w
    n^E(e), E(ne)
    n^U(v,v,n), U(v,nv,n)
    E(E(q)), U(w,w,n).

For example e=E(eₚ₋₁) has height eₚ₋₁, while U(u,u,n) has height at least u, and u>eₚ₋₁⁴. Even E(ne) fits below U(v,v,n) because v>e⁴. This illustrates why the previous levels matter. Between the old quadratic and P-length outer clocks insert

    n^eᵣ < n^vᵣ < eᵣ₊₁ < U(vᵣ,vᵣ,n).

To justify the cut, two E steps beat one step of x ↦ F^x(x) for large x. Conversely, for V(x)=T(x−1), three V steps beat two H steps since V²(x)>H(x)⁴. Thus n² ordinary outer updates lose to r E steps, while P updates even of V have room for all r H steps and a final list conversion. At length p the same upper comparison places the whole list group below the n−1 outer clocks. For the lower comparison every clock in the last section of note 40 fits under a constant number of E steps.

D4, D5 and D54 apply a list to a constant function. The first item is discarded. Their updates are U(x,x−1,n), U(n,x−1,x) and U(n,x−1,n) respectively. D54 equals old 6746. D4 then D5 fall strictly between 6746 and 6747 by the same second-step test as [note 40](40-races.md).

### The remaining derivations

The following rules complete the D cases. They can be checked against the exact BLC strings via `blc.parse`. A reference to a trailing M means one application, distinct from using the expression as the step of an outer iteration.

* D1, D2, D36 and D91 append M to Z. The first two copies give I then M. A final I after a positive numeral gives I, which under the extra binder in D1 gives Z. D2 appends 2n copies, giving T(2n−2). D36 and D91 end at M using I or K M. In D96 self-application first strips the two K layers, then preserves numerals, and the final I and M give M.
* In D7, D17 and D42 dropping two operands from K² M leaves M. M (K² M) is also K² M. The n appends therefore give T(n−2) before the remaining arguments. D17 appends one further M to reach T(n−1), while D42 appends two to reach T(n). D16, D72 and D73 first give K of the numeral indexed by P, so the last M gives T(n). In D74 the first two double appends from K Z give I then the numeral indexed by P. This ends at T(2n−2). D18 reaches I then M, then has n−2 steps x ↦ n^F(x) and one last M. D71 strips two wrappers from K² (M M) by self-application and ends at n^F^(n−1)(n). D92 goes from I to K M and updates K X to K (X M), giving T(n−1).
* D3, D13, D14, D24, D30, D40, D41, D48, D53, D69, D70, D81, D83, D100, D101, D103, D104 and D111 use the switch M ↔ K M. Check each body on those two terms. An initial M M switches with K (M M) for a ↦ a (K a), or joins K M on the first fixed replacement. The clocks n², P and P^n have n's parity. In D82 the first two states from Z are I and K M. Final Z gives zero from M and n from K M. Two trailing M operands in D48 and D111 give n^P and P, respectively, on even and odd inputs.
* D6 and D15 interchange M and Z. D112 iterates a ↦ a Z, reaching Z, I, Z, I and so on. Its **two** trailing M operands give P for even n and n for odd n. D94 and D95 run the three-cycles I, K² I, K I and I, K Z, Z, starting at I. The clock n² is zero or one modulo three, giving n on multiples of three and zero otherwise after M.
* For the update on a map a with argument b=Cₓ start with index action h₀(x)=x^s. The three bodies b (a b), a (b b) and a b b give hᵢ(x)=x^(s x^i), F^i(x)^s and U(x,i,x^s), by substitution. Take s=n or P. This gives D8, D9, D11, D19, D20, D22, D38, D43, D44 and D46 in their respective contexts. D9 is C55. For b (a a) the first update gives R of the self-pair. Since (R X)(R X)=X X, each further step applies F to that stored index. Starting from K M the first self-pair gives M. This proves D25, D58, D75 and D105. D58 is C50. In D26 the list recurrence of [note 39](39-diagonals.md) starts with the constant map n and self-pair n, so stays constant.
* D31, D84 and D85 update the value at M by raising to n, starting at n. D32 composes on the input side with x ↦ n^x. D34 and D88 compose on the output side. D33 and D86 send b to b a M, so maps fixing M keep fixing M. In D87 use the two facts a I=M and a M=M, preserved by b a I. D93 gives M directly since M (K M)=K M.
* In D55 a positive numeral acting on K D returns K D. The update gives x^F(x). In D56, D57, D59, D61, D62, D64 and D65 the previous map is ignored. The repeated operations are respectively n^x, n^(x²), x^(nx), x^(nx), n^F(x), x^(n^x) and x^(x^n). D56 runs n² steps.

[The ordinary ledger](../results/order34/orbits.csv) replays the exponential comparisons with 974 adjacent checks. [Note 40](40-races.md) gives the other cuts. The [top 17](39-diagonals.md) use a different induction.

## Replay and limits

On goblin with the earlier editions present, run

```sh
python3 finish34.py
python3 browse34.py --complete
python3 -m unittest discover
```

The code reads the immutable old frontier, verifies the extracted C formulas, generates the new map and alternating-state formulas, checks the orbit and race chains, applies the family cuts, then rebuilds the complete membership join. It verifies that the old numerical branches retain their order. [The tests](../test_finish34.py) include an extra map body and a longer list clock, finite reductions when affordable, all program IDs, branch vectors, blocks, layers and incomparable pairs.

The results combine executable procedures with mathematical proofs. Some reductions and cuts are still encoded by case number against a pinned input file. No Lean proof or universal ordering algorithm is claimed. A useful next test is to run the new extractors on longer programs before adding any further templates, recording which proof steps generalize and where they fail.
