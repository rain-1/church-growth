# Two towers exchange places forever

[Offline viewer](../results/order32/index.html) · [633 numerical laws](../results/order32/numerical.csv) · [Every incomparable pair in that class](../results/order32/incomparable.csv) · [The 2,284 recurrences](../results/order32/recurrences.csv)

Take all closed binary lambda programs through 32 bits. Apply each to Cₙ = λf x.fⁿ x at every natural n starting at zero. We count the unshared BLC bits of the full β-normal form, without η. In the always-numerical class every answer is Cₖ, so comparing sizes 5k+6 is equivalent to comparing indices. Merge programs if their answers agree at every sufficiently large n. A beats B if it is **strictly** larger at every sufficiently large n.

## Result

All 283,278 always-numerical programs have positions. The 633 distinct eventual laws occupy 623 numerical layers and 586 numerical blocks. A layer is the maximum length of a strict chain ending there. Blocks are components of incomparability, totally ordered against one another. Two laws in a common block may still be comparable.

| Distinct numerical law pairs | Count |
|---|---:|
| Eventual strict winner | 199,819 |
| Both sides win infinitely often | 178 |
| A tie infinitely often and just one side winning infinitely often | 31 |
| Total | 200,028 |

The 2,284 programs previously outside the size order give 486 laws. Of these, 22 already had size representatives and 464 are new. One of the 22 was previously represented only by other shapes. Law 1192 now includes two numerical implementations of n(n+1). Thus the numerical law count rises from 168 to 633.

The wider [size order](../results/order32/laws.csv) now contains 2,105,799 programs in 6,439 laws, 6,138 layers and 1,443 blocks. It includes the twelve proved cofinite domains. There remain 35,481 proved total programs outside this order, plus 685 open domains. This census settles the always-numerical hierarchy through 32 bits. It leaves the unrestricted maximum open.

## The crossing near the top

These two programs each occupy a numerical law by themselves, on numerical layer 604.

| Law | BLC | Even n | Odd n |
|---|---|---|---|
| 6416 | `00010101100001100001101110001010` | n^q | E(q) |
| 6417 | `00010101100001100001101100011010` | U(u,u,n) | n^v |

The table gives indices. Write U(b,j,s) for j repetitions of y ↦ b^y starting at s. Define

    E(x) = U(n,x,n)
    H(x) = U(x,x²+x−2,x)
    p = floor(n/2)
    u = H iterated p−1 times from n
    v = H(u)
    q = E iterated p times from 1.

These formulas follow from [the two list reductions](29-indices.md). In particular E(1)=n^n. This first application explains how the apparently slower E can stay ahead of H for the same number of subsequent steps.

Here is a useful comparison bound. For n ≥ 2 and x ≥ n put Tⱼ=U(n,j,n). Then

    Tⱼ ≤ U(x,j,x) ≤ T indexed by j+x.

For the upper bound start with T indexed by x above x². A square lead persists since 2y logₙ x < y² for y ≥ x large. Thus even the square of U fits. The same argument bounds F iterated j times from x, where F(y)=y^y, since 2y logₙ y < y². All statements below hold for large n.

Pair a=H iterated i times on n with b=E iterated i times on n^n. The invariant is

    a³ < b   and   b³ < H(a).

It holds initially. Given a³<b, the height b of E(b) exceeds a²+2a by a growing margin, so H(a)³ < E(b). Given b³<H(a), the height of H(H(a)) exceeds b by a growing margin, so E(b)³<H(H(a)). This closes the induction. At i=p−1 we obtain u³<q and q³<v.

For the even comparison use the **preceding** pair. Its b satisfies b³<u. Hence n^q=T indexed by b+1 lies below U(u,u,n), which in turn is below H(u)=v. On odd inputs q>u³ implies E(q)>n^v by the height bound on H(u). In fact the whole arrangement, with the old list scores inserted, is

    5 n^q + 6
      < 5 U(u,u,n) + 6
      < listBits < listBits + 2
      < 5 n^v + 6
      < 5 E(q) + 6.

Here [listBits](06-families.md) is 5v+6 for even n and 4+v(5v+8) for odd n. The old list program beats both numerical programs on even inputs and loses to both on odd inputs. The two numerical programs themselves reverse order. In particular a ranking based on a single starting input, even a fantastically large one, misses a permanent feature of this pair.

## How the other insertions are proved

[integrate.py](../integrate.py) reconstructs the old finite laws from their shortest programs and checks the old ranks retain their order. The [ordinary loop procedure](33-towers.md) orders 713 expressions and reference points. The remaining steps below are mathematical family arguments with explicit insertion rules in the code. The old fast symbols use [the dictionary in note 26](26-ackermann.md). Superscripts on functions mean iteration.

### Finite heights

Use the [exponential sum algebra](25-size-algebra.md) on the score 5k+6. A loop starting at n and multiplying by n for j steps returns n^(j+1). For x ↦ nx² the exponent in base n satisfies e ↦ 1+2e, giving 2·2ⁿ−1 after n steps. Three groups need bounds on exponents rather than an expansion. Put P=n^n.

| Index | Strict lower and upper bounds on its base-n logarithm |
|---|---|
| (n+1)^P | P+P/n² and P+P/n |
| n steps of x ↦ (nx)^n from n | 2P+P/n and 2P+2P/n |
| n^((n+1)^n) | 2.718P and 2.719P |

The first uses logₙ(1+1/n) asymptotic to 1/(n log n). The second solves e ↦ n(e+1) with e₀=1, giving 2P+(P−n)/(n−1). The third uses the limit e of (1+1/n)^n. The program checks each open interval fits between adjacent scores and that the three intervals are strictly separated, including two in the same gap.

### Ordinary loops and two binary exceptions

The ordinary indices are powers of n with integer exponents. Strict separation gives at least a factor n, so all old additions of order n fit immediately above their base scores. The special score 5nG+13n+6 goes immediately after 5nG+6 where G=Fⁿ(n). The two binary exceptions have growing slack too.

* Fⁿ(2) exceeds every fixed-height formula here. After half the steps it exceeds n and the remaining steps beat any fixed tower height. It loses to T indexed by n−1 since n>F(2)² eventually and the square lead persists.
* Put B(x)=2^x and J(x)=n^(x²). Then Jⁿ(1)<Bⁿ(n)<T indexed by n. Indeed B(n)>n⁴=J(1)⁴ eventually, and z>y⁴ implies 2^z>n^(4y²) for y≥n large. The upper comparison follows from 2<n.

### A base frozen for one block

Repeat each of the following operations n times from n. Set k=n²−n. In increasing order around k steps the answers are

    x ↦ U(x,n−1,x)
    x ↦ F^(n−1)(x)
    x ↦ U(x,n,n).

The first takes k power steps overall with each base at most the changing state, strictly smaller after the first step of a block. For the last operation the first block gives T indexed by n, above the square of F^(n−1)(n) by a one-step head start. In later blocks the first update gives x^n≥x and the remaining n−1 updates preserve the square lead over F. These three answers all have height k+O(1). For the last upper bound compare each block to F^(n−1)(x^n). A reference tower with state z≥x^(2n) retains this reserve at the end of a block, since n^z ≥ F(x^n)^(2n) for x≥n large and subsequent F steps preserve the reserve. A fixed initial height suffices. No ordinary speed lies strictly between k and n².

The fourth operation x ↦ U(x,n,x) repeated n times falls strictly between

    (T indexed by n²)^P   and   n^(F^(n²−1)(n)).

Against the fixed base n trajectory it ties for a block. At the next update, with x=T indexed by n, the ratio of the two logarithms is logₙ x>P. This power lead persists against base n. Against F the frozen base loses. Already on the second update F has a square lead because the common first value is n^n. Each further frozen-base step is at most self-exponentiation. Even replacing the very last F step by exponentiation at base n preserves strict superiority by the square lead.

### From ordinary clocks to variable counts

The largest ordinary speed is n^(n^(n²)). The next law iterates F exactly G times on n and wins by the height bound. It lies below the lower list branch n^q. Indeed E(n^n) exceeds G² by height, and E applied once more beats G steps of F from n. The largest list branch E(q) lies below n iterations of V(x)=U(n,x−1,n) from n. Already V(n)>(n^n)², and a square lead over y persists when applying V to the larger state and E to y. Only p further steps are needed.

For the next ten operations start at n and take n outer steps. Their first outputs fall into four groups. Each row lists operations from smaller to larger.

| First output | Operation at current x |
|---|---|
| T indexed by n−1 | V(x), then U(x,x−1,x) |
| F^(n−1)(n) | F^(x−1)(n), then F^(x−1)(x) |
| T indexed by n | U(n,x,n), U(x,x,n), U(n,x,x), U(x,x,x) |
| G | F^x(n), then F^x(x) |

Adjacent groups have at least a square gap on the first update. F pulls ahead of base n on the second inner power, and the one-step advantage of T indexed by n over F^(n−1)(n) was proved above. A square gap at outer inputs z>y² survives any choice between the groups, as the larger output is at least T indexed by z−1 and the smaller at most T indexed by 2y. Within a row the operations are increasing and strictly ordered for x sufficiently far above n. The only mixed comparison needs x^n < (n^x)^(1/2) for x≥n^n, after which the square lead survives against base x. The common first output makes this argument available from the second update onward.

The last row ends at the old numerical champion. Its wrapped score adds two bits. The [nine larger numerical programs](31-leaders.md) have strictly larger integer indices, hence beat the wrapper too. This exhausts the catalog.

## Reproduction and limits

Run on goblin from the repository with the original [32-bit census](32-census.md) available. Use Python with assertions enabled.

```sh
python3 integrate.py
python3 browse32.py --integrated
python3 -m unittest discover
```

[The new ledger](../results/order32/programs.csv.gz) preserves every original field except the law ID. [Remap](../results/order32/remap.csv) translates old IDs. The numerical table uses the new global IDs but recalculates blocks and layers on just the numerical programs. The [branch table](../results/order32/branches.csv) gives sizes. Repeat each rank vector to length 12 and compare on every residue. Strict victory needs all 12. The [pair file](../results/order32/incomparable.csv) logs winners starting at residue zero. Each program's formula holds from eight, while the onset of permanent strict inequalities may be much later.

The tests check the ledger join, symbolic loop edges, old rank preservation, numerical counts, layers and all distinct numerical pairs. They do not formalize the inequalities in this note or the earlier λ-calculus reductions. In particular the exceptional insertions are reviewed mathematical arguments encoded as family rules. The result depends on those arguments and the [underlying census](32-census.md). No uniform decision procedure for arbitrary recurrences is claimed.
