# One crossing left

[Old law 23](49-complete35.md) returned the input on even arguments and a gigantic tower on odd ones. It traded wins with **2,052** other laws. Allow it to keep its best result so far and exactly **one** opponent still trades wins with it.

Open the [offline atlas](https://raw.githubusercontent.com/rain-1/church-growth/main/results/records/index.html) after saving the file. It starts on that pair.

## What an input budget buys

For a closed program F returning a Church numeral on every Church input, write f(n) for its output index. Evaluate to full β-normal form without η. At input budget N define

    R_F(N) = max { 5 f(k) + 6 | 0 ≤ k ≤ N }.

This is the largest unshared BLC size attainable with the given program and any permitted input. F itself stays fixed. Budget refers to the numerical input, not the time allowed to normalize. We include input zero and every later result. The coefficients 5 and 6 let us compare indices instead of sizes.

Two programs share a **record law** when these maxima eventually agree at every budget. A strict win means a larger maximum at every sufficiently large budget.

| Through 35 bits | Output at N | Best output through N |
|---|---:|---:|
| Distinct eventual laws | 2,239 | 2,225 |
| Longest strict chain | 2,195 | 2,200 |
| Pairs with a strict eventual winner | 2,500,409 | 2,474,068 |
| Pairs that trade wins forever | 4,844 | 106 |
| Pairs with both wins by one side and ties forever | 188 | 26 |

The pair totals have different denominators because some laws merge. The new [membership file](../results/records/members.csv.gz) includes all 1,625,131 programs through 35 bits and 1,319,365 matched programs at 36 bits. The latter introduce no new record laws. The [2,562 unplaced programs](../results/36/frontier.csv) remain outside this table. Their inclusion may change counts and ranks.

The 33-bit champion still wins through 36 bits. In general, if f eventually strictly exceeds g and f is unbounded, then its record eventually strictly exceeds g's. After the comparison begins, every new g value is beaten at that same input, and eventually the record of f also beats the maximum of the finite earlier prefix of g. Apply [the ceiling theorem](53-ceiling.md).

## Why there is still a crossing

Old law 23 is now record **#2056**, at layer 2,032, up from layer 9. It strictly beats 2,054 record laws, loses to 169, and crosses #2052, formerly law 2070.

    A   00010101011000011000011011010001010
    B   00010101100001100001101110001010

Let U(b,k,s) iterate y ↦ b^y from s for k steps, H(x)=U(x,x²+x−2,x), p=⌊n/2⌋, u=H iterated p−1 times from n and v=H(u). By [the two list derivations](41-finish.md#two-sorts-of-lists) and [note 49](49-complete35.md), the indices on the tail are

| Budget n | A at n | B at n |
|---|---|---|
| Even | n | U(u,u,n) |
| Odd | n raised to U(v,v−1,v) | n raised to v |

On odd budgets A wins, since U(v,v−1,v)>v. On even budgets A remembers the odd tower with **every parameter** evaluated at n−1. That tower beats the last even low value by an enormous margin. Yet B just built a taller one. At n=2p put h=H iterated p−1 times from n−1. Then u>h⁴ eventually, and B gets u exponentiations where A has only h−1 plus a final power. [Note 55](55-shifts.md) proves the height bounds and locates this remembered value between current branch positions 2045 and 2046. The calculation rules out every other crossing.

The most remaining crossings belong to **#500**, with 37. It merges old laws 29 and 63. Their small odd answers differ, but both are overtaken by the previous even record. The price of losing a single iteration is visible in [the shifted self-power calculation](55-shifts.md).

## A linear order for browsing

Monotonicity alone does not produce a linear order. Records #10 and #11 have eventual indices

    #10   largest odd integer ≤ N
    #11   largest even integer ≤ N.

Each sequence is nondecreasing. They trade wins at every step. These are actual programs in the census. A comparison based on the largest value so far must account for the timing of records.

The atlas gives two views together.

* The exact comparison strip reports who wins at each residue modulo six on the tail. [The pair ledger](../results/records/incomparable.csv) contains every exception to strict dominance.
* For **linear strata**, take the six branch positions of the record law, sort highest first and compare these lists lexicographically. This favors the highest recurring peak, then how often it occurs, then the remaining positions. Equal lists share a stratum. This convention uses positions in the common branch order, without comparing the values at different budgets as if they had the same input.

There are **2,219 strata**. Six pairs share a stratum, including #10 and #11. This ordering respects strict dominance and even eventual weak dominance with infinitely many strict wins. Indeed coordinatewise dominance is preserved by sorting, by counting entries above each threshold. If at least one coordinate was strictly greater the sorted lists differ. The order among genuine crossings is a choice. A stratum number alone does not prove an eventual win.

## Where a finite prefix survives

Two programs can agree forever from input eight onward and have different record laws. For example

    00000001011110001100111010
    λn f x.n (λy.x) (f x)

returns C₁ on zero and C₀ thereafter. Its permanent record has 11 bits. The constant C₀ has six. No manipulation of the old eventual formula can recover that distinction.

All unbounded laws eventually exceed their own finite prefix. For the eight constant tails, we checked inputs 0 through 7 of **1,140,028** programs separately. [The exception file](../results/records/exceptions.csv) gives the 295 earlier programs and 127 new programs whose maximum exceeds the eventual constant. The [default remap](../results/records/remap.csv) must be used with those overrides. The largest such exception reaches index three. This is why merging old law IDs alone would have given the wrong program counts.

[The implementation](../records.py) reads the two binders and counts the rigid unary spine directly when possible. On a resource limit it specializes symbolic normalization to the actual input, proves zero by the numeral abstract interpreter or uses [bounded powers](43-six.md) with literal C₁ recognized separately from I. A large residue is never treated as an exact small answer. Three residual simplifications at n≥2 are worth spelling out.

* A single composition copy of λb.a b under λa gives C₁ by β reduction.
* Starting at M=Cₙ, the updates b ↦ b (λc.b c) and b ↦ λc.b b c preserve positive numerals by self-application, since b and b b reduce to abstractions. Applied to I the result is I, and the outer unused binder gives C₀.
* Updating b to λc.b c I repeatedly from M appends n identities after the first operand. Supplying M gives M M followed by n identities, again I. The outer unused binder gives C₀.

## Reproduction

On goblin from a checkout containing results/order35 and results/36, with assertions enabled, run

    python3 records.py
    python3 browse_records.py
    python3 -m unittest discover

The [law table](../results/records/laws.csv) uses the old [branch ranks](../results/order35/branches.csv). Read its entries by budget residue starting at zero. An entry like 2055@-1 evaluates branch 2055 at the previous input. The source laws column includes all contributing old IDs, including early exceptions. The checker replays the order, exceptions and program join. The comparison proofs use mathematical inequalities and pinned branch tables, without formal verification.
