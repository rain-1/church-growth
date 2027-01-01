# 658. Which loops can set the next clock?

[Checker](../short658.py) · [Tests](../test_short658.py) · [Full size theorem for the core](654-positive.md) · [25-bit list program](06-families.md)

For a fixed closed program P give $C_n=λf x.f^{[n]}x$ as free input. Measure every full β normal form by its unshared BLC bit size, using normal order including under binders without η. Write $s_P(n)$ for that size.

**Result.** Whenever `short658.classify(P)` succeeds, P has a normal form on every positive input and loses eventually, both pointwise and on running maxima, to

~~~text
0001011000011000011011010
List = λm.m (λa.a (λb.b a)) m
~~~

This applies to all **1,703** core-policy exceptions at 25–28 bits in the [size census](../results/size652/exceptions.csv). The comparison also succeeds for the 122 smaller core exceptions. It does not settle the noncore cases or compare the smaller exceptions against their own budget leaders.

### The separating scale

Let $H(x)$ be a tower of x copies of x for $x≥2$. Call a unary bound short if eventually at most $H^{[k]}(x)$ for a **fixed** k. For several arguments apply this convention to their maximum. Short bounds are closed under finite composition and maxima. Elementary operations on short bounds preserve shortness, including raising one to the power of another.

The crucial additional operation is iterating an elementary update at most x times from x. This is still short. For a fixed monotone elementary majorant E, there is a fixed b such that E fits under b applications of $z↦2^z$ on a tail. Hence x updates use at most bx such exponentials. Since $H(x)>bx+1$ eventually, $H(H(x))$ suffices. A preceding short computation of the count and starting value is also allowed.

For List, two updates on $C_x$ return a numeral whose index is the tower of $x^2+x-1$ copies of x by [the list identity](06-families.md#exact-scores). The odd leftover update produces a list containing a copy of that numeral. Its size, just like the even answer, exceeds $H^{[\lfloor n/2\rfloor]}(n)$ for $n≥2$. Thus **every short bound loses**, including a prefix maximum with finitely many earlier scores.

### Keeping the exponent separate from the clock

Refine the [quantitative interpretation of the twelve core policies](654-positive.md#the-twelve-core-policies). The external control c bounds all exposed positive indices and repetition counts, including those in stored environments. Take it at least two and at least every fixed literal index of the proof. Normal data fit $B^{d(0)}$. The arrows SAFE and $j→j$ have action bound $(BD)^{d(0)}$ at argument norm D, and $N→j$ has bound $B^{d(t)}$ at numerical query t. Here d is a nondecreasing positive profile, j sends neutral forms to neutral forms, and B is an arbitrary scale at least two. The other data interpretations and readout are exactly those of 654.

Give a judgment two monotone majorants F,A. Its returned controls are at most $F(c)$. With $v=\max(c,u)$ its new profile satisfies

$$
1+d'(u)≤(1+d(F(v)))^{A(v)}.
$$

F is inflationary and A is positive. Each of the following levels is closed under fixed finite compositions and taking common bounds.

| Level | Name | F | A |
|---:|---|---|---|
| 0 | fixed | identity | elementary |
| 1 | elementary | elementary | elementary |
| 2 | towers | short | short |

Indeed two successive profile queries use their F functions in reverse order. For common F,A the two-stage exponent is bounded by $A(F(v))A(v)$. The larger F bound $F(F(v))$ also covers the controls. At the final readout start with constant $B=2,d=1$ and c the maximum of n and fixed constants. The final exponential and the quadratic allowance for BLC indices preserve the displayed growth classes.

**Local rules.** Only numeral-on-numeral and numeral-on-stored-power need level 1 for their own operation. The first exponentiates and the second multiplies the exposed counts. Other local rules retain control c. A new stored power copies a count already bounded by c. For the profile bound, normalized copies, substitution at a rigid or wrapped neutral, and affine expansion give an exponent polynomial in c and $d(0)$. SAFE or $j→j$ acting once needs exponent at most $(1+d(0))d(0)$. Endomorphism composition of count at most c uses at most $(2d(0)+4)^c$ before the fixed fresh-variable allowance, by the composition argument of 654. These are all bounded in the required form with elementary A. At a numerical probe take $d(c)$. For an arrow introduction on an arbitrary normal argument, change the scale to BD exactly as in 654, preserving the profile estimate. On an arbitrary numeral t use control $\max(c,t)$ in place of $c+t$. This maximum is why a level-zero derivation may construct numerical arrows without changing its query ceiling.

### Charging for a loop

An application of an explicit `iterate` uses at most c laps. Take common bounds for all completed judgments used as its premises.

* **Level zero stays zero.** Queries remain bounded by v. Repeating the exponent update costs at most $A(v)^v$, still elementary.
* **Level one may rise to two.** Controls are at most $C=F^{[v]}(v)$. For backwards queries start at C and apply F another v times, obtaining U. This is short by the tower estimate. Every exponent can now be bounded by $A(U)$, so their product is at most $A(U)^v$, also short. Use U as the common F bound.
* **An ordinary repeated level-two transition is refused.** A variable number of short towers is precisely the risk.

There are two refinements.

1. Outside `numeric` the profile is a single exponent. No arrow can ask for a different numerical probe. Outside `orbit` the returned invariant gives the actual state passed between laps, after the checked conversions. If this state has **no exposed controls**, each lap starts with the original control bound c even if a temporary computation used much larger indices. Detect this recursively through lambda environments and constants. N and stored powers are the only tags with a counter of their own. The state may still contain enormous normal forms and arbitrary proved actions. The exponent after c laps costs at most $A(c)^c$. Thus in this case every level stays at its current level, even level two. The excluded orbit rule forgets its phase at the return, so its returned NORMAL alone would be insufficient evidence.
2. On the lazy exact-state rule, if the only two premises are $g(x):y$ and $g(y):y$, charge the first just once and loop over the second. A level-two entry followed by a level-one step still costs only a fixed chain of towers. For example `0001000110100110000110110` reduces to $λm.m G (m G)$ where $G a=a m$. On input M the initial state is the waiting power $G^{[n]}$. The first step reaches $G^{[n]}M$, a numeral. The remaining $n-1$ steps each use a single numerical exponentiation. Charging the full entry computation on every lap would miss this case.

One refusal is instructive. Put $D x=x x$. The 28-bit source `0001011000010110000110101010` is $λm.m(λa.a D a)m$. Its outer state is a numeral $C_x$. One update performs $z↦z^z$ exactly **x** times from x. Thus the new index exceeds or equals $H(x)$, and the input selects n such updates. This genuine feedback cannot satisfy any short bound. The core normalizer succeeds, while the size checker rejects it.

### Replay

The checker observes call and return events of the original [positive prover](../positive.py). For each completed proof key it records direct premise calls, including cache hits. Failed alternatives may add conservative dependencies. It checks completion order against the original table and revalidates the original certificate. The levels above are then calculated in completion order. This implementation depends on the named Python functions and table layout of that prover. It restores the prior profiling hook on exit.

~~~sh
python3 -B -m unittest test_short658
python3 -B short658.py
~~~

| Bits | Fixed controls | Elementary | Short tower chain |
|---:|---:|---:|---:|
| 23 | 38 | 9 | 5 |
| 24 | 52 | 10 | 8 |
| 25 | 74 | 22 | 20 |
| 26 | 144 | 25 | 40 |
| 27 | 354 | 118 | 59 |
| 28 | 581 | 171 | 95 |

These counts use the first successful policy on each recorded representative. The audit also checks the raw source separately wherever the spellings differ. They are upper bounds from particular proofs. There is no claim of optimality of the levels or of formal verification.
