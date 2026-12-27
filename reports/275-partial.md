# 275. Two programs share the lead forever at 29 bits

What if an input is allowed to fail even after the program has set a record? There are two separate changes we can make to the competition. A program may lack a full normal form, or it may normalize to something other than a number. Here we permit both, with no bound on how often they happen.

For a closed BLC program A and $C_n=\lambda f x.f^{[n]}x$, let $u_A(n)=k$ exactly when the full β-normal form of $A C_n$ is literally $C_k$, up to renaming and without η. Write

$$
R_A(N)=\max\big(\{-1\}\cup\{u_A(n):0\le n\le N,\ u_A(n)\text{ defined}\}\big).
$$

The sentinel distinguishes an empty record from a successful zero. Only program bits count. On nonempty records the unshared BLC size of the winning numeral is $5R_A(N)+6$. A timeout does not establish a missing answer. We compare records by strict inequality at **every sufficiently large cutoff**. A finite domain is allowed to win for as long as its last record lasts.

## The new race

Among all 353,623 programs through 29 bits exactly two are maximal under eventual strict dominance. Each is the unique leader at infinitely many cutoffs.

| Program | BLC | Numerical inputs |
|---|---|---|
| $H=(\lambda b.b\,b)(\lambda t a.a\,t\,a\,a)$ | `01000110100000010101101101010` | Every positive input |
| $P=\lambda m.m\,(m\,R\,m)\,m$, $R\,a\,b=b\,a$ | `00010110010110000001101101010` | 1 and every even input except 14, 26, 38, … |

For **all sufficiently large** N the unique winner among all programs through 29 bits depends only on $N\bmod12$.

| Residue | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Winner | P | H | H | H | P | H | P | H | P | H | P | H |

The two-way comparison holds from 24. We do not give a simultaneous cutoff against the other 353,621 programs. The key [one-input estimate](280-exchange.md) at every successful $n\ge24$ is

$$u_H(n)<u_P(n)<u_H(n+1).$$

The upper inequality holds from two. H increases on its numerical domain. So a new P answer takes first place and a missing answer immediately gives it back. The two programs are incomparable even after taking maxima. [The budget audit](276-budget.md) puts every other program eventually below H. There are finitely many of them, so the individual eventual inequalities hold simultaneously on a tail. This proves the table.

**The first Ackermann jump is exactly 29 bits** for this score. Every shorter program's numerical record has a primitive recursive upper bound. [H](277-feedback.md) exceeds $F_\omega(N)=F_N(N)$ eventually, which dominates every primitive recursive function. Strict numericality first permits this at [33 bits](39-diagonals.md). An identity at zero alone explains the four bits saved by H. The second leader P would still be excluded by requiring numericality on a tail.

## What changes if we only relax halting?

[Every full-normalization domain through 29 bits](23-census.md) is either all inputs or a finite initial segment ending by input two. Thus removing a cofinite **normalization** requirement alone adds only bounded records here, even if every kind of normal form earns a size score. Both leaders normalize everywhere. Their missed inputs give other shapes.

The [33-bit reset program](278-reset.md) shows why the change in halting really matters further out. It returns numerals precisely at multiples of six, diverges before reaching a lambda on odd inputs from three on, and produces other normal forms elsewhere. For **every** $N\ge6$ its numerical record exceeds $F_{\omega^2+\omega}(N)$. This beats the strict winner through 38 and the 29-bit pair eventually. To see the latter, even $H(N+1)$ is eventually less than three calls to $F_\omega$ at N by [note 277](277-feedback.md). No optimality claim at 33 bits is intended. [A 35-bit example](279-odd-powers.md) misses every even input for an entirely different reason.

## How many programs return to numerals?

We rescored the saved [32-bit census](32-census.md). The [counts by length](../results/partial29/tails.csv) distinguish the following disjoint cases through 29.

| Full normalization | Numerical domain | Programs |
|---|---|---:|
| Finite | Necessarily finite | 818 |
| Everywhere | Finite, possibly empty | 281,698 |
| Everywhere | Cofinite, possibly all | 70,651 |
| Everywhere | Infinitely many hits and infinitely many misses | 368 |
| Everywhere | Still unclassified by this pass | 88 |

There are no open tail classes through **26 bits**. This concerns the eventual pattern, without listing every exceptional prefix. The [mask ledger](../results/partial29/masks.csv) includes every mixed and open case and the 14 new cofinite decisions. A bit at position r describes residue r modulo the length of the mask, from the stated cutoff onward. For example `100010101010` is P's pattern from 24. A question mark has no numerical implication.

At **21 bits** there is a first mixed case, `000101100001100011010`. With $K a b=a$, the step $a\mapsto a(K a)$ alternates $C_n$ and $K C_n$ at positive n. It returns n on evens and a nonnumerical normal form on odds. Zero returns zero. At [25 bits](06-families.md) a similar alternation already hides iterated towers.

## How the tail tests work

[partial_masks.py](../partial_masks.py) accepts the positive tail verdicts of the old ledger. For other total rows it tries [symbolic reduction](28-exchange.md) with one or twelve residue classes, then the [shared evaluator](101-odd-reversal.md) and [congruence machine](256-residue.md). We require *every* residue to have a decision. A single infinitely recurring failure used to suffice to reject eventual numericality. It says nothing about whether other inputs keep succeeding. We also try small β reducts and the domain theorems in notes [276](276-budget.md), [277](277-feedback.md), [280](280-exchange.md) and [281](281-six.md).

Two extra automatic obstructions in [partial_probe.py](../partial_probe.py) finish 25 bits.

* **Following the last word.** Test $C_n S$ where $S a b=E$ or $S a=C_n(\lambda b.E)$. For fresh f and x, start the iteration from f. Track the action of the current function on five classes of operands. They are f itself, words $f^{[k]}x$ including x, all other rigid heads, abstractions and a completely unknown term. Applying f to a word gives a word. Applying a word or malformed rigid to anything gives a malformed rigid. An abstraction applied without a known rule yields unknown. For E use the old action table whenever a is called, with a itself f initially and an abstraction thereafter. A call to $C_n$ on one argument gives an abstraction. Recognize $C_n\,a\,v$ as a loop as well. A loop with $n\ge2$ gives the class after two steps if one more abstract step fixes it, otherwise unknown. This is sound by induction for arbitrary concrete representatives. Each new table describes all five classes. Require that every positive table maps the word class outside itself and to a definite class. Once a table repeats after the initial f step, this holds forever. In particular supplying f and then x never yields a word. No η expansion is used to infer a positive answer.
* **A growing exponent.** Test $C_n S C_n$. Suppose an old map a carries $C_z$ to a numeral of index at least z for every $z\ge2$. The seed $C_n$ does so at $n\ge2$. Check the body $S\,a\,C_z$ by propagating lower bounds $2,z,z^z$. Calls of a preserve a bound. In $C_p C_q=C_{q^p}$ take the larger bound, upgrading two bounds of at least z to $z^z$. If the result has the highest bound, induction gives it for every positive iterate. The final function cannot be $C_k$, since on $C_z$ it would return $z^k$ for positive k, contradicted by $z>k$, or identity at k zero. This argument quantifies over a fresh, arbitrarily large z independent of n.

The last seven cases at 26 bits use $M=C_n$, $n\ge3$, $I x=x$, and $K^{[j]}v$ for j unused binders. Here is the full `small` dispatch.

* Feed K n times to $K M$. The first two results are M and $M K$, then $K^{[n]}K$. The remaining $n-3$ arguments leave $K^{[3]}K$.
* Iterating $X\mapsto\lambda y.X(K y)$ from I gives $\lambda y.K^{[n]}y$.
* With $G X y=X(y X)$, put $X_i=G^{[i]} M$. Then $X_n f=M(f X_{n-1}\cdots X_0)$. Its application to x has a head f with several operands.
* With $W X y=X y X$, the first iterate on f gives $f^{[n]} M$, already rigid. Further iterations append operands. This covers both $M W M$ and $W W M$.
* Feed $D=\lambda b c d.b$ to M n times. $M D$ adds $2n$ binders to its argument. From the second application onward this leaves $K^{[n+2]}D$ at the end.
* Finally put $T t a=t(a t)$. Then $T T M f=T^{[n]}(f(M T))$. Applied to x this has head f with first argument $M T$ and at least one further argument, since each step sends its parameter y to $y t$ before passing it on.

All seven fail numerically. Their normalization already follows from the earlier census.

## Replay and limitations

Run from the root of this repository.

```sh
python3 partial29.py
python3 partial29.py --cutoff 26
python3 partial_masks.py
python3 exchange29.py
python3 -m unittest test_partial29
```

As a separate regression check, the two new probes recognize 4,968 original sources with total normalization through 29 bits. Directly reading the two binders and unary spine on inputs 2 through 10 gives 44,712 definite shape failures, with no timeouts. This tests the implementation on small inputs. The universal claims use the inductions above.

The result combines exhaustive source accounting, replayable finite checks and handwritten proofs. It has no Lean certificate. The 88 open patterns start at 27 bits. An unresolved pattern can coexist with a proved growth ceiling. We have neither ordered every pair nor solved the unrestricted arbitrary-normal-form size competition.
