# 677. Three maximal programs, two winners, one perpetual runner-up

**Update.** [681](681-ladder.md) closes two minimum-length questions below. The older H₁ witness together with this census gives exactly 33 bits for three Ackermann calls and for $F_{\omega+1}$.

[The 79 challengers](../results/size677/rivals.csv) · [342 sharper bounds](../results/size677/earlier.csv) · [Driver](../race677.py) · [Replay](677-replay.txt)

**None of the 79 challengers beats P on large even inputs or J on large odd inputs.** But one of them beats J on evens and P on odds. This third program S comes second on *both* parities. It returns a Church numeral only at zero.

At 31 bits a different challenger Q wins every sufficiently large odd input. It reaches a finite hierarchy row within a fixed additive distance of $n^2/2$. This gives two exact minimum lengths under the full-size convention. **31 bits** are necessary and sufficient to beat every linear row index eventually, and **32 bits** are needed to beat the double Ackermann diagonal eventually.

## Podium by budget

Give a closed program the free Church input $C_n=\lambda f z.f^{[n]}z$. Charge for the program in binary lambda calculus. Admit programs whose full normal-order β-normal form exists at every sufficiently large n. Score each such output by its entire unshared BLC bit length $s(n)$, with no η. Compare at the same n. The table gives strict orders on each progression for all sufficiently large n, without an explicit common cutoff. Each budget includes all shorter programs.

| Budget | Large even n | Large odd n | Maximal under eventual strict dominance |
|---|---|---|---|
| 29 | I wins | I wins | I |
| 30 | P wins | I wins | P, I |
| 31 | **P > Q** > every other source | **Q** > every other source | P, Q |
| 32 | **P > S > J > Q** > every other source | **J > S > Q** > every other source | P, S, J |

The labels here are local. In particular S means the **32-bit swap**, and Q the **31-bit quadratic program**. Earlier notes use the same letters for some shorter programs.

~~~text
I  29  00010110000110000101101101010      λm.m (λx.x (λy.y x y)) m
P  30  010001100110100000010111010110     (λx.x (x x)) (λt a.t a t)
Q  31  0100011010000001011100111010110    (λx.x x) (λt a.t (t a) t)
J  32  00010110000101100000011011011010   λm.m (λa.a (λb c.c b) m) m
S  32  00010110000101101100000011011010   λm.m (λa.a m (λb c.c b)) m
~~~

If a source has to use **exactly** the specified length, Q is the unique eventual winner at 31 bits. At exactly 32, S wins even inputs and J wins odd inputs. For a running maximum of full sizes through a cutoff at a budget of 32, P eventually wins every cutoff. Even its previous even score beats all the other scores through an odd cutoff, by the iteration gap below. This last assertion concerns the same eventually total set.

## Four growth laws

Write $F_0(x)=x+1$, $F_{r+1}(x)=F_r^{[x]}(x)$, $A(n)=F_n(n)$, $h=n/2$ on evens, $r=\lfloor n/3\rfloor$, $b=n^n$, $d=\lfloor(n^2-1)/2\rfloor$. Square brackets count iterations. Let $c(x)=5x+6$ be numeral size.

| Source | Even | Odd |
|---|---|---|
| [P](664-knots.md) | Between $A^{[h-1]}(n)$ and $A^{[h+2]}(n)$ | [Finite row $n/2+O(1)$](671-tromp.md) |
| [Q](672-short.md) | Between $F_d(n)$ and $F_{d+k}(n)$ for fixed k | Same bounds |
| [J](655-witnesses.md) | Between $c(A^{[r]}(n))$ and $c(A^{[r]}(n+1))$ | Between $c(A(A(n)))$ and $c(A(A(n+1)))$ |
| [S](676-swap.md) | Between $A^{[r]}(b)$ and $A^{[r]}(b+1)$ | Between $A(b)$ and $A(b+1)$ |

The mechanisms differ. Q squares the number of initial levels and spends two levels per new finite row. P on evens rebuilds the hierarchy at an entirely new base every two calls. Swapping the two operands in J gives S a much larger starting base. That head start allows S to outrun J on evens. On odds S's first excursion is so long that it cannot start another one, while J does.

### Why these comparisons suffice

For each fixed a, eventually $F_d(n)>A(an+a)$. Indeed $F_{d-1}(n)$ exceeds $an+a$ and $d-1>an+a$, so a second call suffices. Conversely $d+k<b<A(n)$ on a tail, hence $s_Q(n)<A(b)$. Thus Q loses to J on both parities and to S on both parities. Q beats P on odds and loses to it on evens. [676](676-swap.md) compares P, S and J directly. Each pair among P, S and J reverses order between the two parities. In particular S is maximal even though **it never wins outright on the tail**.

For the running maximum assertion, put $m=2\lfloor n/2\rfloor$. The even lower bound on $s_P(m)$ exceeds $A^{[\lfloor n/3\rfloor+3]}(n)$ eventually, since $A(m)>n$ and $m/2-2>\lfloor n/3\rfloor+3$ eventually. That increasing majorant covers all other programs' scores through n after absorbing a finite prefix.

## Why nothing else intervenes

[670](670-square.md) counts **2,141,844 eligible sources among 2,148,823 closed programs through 32 bits**. We use its partition and the [earlier census](652-size.md). The following argument strengthens the bound on **every eligible source other than P, Q, J, S** to $A(an+a)$ for a common fixed a.

1. Through 30 bits this follows from [666](666-champions.md) and [653](653-exchange.md) after removing P. Exact size laws and primitive recursive ceilings at longer lengths are also below A eventually.
2. The first-pass double-diagonal category contained 132 and 210 programs at the two longer lengths. [675](675-path.md) settles all 342 with a linear row bound. The new path analysis alone covers 313.
3. Among the later queues through [670](670-square.md), remove J, the exclusions and the primitive recursive bounds. The four bounds for 31.114 and 32.226, 253, 260 already give $A(n+O(1))$. All remaining possibilities are exactly the 79 in the [frozen queue](../results/size670/rivals.csv), including the other coarse estimate 32.297, now 32.54.
4. The table below accounts for those 79. Take the maximum of the finitely many constants and thresholds in the preceding comparisons.

| Exact bits | Primitive recursive bounds | Additional linear row bounds | Higher | Undecided |
|---|---:|---:|---|---:|
| 31 | 24 | 0 | Q | **0** |
| 32 | 51 | 2 | S | **0** |

[672](672-short.md) proves the 31-bit results. [673](673-seeds.md) covers the first 25 at 32 bits, with four refinements in [675](675-path.md#sharpening-four-of-the-new-rivals-as-well). [674](674-words.md) treats the next 28, including a tower that reduces to maps on three points. [676](676-swap.md) proves the sharp comparison for the swap.

## What was automated?

The [fixed-clock test](../word_budget33.py) accepts **69 of 79** original programs. It lets huge numbers occur in data while restricting what can control the construction of new instructions. It proves an upper bound $A(p(n))$ for some polynomial p. This already settles those comparisons against the two winning scores. The [orbit rules](../words674.py) pick up six more. The driver has four exact matches, three elementary arguments in 672 and the swap in 676. The stronger placement of Q and the decomposition into 75 primitive recursive ceilings, two linear row ceilings and two higher rows use additional mathematical proofs. The two columns in the [decision file](../results/size677/rivals.csv) distinguish the first successful rule from the sharper conclusion.

## Consequences for minimum lengths

* No source through 30 beats $A(an+a)$ eventually for **every** fixed positive integer a, by the odd bounds. Q does at 31.
* J is the **only** source through 32 that beats $A(A(n))$ eventually. P has a slow odd tail and S stays below the double diagonal there. Q is below it everywhere on the tail.
* No source through 32 beats $A^{[3]}(n)$ eventually, since even J loses that comparison on odd inputs. The [34-bit witness B](655-witnesses.md) beats $F_{\omega\cdot2}(n)$ eventually. Thus **33 or 34** is the minimum for beating three A calls, for beating $F_{\omega+1}(n)=A^{[n]}(n)$, and for beating $F_{\omega\cdot2}(n)$, separately. The [quadratic ordinal target](670-square.md) still has interval 33–41. Q's quadratic **finite** index is a different scale entirely.

## Reproduce

~~~sh
python3 -B race677.py
python3 -B odd671.py
python3 -B short672.py
python3 -B words674.py
python3 -B -m unittest test_race677 test_seeds673 test_square670 test_knots664 test_first661 test_second662 test_seed663 test_words665 test_race666 test_race657 test_positive654
git diff --exit-code -- results/size677
~~~

The [replay](677-replay.txt) regenerated both tables identically on kbld.uk and passed 41 unit tests plus the three separate checks. The archived proofs of earlier laws, domains and size bounds are inputs. The new results are computer-assisted mathematical arguments. Finite tests cannot establish the unbounded recurrences. The [Lean results in Lambweh](https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/formal/period/Domains.lean) certify the domains of J and S. The new growth inequalities and championship census have not been verified in Lean.
