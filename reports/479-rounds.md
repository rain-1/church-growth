# 479. The same number of rounds on three different scales

[The 32-bit J](478-diagonal.md) answers every sixth input with a number built by replaying the previous answer as a hierarchy level. Two of Church Growth's strongest small programs also return to a numeral every three updates. How much mathematical work does one such round perform?

Count only the closed program and give it $C_n=\lambda f x.f^{[n]}x$. Use full normal-order β reduction without η. Only a literal $C_z$ scores its index z. The running maximum $R_P(N)$ starts at $-1$ and includes all inputs through N.

~~~text
J m = m (λa.a (λb c.c b) m) m    00010110000101100000011011011010
B m = m (λa.a (λb c.c b m)) m    0001011000011000000101101101111010
D m = m (λa.a (λb c.c b a)) m    000101100001100000010110110111010
~~~

J puts m after the reversal. B moves it inside. D reaches instead for the **current value** a. That last change saves a bit and produces a substantial jump in growth. It also makes every odd input from three diverge.

## The result

Fix $N\ge6$ and put $n=6\lfloor N/6\rfloor$, $r=n/3$. For each row in the table, with its own comparison function f,

$$
\boxed{f^{[r-1]}(N)<R_P(N)<f^{[r]}(N).}
$$

| P | Bits | f | Normalizes everywhere? |
|---|---:|---|---|
| J | 32 | $\Delta$, the squaring-based diagonal | Yes |
| B | 34 | $L=F_{\omega\cdot2}$ | Yes |
| D | 33 | $T=F_{\omega^2+\omega}$ | No |

J's row is [Lambweh 278][j]. [Note 478](478-diagonal.md) explains the one-call change if J is measured against the other diagonal $A=F_\omega$. The B and D rows sharpen [297](297-fixed.md) and [306](306-reset.md), which used two rounds to cover one full application in their lower bounds. **After the first round, one round suffices, without accumulating a loss.** All positive multiples of six set new records for all three programs.

These are depths, so the common count does not put the programs in a tie. The [earlier census](302-census.md) places D first and B second in the unrestricted race through 34 bits. J is the [winner through 32][j].

## The scales without ordinal notation

Start with $P_0(x)=x+1$. If f is a function, let $\mathcal I$ make a new function by the rule $(\mathcal I f)(x)=f^{[x]}(x)$. Build successive diagonals by

$$
P_{i+1}(x)=(\mathcal I^{[x]}P_i)(x).
$$

Thus $P_1=A$, the diagonal of the finite rows. Start the same construction at A and we get $P_2=L$. Now use x to choose how many **whole diagonals** to build, $Q(x)=P_x(x)$. Take one more diagonal starting at Q to obtain $T(x)=(\mathcal I^{[x]}Q)(x)$. This is precisely [our convention](167-landmarks.md). The reference functions are strictly increasing on arguments at least two. Every row starting at A at least doubles, and applying $\mathcal I$ increases such a row.

## Carrying a margin forward

Here is the useful induction. Suppose one round b acts on even indices at least n. For all $x\ge n$ require
$$
p\ge2x+5\quad\Longrightarrow\quad b(p)\ge2f(x)+5.
$$
Only p must be even. If $b(n)\ge2N+5$, then
$$b^{[i+1]}(n)\ge2f^{[i]}(N)+5\qquad(i\ge0).$$

We paid for the initial margin once. The next comparison needs the same margin, so we arrange to **return it**. A proof that only returns $f(x)$ would have to rebuild the margin every time. The upper estimate just needs $b(p)<f(p)$, since f is increasing. Both B and D have only zero and the positive multiples of six as numerical inputs. At a positive hit n there are exactly r rounds. Earlier hits have fewer rounds, so the asserted upper bound also covers the entire record. The previous interval's upper bound lies below the next interval's lower bound, proving strict records at the hits.

### The 34-bit fixed argument

For fixed even $n\ge6$ use the [exact arithmetic](297-fixed.md) of B. A round from p gives $b_n(p)=g_p(n)$. For clarity the rows are

$$
h_0(x)=x^n,\quad h_{j+1}(x)=h_j^{[x]}(n),\quad
\ell(x)=n^{h_x(n)},\quad g_2(x)=\ell^{[x/2]}(n),\quad
g_{j+1}(x)=g_j^{[x]}(n).
$$

On even $y\ge n$ that proof gives $g_j(n)\ge 2^{j-2}n$, $g_{j+1}(n)\ge g_j(g_j(n))$ and $g_{2+2x}(y)\ge(\mathcal I^{[x]}A)(y)$. Take $j=2+2x$. Then $g_j(n)>x$, hence $g_{j+1}(n)>L(x)$. Two further rows at least quadruple that value. Thus $p\ge2x+5$ gives the required margin. The first round gives $2^{n-2}n\ge2N+5$ as a lower bound.

For the upper side [297](297-fixed.md) gives $g_2(y)\le (\mathcal I A)(y)$. Each successor starts its iteration at the original n, which is at most y. Thus $g_p(n)\le(\mathcal I^{[p-1]}A)(n)<L(p)$, as needed.

### The 33-bit moving argument

Use the round b in [278](278-reset.md) and [306](306-reset.md). For even $s\ge6$ those proofs give $8s\le b(s)<T(s)$ and
$$b(s)\ge(\mathcal I^{[k]}Q)(s)\qquad(2k\le s-3).$$

If $s\ge2x+5$ take $k=x+1$. The first application of $\mathcal I^{[x]}Q$ at s exceeds $T(x)$. There are at least two more doublings, so the result exceeds $2T(x)+5$. Initially $8n\ge2N+5$. This proves the claimed depth on the higher scale.

## Predicting the exact depth from the program

There is a common generalization to both types of rounds. In B or D replace the outer loop count by a product $h(n)$ of one or more application trees of the input, and replace the starting value by another such tree $v(n)$. In syntax this is

$$
\lambda m.\left(Q_1(Q_2(\cdots(Q_d\,S)\cdots))\right)V
$$

with S the original update and only m at the leaves of each $Q_i$ and V. For instance $m(m S)$ has count $n^2$, whereas $(m m)S$ has count $n^n$. This follows from $C_u C_v=C_{v^u}$ at positive indices and the composition of powers. An unapplied power is always used on its eventual argument here.

On a tail, the only hits are multiples of six. In D this is [the clock theorem](306-reset.md). For B, indices in every tree are at least n and have n's parity and divisibility by three. The [fixed-argument proof](297-fixed.md) starts at **any** numeral in that parity class of index at least n. The return period is three for even n and four for odd n. An odd count cannot finish a period of four. For even n the result returns exactly when $3\mid h(n)$.

The exact depth, against L for B and T for D, is eventually

$$
\boxed{h(n)/3-\mathbf 1_{\{V=m\}},\qquad n=6\lfloor N/6\rfloor.}
$$

With a single leaf as seed the proof above works unchanged. With any larger seed, $2N+5\le n^n\le v(n)<f(N)$ eventually. The last bound holds since a fixed tree has primitive recursive index. The starting value already supplies the margin. We can apply the lower estimate from the first round and spend one application of f before starting the upper estimate. Earlier successful inputs contribute smaller values on a tail because $h(n)$ increases strictly and the starting depths differ by at least one. Any fixed prefix is eventually exceeded. Thus a larger seed buys **exactly one** extra unit of depth, even if its own tower is arbitrarily complicated.

### The seven moving programs

Here are the exact eventual depths relative to T of [the seven programs in note 306](306-reset.md). Put $r=n/3$ as above. The columns refer to the cutoff modulo six.

| Program | 0, 1 | 2, 3 | 4, 5 |
|---|---:|---:|---:|
| D | $r-1$ | $r-1$ | $r-1$ |
| Outer | $r-1$ | $r-1$ | $r-1$ |
| Seed | r | r | r |
| Delay | $r-2$ | $r-2$ | r |
| Probe | $r-1$ | r | r |
| Square | $n^2/3-1$ | $n^2/3-1$ | $n^2/3-1$ |
| Clock | $n^n/3-1$ | $n^n/3-1$ | $n^n/3-1$ |

For Delay use the last hit t of residue four. There are $(t-1)/3$ rounds and $N\le t+5$. For Outer and Probe at the ordinary hit n put $u=b^{[r]}(n)$. The reported answers $u^n$ and $n^u$ still lie below $T^{[r]}(N)$. Indeed for the last round $u=b(s)$, [306](306-reset.md#the-new-upper-bound) proves $b(s)\le V_s^{[2]}(s)$ while $T(s)=V_s^{[s]}(s)$ with $V_s=\mathcal I^{[s-1]}Q$. A third call suffices for either power, since $V_s(y)>y^y$ for $y\ge s\ge6$. The ordinary hit exceeds all earlier extra hits by [306](306-reset.md#three-extensions-outside-that-family).

For Probe at $n+2$ put $s=b^{[r]}(n+2)$ and $x=T^{[r-1]}(N)$, where $n+2\le N\le n+5$. We have $s\ge2x+5$. In the notation of [278](278-reset.md), $e_{s-1}$ dominates $\mathcal I^{[x]}Q$ because $2x\le s-3$. Hence
$$
T(x)<e_{s-1}(s)\le e_s(n+2)\le b(s)<T^{[r+1]}(N).
$$
This additional hit therefore buys one unit at precisely the four indicated cutoffs. The other rows are instances of the tree theorem.

Equal depths can hide a strict comparison. For example D and Outer have identical depths while Outer wins at every sufficiently large cutoff. The [earlier comparator](../reset37.py) handles these ties.

## Replay and limits

Run `python3 round_depth.py` for the sources and symbolic answers, or pass closed BLC strings as arguments. Run `python3 -m unittest test_round_depth test_reset37 test_partial34` for recognition, growth margins and regression checks. The program recognizes the two infinite families by syntax and declines unsupported inputs. A formula marked eventual gives no effective common threshold. All new inequalities here are hand proofs. They neither formalize the archived census nor establish an unrestricted winner at 35 bits.

[j]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/278-champion.md
