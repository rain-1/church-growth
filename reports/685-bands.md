# 685. Eight programs, two orders, and the price of an unfinished round

[Search](683-search.md) · [The mixed program](684-mixed.md) · [Recognizer](../bands685.py) · [Exact sources](683-replay.txt)

On a Church input $M=C_n=\lambda fz.f^{[n]}z$ supplied for free, let S be the BLC length of the full unshared normal-order β-normal form, without η. All eight programs below normalize on every input. **Among these eight** the eventual pointwise orders are

~~~text
even    XX > XM > power clock > square > pair > B > identity > erase
odd     XX > XM > power clock > square > B > identity > pair > erase
~~~

There are two surprises. An extra bit can cost a whole diagonal. And the old [36-bit competition](606-census.md) between B and identity disappears. Looking at every answer, B wins that comparison even on the progression where identity used to pass it.

## The eight terms

Each row gives the body under λm. Write $T=\lambda a b.b\,a\,m$, $D=\lambda x.x\,T$ and $I=\lambda z.z$. Applications associate to the left. The power clock below is distinct from the 37-bit [Clock](306-reset.md).

| Name | Bits.rank | Body |
|---|---|---|
| B | 34.2755771 | `m D m` |
| erase | 35.5036636 | `m (λx.x (λa b.b x m)) m` |
| identity | 36.8761854 | `m D I` |
| pair | 37.17253322 | `m (λx.x x (λa b.b a x)) m` |
| square | 38.32201996 | `m (m D) m` |
| power clock | 38.32451316 | `m m D m` |
| XX | 39.59346955 | `m (λx.x (λa b.b a x x)) m` |
| XM | 40.110713569 | `m (λx.x (λa b.b a x m)) m` |

Take $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$, $P_0=F_0$, $P_{i+1}(x)=F_{\omega\cdot i+x}(x)$, so $P_i=F_{\omega\cdot i}$. Write $L=P_2$. All comparisons below hold on sufficiently large inputs in the given progression. Costs include the answer even if it is a function.

## Changing the clock

A nonempty application tree of m evaluates for $n\ge2$ to a Church numeral whose index is given by the leaf n and the binary rule $(a,b)\mapsto b^a$. For any fixed list of such trees $Q_1,\ldots,Q_d$, $d\ge1$, the body

$$
 (Q_1(Q_2(\cdots(Q_d\,D)\cdots)))\,m
$$

performs h updates by D, where h is the **product** of the indices. Indeed supplying a Church numeral with a unary operation gives its power, and a power of a power multiplies exponents. T still contains the original M. At zero each tree gives $C_0$ or I, so the final action is identity or D on $C_0$. At one the effective count is one. Both cases normalize.

The [fixed-argument proof](297-fixed.md) gives a return to a numeral after three steps on even inputs and four on odd inputs from each reached seed. In the odd case step three already produces $H_k=T^{[k]}M$ with a large k. Count that step as the round for size purposes. Put

$$
 r(h,n)=\begin{cases}
 \lfloor h/3\rfloor&n\text{ even},\\
 \lfloor(h+1)/4\rfloor&n\text{ odd}.
 \end{cases}
$$

Then with $r=r(h,n)$,

$$ L^{[r-1]}(n)<S(n)<L^{[r]}(n). $$

Here are the exact facts used from [655](655-witnesses.md#keeping-a-margin-across-resets). From a numerical seed p of the correct parity the next counted index (numeral or k) is at least $a_p(n)$, with $a_2=P_1$ and $a_{i+1}(x)=a_i^{[\lfloor(x-1)/2\rfloor]}(n)$. It exceeds $2n+5$ on the first round and reaches at least $2L(x)+5$ if $p\ge2x+5$, $x\ge n$. Completing the odd fourth step never reduces the index. The waiting power and the second state both have size at least the previous index. Conversely the [one-round upper bound](655-witnesses.md#pricing-the-odd-swaps) gives $32z^2<L(p)$ even for the full size with either of those residual states, or for the odd third step itself. These are local estimates independent of h. Iterating proves the displayed bounds including the last partial round.

Thus B, square and the power clock have counts $n,n^2,n^n$ respectively. Both 38-bit programs beat $F_{\omega\cdot2+1}(n)=L^{[n]}(n)$ and are beaten by its second iterate, since $n^n<L(n)$ eventually. The power clock wins between the two by the disjoint round counts. More generally **every fixed clock of the displayed kind** has primitive recursive h, so even the longest such clock eventually loses to $P_3$.

## Why identity loses

[600](600-wide.md) shows that identity spends four moves reaching a seed $p_0=h_n(n)$, with $h_0(x)=x^n$ and $h_{i+1}(x)=h_i^{[x]}(n)$. The seed has the right parity and $2n+5<p_0\le F_{n+3}(n)<L(n)$ eventually. The upper estimate follows by starting at $F_3$ and taking one successor per update on $x\ge n$. The remaining $r_A=r(n-4,n)$ rounds therefore give

$$ L^{[r_A]}(n)< S_{\rm identity}(n)< L^{[r_A+1]}(n). $$

There is a subtlety when comparing this with B. The two intervals can overlap. Instead align the last counted rounds, giving B a head start of $r(n,n)-r_A\ge1$ rounds. Its first completed round already reaches

$$
 a_n(n)\ge a_3(n)\ge P_1^{[3]}(n)>2p_0+5 .
$$

Indeed $P_1(n)>n+3$, so the second call covers $F_{n+3}(n)$ and the third gives the margin. Further complete rounds increase the index. Now if identity starts a round at x and B starts at least at $2x+5$, B reaches at least $2L(x)+5$, whereas identity's next index and even its whole answer if stopping there are below $L(x)$. This preserves the inequality until the final comparison, regardless of which residual shapes are printed. The earlier numeral-only result on cutoffs 4 and 5 modulo six remains valid.

## Pair and erasure

For pair use [655](655-witnesses.md) with $c(x)=5x+6$. On even inputs its size lies strictly between $c(L^{[n/2]}(n))$ and $c(L^{[n/2+1]}(n))$. On odd inputs the bounds are $c(L(n))$ and $c(L^{[2]}(n))$. One further L call covers c. This places pair above B on even inputs and below identity on odd ones, and below square throughout.

In erase the variable a is discarded. From $V=C_s$ let $Q=\lambda b.b\,V\,M$. Three consecutive updates give $\lambda a.Q$, then Q, then $M\,Q\,M$. For the third, write $Q'=\lambda b.b\,Q\,M$. The expression $Q\,(\lambda a.Q')$ reduces to $Q'\,M=M\,Q\,M$. On a numeral of index y, Q computes $n^{s^y}$. A round therefore uses n iterations of this fixed arithmetic rule starting at n. For $n\ge2$ ordinary primitive recursion covers all rounds and the costs of both residual forms. Zero and one stop before the second update. Thus erase is last, even though its numerical answers already exceed most practical ways of printing them.

## Duplicating the seed versus remembering the input

Take XX and XM with their own updates replacing D in the general clock construction, and optionally replace the final m by any application tree of m with index v. Now $r=\lfloor h/3\rfloor$. For $n\ge2$ the starting seed satisfies $v\ge n$. At zero the only possible seeds are $C_0$ and I, with zero or one effective update. Both normalize since the constructor with either seed is normalizable. At one the seed is $C_1$ and the single update also normalizes. On the tail,

$$
\begin{aligned}
 P_4^{[r]}(v+1)&<S_{\rm XX}(n)<P_4^{[r]}(v+3),\\
 P_3^{[r-1]}(v)&<S_{\rm XM}(n)<P_3^{[2r+1]}(v).
\end{aligned}
$$

For XX use the [three-step theorem](486-constructions.md). A full round at s returns $b(s)\ge2P_4(s+1)$ with $16b(s)^2<P_4(s+2)$ for $s\ge8$. Put $w=5s+6$, $u=4+s(11+2w)$. The three possible final sizes from s are

$$w,\qquad u,\qquad 15+2u+s(10+2w).$$

As in [684](684-mixed.md#the-two-numerals-in-a-round), the first waiting power carries two copies of the seed per layer. Its successor has two copies of the waiting power in its base and two seeds in each layer. All three sizes lie between s and $64s^2$. If the last reached seed is t, then $16t^2<P_4^{[r]}(v+2)$ by induction, since $16s^2>s+2$. One extra unit in the starting argument absorbs the factor four. Indeed $P_4(x+1)>4P_4(x)$ for $x\ge8$ by the successor defining its last row and repeated doubling. The lower estimate follows by iterating the first one-round inequality.

For XM the comparison rows in [684](684-mixed.md#why-the-third-diagonal-is-necessary) give $b_n(v)\ge a_v(n)\ge2^{v-2}n>2v+5$ on the first round, since the final readout includes a call to $u_v$ from n. Apply the margin there on every later round starting the comparison at v. The two-call upper bound is uniform for $s\ge n$ and the last call covers printing. This proves both estimates without requiring v and n to have the same parity.

For the two literal programs $h=v=n$. Hence $S_{\rm XM}<F_{\omega\cdot3+1}(n)<P_4(n)$ eventually, below XX, yet XM exceeds every fixed number of $P_3$ calls. Even replacing XM's clock and seed by arbitrary fixed trees cannot catch the original XX. In fact $v,2r+1<P_3(n)$ eventually by primitive recursiveness, so $P_3^{[2r+1]}(v)\le F_{\omega\cdot3+1}(P_3(n))<P_4(n)$ for large n. For the last strict inequality already $F_{\omega\cdot3+2}(n)$ pays for both operations.

## Replay and limits

Run `python3 -B bands685.py` and `python3 -B -m unittest test_size683`. The recognizer returns bounds $P_i^{[l]}(n+a)<S<P_i^{[u]}(n+b)$ via `Band(i,l,u,a,b)`. It evaluates only the small clock and seed expressions at the supplied n. A bit budget can cause it to abstain. Its minimum input guard is not a certified starting point for the eventual inequalities. Erase is handled separately by the primitive recursive argument. The tests check sources, clocks and the first two residual sizes directly. They do not prove the unbounded inequalities. No optimality claim over all terms of any length follows from this eight-way comparison.
