# 406. What if we gave the closure a different argument?

[Melo](385-melo.md) makes extraordinary use of a simple operation. With $C_n=λf x.f^{[n]}x$, $M=C_2$ and $T=λg y.y g M$ we have

$$
 T g C_n→^* g^{[n]}M .
$$

This suggests testing whether a closure can use an **external** Church numeral to repeat a previously unknown operation. We found 326 sources worth following among the public 49-bit holdouts. None had registered as a numeral builder in [397](397-runtime.md). One exposes an operation that squares the initial value and uses a separate linear iteration count. Another synthesizes a clock with $2n^2$ ticks. **No improvement on Melo is established.** The second program is still open here.

Use full β-normalization without η and unshared BLC bit length. Unless otherwise stated, numbers identifying sources are one-based rows of [this ledger](../results/probe49.tsv), ordered by bit string. Evidence here consists of finite tests, certificate checking and handwritten arguments.

## Test the action, then test the source

The [probe](../probe49.cpp) runs the closure machine of 397 for up to 4,096 transitions on each of the [27,085 published sources](https://github.com/rain-1/lambweh/blob/c3cc36a/results/sweep/remaining49.csv.gz). At each lambda encountered, copy the closure $F$ including its environment. In isolation, test both $F g C_n$ and $F C_n g$ at $n=2,3,4$ with **fresh rigid** $g$. The original argument stack is absent. Each isolated test has 512 units of fuel, charging each head inspection, including readback. The main computation continues unchanged.

Seek strictly increasing counts $k_2,k_3,k_4$ of unary applications of $g$. At depth zero a successful answer looks like

$$
 g^{[k_n]}s_n
$$

with all three seeds $s_n$ fully read back, closed, and free of $g$. The scanner also records weaker observations with leading binders, ambient variables or incomplete seeds. Only depth-zero successes with closed seeds enter the selection. We retain sources having **either** three identical seeds **or** three Church-numeral seeds, including zero. We exclude sources with any literal $C_j$ for $j≥2$ using [403](403-boundary.md).

| Stage | Distinct sources |
|---|---:|
| Increasing counts anywhere, including weaker observations | 12,976 |
| After removing literal numerals of index at least two | 11,075 |
| Depth zero with closed seeds | 867 |
| Same closed seed in all three tests | 162 |
| Three numerical seeds | 177 |
| Both criteria, possibly at different closures | 13 |
| **Union** | **326** |

Among the 177 numerical cases, 168 give seed indices $(2,3,4)$, eight give $(0,0,0)$ and one gives $(4,9,16)$. Across the **entire** snapshot only five sources yield an identical positive Church seed in all three tests. All five already contain a literal numeral. The probe catches Melo itself with counts $(2,3,4)$ and seed two at transition 17. These numbers concern the stated finite probe only. In particular we need not have reached every interesting closure, and three samples cannot establish a law for all inputs.

A source can have several qualifying signatures. The ledger displays the one with most applications at four, breaking ties by frequency and earliest detection, then scanner order. The [driver](../probe49.py) independently reconstructs six featured closures, puts the fresh variable under a binder and checks all 18 predicted **entire normal forms** by substitution. The test parameters say what the closures can do. They need never receive those arguments during the actual run.

For verdicts we return to the original 49 bits. We checked 239 full-divergence certificates from Lambweh's lazy flow with the independent constraint checker from [393](393-literal.md). Five successive policy batches prove 161, 46, 18, 12 and 2. Between the third and fourth batches, shared syntax reduction with a 20,000-node budget gives exact sizes for 33 more sources. The largest of those answers is 78,439,391 bits at row 228, far below Melo. The next argument proves one further divergence. That leaves **53 open here**. These are local results on an older snapshot, and may overlap proofs elsewhere.

## Row 34. Squaring the seed, then losing the whole computation

This is the sole square-seed detection.

~~~text
0001000101101010000001100101110100001111001111010
λ_.(λu.u u u) H
H = λx g.g(x g (λy.x(x y)))
~~~

For $j≥1$, $r≥0$ use the abbreviations

$$
 D_j(x)=λy.x^{[j]} y,\qquad
 H_{r,j}=λx g.g^{[r]}(x g (D_j(x))).
$$

For every positive numeral, $D_j(C_n)$ reduces to $C_{n^j}$ by composition of iterators. Thus

$$
 H_{r,j} C_n g →^* g^{[n+r]} C_{n^j}.
$$

Our case has $r=1,j=2$. This supplies two parameters from the same numeral. The self-application fails for a reason independent of both parameters.

**Saturation lemma.** Form trees by application from any of the $H_{r,j}$ and by the unary constructors $D_j$. A tree containing a subterm $p q s$ made with two application nodes in this grammar has no full normal form.

The reason is that two consecutive applications regenerate two consecutive applications. Peel the left spine of this subterm. If it begins with an H, contract the first two arguments. The resulting body contains $x g (D_j(x))$ with the two actual arguments substituted, another such pair. If it begins with $D_j(a)$, the first two arguments $b,c$ give $(a^{[j]} b)c$. Since $j≥1$ this contains two consecutive applications as well. Choose the regenerated pair and repeat forever.

Here an infinite reduction suffices because every binder in these trees is used. To see the point, take a term with this non-erasing property and finite full leftmost-outermost length $L$. Every β-contraction strictly decreases $L$. Induct on $L$. The leftmost step itself is immediate. Any other contraction is disjoint from or inside the first redex. The first redex is still first after the other contraction. Taking it now gives the same term as taking it first and then contracting the residual copies of the other redex. At least one copy survives, since an argument is used at least once. Substitution preserves the non-erasing property, so the induction hypothesis applies to each residual in sequence. This proves strict decrease and rules out the infinite reduction above.

The source opens under its unused binder to $H H H$. The lemma applies to that body. The unused **outer** binder causes no difficulty since full normalization requires its body.

## Rows 59 and 70. Two ways to build a faster clock

Row 59 visits the one-step reduct of $S S$ for $S=λz g y.y(y(y g))z$. The action is

$$
 S S g C_n →^* g^{[n^3]} S.
$$

Its cubic clock is the steepest sampled among the selected signatures at four. The actual program has no full normal form by checked lazy flow at the last budget.

Row 70 remains more interesting. Here is its entire launch.

~~~text
0001000110100001100101100010000001111001100110110
λ_.(λx.x x) U
I = λy.y
P_x = λa b.x(b(b a))
U = λx.x(x I P_x)
~~~

The source opens to $U U→U A$ with $A=U I P_U$. Now $U I→^*P_I$, hence $A→^*λb.b(b P_U)$. The closure at transition 206 is $P_A$. Its behavior is exact for every positive $n$. Put $h=C_n(C_n g)$. Applied to a supplied argument, $h$ performs $n^2$ calls to $g$. Thus

$$
 P_A g C_n →^* A h →^* h(h P_U) →^* g^{[2n^2]} P_U.
$$

The repeated seed is a fixed closed program, with a 70-bit normal form. Indeed $P_U a b→^* y(y I P_y)$ with $y=b(b a)$, already normal after expanding $P_y$. The extra factor two comes from the captured history of the computation. It is absent from the source spelling of $P_x$.

For comparison, row 71 constructs $λg y.y(I y g)I$, giving $g^{[n^2]}I$ on $g,C_n$. Rows 114 and 183 test in the opposite order, $C_n,g$, and also use square clocks. These four are the unresolved rows with selected count triples $(8,18,32)$ or $(4,9,16)$. Row 70 has a concrete obstruction to a direct comparison with Melo. The repeated value is itself a higher-order operator. Even a proof of the counterfactual action at **every** input leaves the actual launch $U A$ to understand.

## Replay

Place [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside this project. The command checks the input digest, compiles both C++17 programs, verifies the flow certificates and regenerates the ledger. The last two commands optionally reproduce the unfiltered observations.

~~~sh
python3 -BO probe49.py ../lambweh > /tmp/probe49.tsv
diff -u results/probe49.tsv /tmp/probe49.tsv
g++ -std=c++17 -O3 probe49.cpp -o /tmp/probe49
gzip -dc ../lambweh/results/sweep/remaining49.csv.gz | /tmp/probe49 > /tmp/probe49-all.tsv
~~~

> **Follow-up.** [The return for 70](412-clock.md), [the archive comparison](413-bridge.md) and [two more table proofs](414-roots.md) leave [23 open probes](../results/open49.tsv).

**Follow-up.** [Report 419](419-portfolio.md) gives the final classifications for [all 326 feedback programs](../results/feedback-final49.tsv) and the results of a wider test.
