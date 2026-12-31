# 650. A growing row index and two exceptional diagonals

**We have the growth rate of one challenger on its entire even tail.** The row of the fast-growing hierarchy needed to bound its numerical output is $\omega+k$, where k grows on the order of $n^{n+1}$ on successful even inputs. These outputs lose to Cascade. For the other challenger we now know exactly when an important internal operator returns to a numeral, including a complete split between even and odd inputs.

There are still [two open unrestricted comparisons](../results/round645/open37.csv) at 37 bits. No program has been removed on the strength of a restricted domain or an internal calculation. [17 possible total rivals to P](../results/round645/total37.csv) remain. Only 17237989 appears on both lists.

[Input checker](../frontier650.py) · [Test output](650-replay.txt) · [Previous round](645-frontier.md) · [Project overview](529-state.md)

## 13772261. The input chooses an enormous row

~~~text
0001011000011010000001100101101110110
λm.m (λx.x x) (λa b.b (b m a))
~~~

Supply $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Use full normal-order β including under binders without η. Only a literal Church numeral up to renaming contributes its index. The starting record is $-1$.

| n modulo 6 | Full source from $n\ge10$ | Proof |
|---:|---|---|
| 0 | Numerical | [New band theorem](647-even.md) |
| 1 | Open | [Partial evaluator](648-odd.md) |
| 2 | No full normal form | [A moving boundary](644b-boundary.md) |
| 3 | No full normal form, already from three | [An ancestral return](621-strip.md) |
| 4 | Numerical | [New band theorem](647-even.md) |
| 5 | Open | [Partial evaluator](648-odd.md) |

Here the input squares $G=\lambda a b.b(b M a)$ exactly n times. Write $W_i=G^{[i]} G$ and $w=n^{n+1}$, with brackets for iteration. How can we reason about a tower whose height is w? On the two successful progressions, only products of towers with **ten possible height differences** are needed in the main induction. Even with the exceptional bottom rows, this gives a linear number of calculation stages in w. The second square gives a waiting power of $W_{w-1}$. The third is a numeral. Every further square replaces the index s by $s^s$.

Using $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and $F_\omega(x)=F_x(x)$, [647](647-even.md#why-these-are-very-large-even-among-numerical-answers) proves for some fixed positive integer c and all sufficiently large successful even n,

$$ F_{\omega+w-3}(n)\le m(n)<F_{\omega+c w}(n). $$

This gives more than an eventual bound on one subsequence. Let $R_{\rm even}(N)$ be the largest index earned on an even input at most N, and let t be the last input at most N with residue zero or four. Then $N-3\le t\le N$. Put $v=t^{t+1}$. At **every sufficiently large cutoff**,

$$ F_{\omega+v-4}(N)<R_{\rm even}(N)<F_{\omega+c v}(N). $$

Indeed the successful input t alone gives the lower bound. Of the t applications in $F_{\omega+v-3}(t)$, one already raises the argument past N. The upper bound follows from monotonicity in the finite tail index and argument, absorbing finitely many earlier scores. Thus the least k with $R_{\rm even}(N)<F_{\omega+k}(N)$ is $\Theta(t^{t+1})$. Replacing t by N inside that last expression would miss the gaps between successful inputs.

In particular the even record eventually exceeds every $F_{\omega+p(N)}(N)$ for fixed natural-coefficient polynomials p. Yet it is eventually below $L(L(N))$ for $L(N)=F_{\omega+N}(N)$ because $c v<L(N)$. This is already [below Cascade](628b-depth.md). **Only odd inputs one and five modulo six can now change the comparison.**

On those inputs there is a known [obstruction to using fixed periods](627-periods.md). The [new evaluator](../odd648.py) instead follows exact counts. It can stop when it proves that the calculation regenerates an ancestor. Its other important exit comes when G wraps a waiting power of a $W_j$. At the third level the first possible exit of that kind has [one precise trigger](648-odd.md#exactly-where-the-third-orbit-can-leave). At larger levels some restarts still require evidence that the ancestor really recurs. Resource exhaustion gives no conclusion.

## 17237989. When the second operator comes back

~~~text
0001011000011000000101100110111011010
λm.m (λx.x (λb c.c (c x) b)) m
~~~

Reset notation. Put $D_x b c=c(c x)b$, $A=D_M$, $U=M A$, $W_i=(D_U)^{[i]}M$. Compare successive calls of $W_2$ from M, an [internal calculation](632-mixed.md#descent-from-the-actual-source) of the third update.

| Input | Does this orbit ever return a numeral after the start? | What determines the answer? |
|---|---|---|
| [Odd from 11](646-offsets.md) | Infinitely often | The times between returns are $(a_i+5)/2$, with $a_{i+1}\ge n a_i$. |
| [Even from four](649-swap.md) | Never | Two countdowns end in powers of $W_1$ forever. Every positive state y nevertheless gives a numeral under $y(y M)$. |

The odd proof begins with a very sparse table. Put $Y_i=A^{[i]}M$. For $k\ge1,l\ge2$,

$$ Y_{2k+1} Y_{2l}\ \text{is nonnumerical exactly when}\quad k-l=b\ \text{or}\ k-l=-b-1, $$

where $b=f^{[2n^{n^2}]}(n)$ and $f(t)=n^{n^{t^2}}$. The nonnumerical results are normalizable powers. The same test works on the permitted powered right arguments. The actual generated heights in two crucial applications are too widely spaced to land on either offset unless equal, and equality is safe.

This proves two alternating seeds. At height three above $W_1$ and height two above $W_2$, a single call takes the parent and every permitted power of the parent to a numeral. Each seed propagates upwards by two forever. The even seed above $W_2$ supplies precisely the [earlier conditional hypothesis](641-survivor.md#two-ways-to-discharge-the-tests-after-a-single-step) on that base.

We also [raise the unconditional normalization range](646b-loss.md) for all finite iterates of $W_j$ from M on odd inputs from 11. Where the old proof allowed a last application to spend every lower level, the last two are now protected by the weight accumulated in the preceding calls.

| Input | Previous last j | New last j |
|---:|---:|---:|
| 11 | 7 | 9 |
| 101 | 52 | 54 |
| Odd $n\ge11$ | $(n+3)/2$ | $(n+7)/2$ |

**The level restriction remains.** The calculation exposes indices up to $2n^{n^2}-2$. A general induction would need a way to synthesize the next seed when the bottom itself has a changing return time. The enclosing applications and the size of any eventual score remain separate questions.

## Replay

~~~sh
python3 -B frontier650.py 101
set -e
for f in offsets646 even647 odd648 swap649 frontier650; do python3 -B $f.py; done
python3 -B -m unittest test_frontier650 test_offsets646 test_even647 test_odd648 test_swap649 test_survivor641 test_even642 test_gap643 test_square644 test_boundary644b test_frontier645 test_descent637 test_fixed638 test_gap639 test_square639b test_frontier640 test_mixed632 test_fixed633 test_more634 test_square635 test_gap635 test_frontier636 test_periods627 test_updates628 test_depth628 test_fixed629 test_more630 test_frontier631 test_strip621
python3 -B frontier636.py
python3 -B frontier640.py
python3 -B frontier645.py
~~~

[117 tests passed](650-replay.txt), with byte-for-byte reproduction of the three earlier censuses. The tests include 338,000 pure products, 36,400 mixed products and 960,960 spacing checks in the odd argument swap, 31,939 even product cases, and checks of the band and adjacency rules in the squaring program. Finite tests exercise the algebra with small parameters. The infinite inductions and growth bounds are handwritten, without Lean verification.
