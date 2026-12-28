# 382. Three calls beat 77 bits. Sixteen still lose to 76.

**Handwritten theorem.** For these particular closed programs the full normal-form lengths satisfy

$$
 \boxed{N_{77}<N_{79}<N_{76}}.
$$

Here 76 and 77 are the two [wiki programs](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions), and 79 is the two-copy program of [380](380-below.md). The last comparison closes the gap left by the estimate in 380. In particular this 79-bit program offers no improvement over the 76-bit result if one allows a budget of *at most* 79 bits.

The more informative result is an interleaving for a whole family. It determines **exactly how many calls** of the repeated operation in the 79-bit calculation are needed to pass the 77-bit value. Two are insufficient. Three suffice. The genuine computation supplies sixteen.

## The programs and their arithmetic

Use full β-normalization without η and one-based de Bruijn indices in compact displays. Application associates left. Write $C_n=\lambda f x.f^{[n]}x$, where brackets denote iteration. Expanding the first two definitions gives the following closed terms.

~~~text
K = λg a b y.y g   a b y
H = λg a b y.y g g a b y

76   (λm.m m K m m m m) C₂      (\11(\\\\14321)1111)(\\2(21))
77   (λm.m K m m m m) C₃        (\1(\\\\14321)1111)(\\2(2(21)))
79   (λm.m H m m m m) C₂        (\1(\\\\144321)1111)(\\2(21))
~~~

Every result here is a literal numeral $C_p$ costing $5p+6$ unshared BLC bits. We compare indices p first.

Work on integers $x\ge2$ with strictly increasing functions $f(x)\ge x+1$. Admit operators B on this function class which are order preserving and inflationary, so $Bf\ge f$. All orders are pointwise. Write

$$
\begin{aligned}
 g_n(x)&=x^n,\qquad A_n f=f^{[n]},\qquad (Df)(x)=f^{[x]}(x),\\
 (V_{0,n}(B)f)(x)&=(B^{[n^x]}f)(x),\\
 (V_{j+1,n}(B)f)(x)&=((V_{j,n}^{[x]}B)f)(x),\\
 (R(B)f)(x)&=(B^{[2^{2^x}]}f)(x),\\
 (Q(B)f)(x)&=((R^{[2^{f(2)}]}B)f)(x).
\end{aligned}
$$

The transformations V, R, Q preserve the operator class and its order and are inflationary. In each formula increasing the iteration count increases the iterate weakly. Comparing iterates one at a time proves order preservation. The final function is strictly increasing in x because its argument increases and the count does not decrease. For Q, the count is constant in x and is monotone in f. The same induction gives monotonicity of V in $n\ge2$.

Put $V_j=V_{j,2}$. With a fresh symbol T to distinguish an operator from its final value, set

$$
 T_{k,n}=V_{1,n}^{[k]}(A_n),\qquad
 Y_k(n)=(T_{k,n}g_n)(n),\qquad B_k=Q^{[k]}(A_2),\qquad
 W_k=(B_k g_2)(2).
$$

The three **indices** are exactly

$$
 p_{76}=(V_3(A_2)g_2)(2),\qquad
 p_{77}=Y_3(3),\qquad p_{79}=W_{16}.
$$

For 76, $C_2 C_2$ gives $C_4$. The iterated term $K^{[4]}C_2$ represents $V_3$. Indeed $K C_n B f C_x$ opens to $C_x C_n B f C_x$ with clock $n^x$, and each further K iterates the previous transformation x times. For 77, $K^{[3]}C_3$ represents $V_{2,3}$. Its last argument is three, so the exact value uses three iterations of $V_{1,3}$. See [174](174-third.md).

For 79 put $M=C_2$, $S=H M$. Its body after reducing the clock is

$$
 (H S) M M M \to_\beta^* S(S S) M M M
 \to_\beta^* M M M (S S) M M M
 \to_\beta^* ((S S)^{[16]}M) M M .
$$

At the first type of use, $S B f C_x$ opens to $C_x M M B f C_x$, giving R. At the second type, $(S S) B f C_x$ opens to $f M M S B f C_x$. The prefix $f M M$ computes the numeral for $2^{f(2)}$. The S that follows now acts in the first role, so $S S$ represents Q. The three remaining M's represent $A_2$, $g_2$ and the final argument 2, respectively. All these statements are about applications to represented arguments. They follow by finite iteration of directed reductions, as in 380, and do not require η or normal forms of partially applied operators.

## A uniform interleaving

For every $k\ge1$,

$$
 \boxed{Y_k(2)<Y_k(3)<Y_k(4)<W_k<Y_{k+1}(2).}
$$

The initial comparisons follow from monotonicity of $A_n,g_n,V_{1,n}$ in n and strict increase in the final argument. The key to the other two is to retain one extra transformation on the outside as k increases. That lets us compare **one new Q with one new $V_1$**, uniformly in k.

We use $V_0(A_2)\ge D$, since this operator repeats f exactly $2^{2^x}$ times at x. Also $R(B)\ge V_{0,4}(B)$ for every admitted B, since $2^x\ge2x$ for $x\ge2$. In particular $R(A_2)\ge D,A_4$.

### Lower bound by raising the value at two

For $B\ge A_2$ we claim

$$
 R(Q(B))\ge V_{1,4}(R(B)).
$$

Let $T=Q(B)\ge R(B)\ge D$. To evaluate $R(T)f$ at x we have $2^{2^x}$ iterations of T. Spend x of them on $h=T^{[x]}f$. Each application of T increases the value at two by at least one, since $(T u)(2)\ge u(u(2))>u(2)$. Thus $h\ge f$ and $2^{h(2)}\ge x+1$. Use one further T and discard the remaining iterations by inflationarity. This gives

$$
\begin{aligned}
 (R(T)f)(x)&\ge(Th)(x)\\
 &=((R^{[2^{h(2)}]} B)h)(x)\\
 &\ge ((R^{[x]}(R(B)))f)(x)\\
 &\ge ((V_{0,4}^{[x]}(R(B)))f)(x).
\end{aligned}
$$

This is the desired bound. Starting with $R(A_2)\ge A_4$ and iterating the inequality gives $R(B_j)\ge T_{j,4}$ for every j.

At the final call of Q, the input function is $g_2$, so the count $2^{g_2(2)}$ is exactly 16. For $k\ge1$, put $T=V_{0,4}^{[4]}(T_{k-1,4})$. Then

$$
 W_k=((R^{[16]} B_{k-1})g_2)(2)
 \ge ((R^{[15]} T_{k-1,4})g_2)(2)
 \ge (R(T)g_2)(2).
$$

The last step spends four of the fifteen transformations to build T and keeps at least one more. Now $T\ge D$, so $T g_2\ge Dg_2\ge g_4$ since $x^{2^x}\ge x^4$. Write $h=T(Tg_2)\ge T g_4$. Then $h(2)\ge16$. Keeping just three of the sixteen iterations supplied by $R(T)$ gives

$$
 (R(T)g_2)(2)\ge(Th)(2)\ge h(h(2))>h(4)
 \ge(Tg_4)(4)=Y_k(4).
$$

### Upper bound by raising the final argument

For $B\ge A_2$ we have

$$
 R(B)\le V_0^{[2]}(B).
$$

In fact let $T=V_0(B)\ge V_0(A_2)\ge D$ and $z=(Tf)(x)$. Then $z\ge2^x$ by the explicit count for $V_0(A_2)$. So

$$
 (R(B)f)(x)\le(B^{[2^z]}f)(z)
 =(Tf)(z)\le(T(Tf))(x)\le(V_0(T)f)(x).
$$

Now for $C\ge A_2$ we claim

$$
 Q(V_0(C))\le V_0(V_1(C)).
$$

Put $T=V_1(C)$ and $z=(Tf)(x)$. Since $T\ge V_0^{[2]}(C)\ge V_0(D)$, we have $z\ge(D^{[3]}f)(x)$. The function $D f$ at least doubles its argument and $(D^{[2]}f)(t)\ge t2^t$. Using two iterations of $D^{[2]}f$ from x, the first reaches $u\ge f(2)\ge3$ and the second reaches at least $u2^u$. Thus with $p=2^{f(2)}$ we have $z\ge3p\ge2p+1$. This **extra unit** pays for the starting $V_0$ in the following calculation.

$$
\begin{aligned}
 (Q(V_0(C))f)(x)&=((R^{[p]}(V_0(C)))f)(x)\\
 &\le((V_0^{[2p+1]}C)f)(x)\\
 &\le((V_0^{[z]}C)f)(z)\\
 &=(Tf)(z)\le(T(Tf))(x)\le(V_0(T)f)(x).
\end{aligned}
$$

Since $B_0=A_2\le V_0(A_2)$, induction gives $B_k\le V_0(T_{k,2})$. Put $J=V_0(T_{k,2})\ge D$. At two, $V_0(J)g_2$ strictly exceeds $Jg_2$, because it supplies four applications and $J(Jg_2)\ge D(Jg_2)>Jg_2$. Therefore

$$
 W_k\le (Jg_2)(2)<(V_0(J)g_2)(2)
 =(V_1(T_{k,2})g_2)(2)=Y_{k+1}(2).
$$

This upper comparison also applies at $k=0$.

## Consequences at 76 and 77 bits

The interleaving gives $W_2<Y_3(2)<p_{77}<W_3$. Since W is nondecreasing, three calls of Q are necessary and sufficient to exceed this particular 77-bit program. The 79-bit program supplies sixteen calls.

The next level can choose its own repetition count. Put $B=V_2(A_2)$ and $h=B g_2$. Then $h(2)=Y_2(2)$ and $h(2)>16$, since already $V_0(A_2)g_2$ at two performs sixteen squarings. As $B\ge D$,

$$
 p_{76}=(V_2(B)g_2)(2)
 \ge (B(B g_2))(2)\ge h(h(2))
 > (T_{h(2),2}g_2)(2)=Y_{h(2)}(2).
$$

Here $V_2(B)\ge V_0(B)$ supplies at least two applications of B. The strict step uses $h(t)=(T_{t,2}g_2)(t)$ and $h(2)>2$. Thus **every** $W_k$ with $k<Y_2(2)$ is still smaller than $p_{76}$. In particular $p_{77}<p_{79}<p_{76}$.

## Finite source check and limits

The following checks the literals and budgets against the [source ledger](../results/short-hydras-source.csv). Run it in Python from the repository root.

~~~python
import csv
from cg_independent87 import parse, encode, wiki
with open("results/short-hydras-source.csv") as f:
    rows = list(csv.DictReader(f))
for bits, notation in [
    (76, r"(\11(\\\\14321)1111)(\\2(21))"),
    (77, r"(\1(\\\\14321)1111)(\\2(2(21)))"),
    (79, r"(\1(\\\\144321)1111)(\\2(21))"),
]:
    code, = [r["blc"] for r in rows if int(r["bits"]) == bits
             and wiki(parse(r["blc"])) == notation]
    assert len(code) == bits and encode(parse(code)) == code
    print(bits, code)
~~~

The calculation compares these three closed sources. The auxiliary functions $W_k$ are a mathematical family, with no assertion that each member fits into 79 bits. This argument leaves open the maximum among all 79-bit programs and the optimal bound under either exact-size or at-most-size conventions.

## A smaller exact ordering through 75 bits

The same arithmetic sorts **all 13 numeral-producing sources with $d=3$** through 75 bits in the [376 grammar](376-short.md). They have ten distinct outputs. The two leaders are both 72 bits. One program spends its extra m on K and the other spends it on the partial application K m. At this seed their results coincide by β-reduction.

The count follows directly from 376. The one-copy K mark at seed two costs $52+4b$ with b ordinary leaves. Four right arguments are required. With four leaves there is one shape, and with five there are $\binom{10}{9}=10$. Seed three and the two-copy H mark cost five and seven extra bits respectively, allowing four leaves in each case at the other parameter's minimum. Feedback costs at least $74+4=78$ bits.

Write $u_1=2$, $u_{i+1}=2^{u_i}$, so $u_4=65536$. Put $B=V_0(A_2)$ and $b(t)=(Bg_2)(t)$. Explicitly

$$
 (Bf)(t)=f^{[2^{2^t}]}(t),\qquad b(t)=t^{2^{2^{2^t}}}.
$$

Every displayed body is wrapped as $(\lambda m.\mathrm{body})\,C_2$, except the 73-bit row where the seed is $C_3$. Each row strictly exceeds the previous one. Programs on a common row tie.

| Bits | Body | Numeral index |
|---:|:---|:---|
| 68 | `K m m m m` | $b(2)=u_5$ |
| 72 | `m (K m m m m)` | $u_5^2$ |
| 72 | `K m m (m m) m` | $2^{2^{32}}$ |
| 72 | `K m (m m) m m` | $2^{2^{256}}$ |
| 72, 72, 75 | `K (m m) m m m`, `K m m m m m`, `H m m m m` | $u_6$ |
| 72 | `K m m m (m m)` | $b(4)=u_6^2$ |
| 73 | `K m m m m` | $3^{3^{3^{27}}}$ |
| 72 | `m (K m m m) m` | $b^{[2]}(2)$ |
| 72 | `m (K m m) m m` | $(B^{[2]}g_2)(2)=b^{[16]}(2)$ |
| 72, 72 | `m (K m) m m m`, `m K m m m m` | $(B^{[4]}g_2)(2)=Y_1(2)$ |

To verify the first seven rows, $K\,C_g\,C_a\,C_f\,C_y$ has index $y^{f^{a^{g^y}}}$, by reading off successive numeral applications. H at the minimum seed produces a left-associated spine of six twos. The numerical comparisons use $2^{32}>2\cdot65536$, $32<256<65536$ and $3^{27}>65537$. For the next step set $v=3^{27}$. Then

$$
 3^{3^v}<2^{2^{2v+1}}<b(u_5),
$$

since $3<4$ and $2^{u_5}>2v+1$. The last three rows iterate the supplied function, operator and transformation respectively. In the last row, the first spelling supplies $V_0^{[2]}(A_2)$, which at argument two uses four applications of B. For the other spelling,

$$
 M K M M M M\ \to_\beta^*\ K(K M) M M M\
 \to_\beta^*\ M(K M) M M M.
$$

This identity holds with all trailing arguments in place. The strict increases in the last two steps follow from $b(t)>t$ and $Bf\ge Df>f$. The table is restricted to $d=3$ in the stated grammar. The $d=2$ programs and other constructions outside this slice require separate comparisons.

To reproduce the coverage check, run this immediately after the source check above. Each string records a body from the table in order, writing 1 for m and leaving K or H abbreviated. The check compares a multiset of expanded literals. The ordering is proved by the arithmetic above.

~~~python
from collections import Counter
cases = [
    (68, "K1111"), (72, "1(K1111)"), (72, "K11(11)1"), (72, "K1(11)11"),
    (72, "K(11)111"), (72, "K11111"), (75, "H1111"), (72, "K111(11)"),
    (73, "K1111"), (72, "1(K111)1"), (72, "1(K11)11"),
    (72, "1(K1)111"), (72, "1K1111")
]
def literal(bits, body):
    body = body.replace("K", r"(\\\\14321)").replace("H", r"(\\\\144321)")
    return "(\\" + body + ")" + (r"(\\2(2(21)))" if bits == 73 else r"(\\2(21))")
actual = Counter((len(r["blc"]), wiki(parse(r["blc"]))) for r in rows
                 if r["d"] == "3" and int(r["bits"]) <= 75)
assert actual == Counter((n, literal(n, s)) for n, s in cases)
print(sum(actual.values()))
~~~

## A reusable comparison in the program search

The [comparator](../hydra_trade.py) uses the interval just proved. A one-copy height-three program at base n returns $Y_n(n)$. Thus the one-copy start at height three and base four has index $Y_4(4)<W_4\le W_{16}$, while height four and base two already beats $W_{16}$. The [height and base rules](381-one.md) extend the comparison in both directions. The implementation uses these implications even on inputs far too large to evaluate. Cases where the hypotheses fail may return `open`. The interleaving rule is supported by this handwritten argument, separate from the machine-checked one-copy height rule.

~~~sh
python3 hydra_trade.py 1 3 3 2 2 2
python3 hydra_trade.py 2 2 2 1 4 2
python3 -m unittest test_short_hydras
~~~

The first two commands print `left < right`.
