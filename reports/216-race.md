# A lead that changes hands at every input

At **41-bit rank 157839678** we found two running records that cross infinitely often. Starting at two, the new program beats the 37-bit champion on **every even input**. The champion retakes the lead on **every odd input**. A third program, the 41-bit transformer, beats both records permanently from input three onward.

```text
S   00010001101000010110110000101110100110110
    λm.(λx.x x) (λa.a m (λb.a b (b a)))

V   0100011001101000000101011011001101010
    (λb.b (b b)) (λt a.a t (a a) a)

R   00010101011000000001010110111011010101010
    λn.n (λh f y.y h f y) n n n
```

V is the [proved winner through 38 bits](84-ceiling38.md). R is [rank 212276627](162-transformers.md), our previous 41-bit benchmark. Its optimality among *all* programs of 41 bits is open.

Apply each source to $C_n=\lambda f x.f^{[n]}x$, starting at zero. Take full β-normal forms without η. All three are strictly numerical. Write s, v and r for the three output indices and $U(n)=\max_{j\le n}s(j)$. The other two indices increase from input two on and already exceed the prefix. Comparing indices is equivalent to comparing unshared BLC sizes $5k+6$. The conclusions are

| Input | S versus R, running records | S versus V, running records |
|---|---|---|
| 0, 1 | Tie | Tie |
| 2 | S wins | S wins |
| Even from 4 | R wins | S wins |
| Odd from 3 | R wins | V wins |

There is a large difference between holding a record for two inputs and alternating winners against another program. Here we can prove both facts exactly.

## The two speeds of one term

Use [the hierarchy of note 167](167-landmarks.md), $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$. Put

$$A(x)=F_\omega(x)=F_x(x),\qquad K(x)=F_{\omega+1}(x)=A^{[x]}(x),\qquad P(x)=x^3.$$

The new results are

| Inputs m | Lower bound on s(m) | Upper bound on s(m) |
|---|---|---|
| [Even from 2](214-even.md) | $K(m+1)$ | $K(m+2)$ |
| [Odd from 3](215-odd.md) | $F_7(m+1)$ | $F_7(m+2)$ |

All inequalities are strict. At every odd $n\ge3$, $K(n)>F_7(n+2)$ since $A(n)>\max(7,n+2)$ and at least one further A call remains. So every odd input from three loses to the preceding even output. Each even input from four beats all earlier even outputs because their intervals are disjoint and ordered. The prefix is $s(0)=0,s(1)=1$.

Consequently, for **every** $n\ge2$,

$$
\boxed{U(n)=s(e),\qquad K(e+1)< U(n)< K(e+2),\qquad e=2\lfloor n/2\rfloor.}
$$

This places the record above K itself and below $K^{[2]}$. The step from raw outputs to records turns the enormous odd-input drops into exact two-input plateaus.

## The 41-bit race, including the exception at two

By [the transformer recurrence](162-transformers.md), freeze n and put

$$
f(y)=y^n,\qquad T_0 g(y)=g^{[n^y]}(y),\qquad
T_{j+1}g(y)=(T_j^{[y]}g)(y).
$$

Then $r(n)=(T_{n-1}f)(n)$ for $n\ge2$. All functions used below are increasing and exceed their argument on $y\ge2$. Replacing $n^y$ by y and f by successor can only decrease the result by monotonicity of iteration. Under this replacement $T_0$ becomes the successor-row operator $D g(y)=g^{[y]}(y)$. The new $T_1$ is $L g(y)=(D^{[y]}g)(y)$, which dominates D and sends successor to A. For $n\ge3$ we have at least the level corresponding to $T_2$, so

$$
r(n)\ \ge\ (L^{[n]}F_0)(n)\ \ge\ (D^{[2]} A)(n)=K^{[n]}(n).
$$

Successive levels only increase the functions by the same monotonicity. Since $K(n)>n+2$, this exceeds $K(n+2)>U(n)$.

At two the recurrence gives $r(2)=(T_0 f)^{[4]}(2)$ with $T_0f(y)=y^{2^{2^y}}$. For $y\ge2$ this is below $F_2^{[3]}(y)$. Indeed $y\le 2^y$ and $F_2^{[2]}(y)>y\,2^{2^y}$. Hence

$$
r(2)<F_2^{[12]}(2)<F_4(2)<F_7(2)<s(2).
$$

Here $F_3(2)=2048$ and $F_4(2)=F_3(2048)$ pays for far more than twelve calls. The last inequality follows from the [local even bound](214-even.md) at height six. Thus two is S's **only** winning input against R.

## Locating the 37-bit champion within a single gap

Use [the feedback family](160-feedback-ladder.md) with an accepted application tree Q of l leaves and numerical clock $q(n)$. V is the two-leaf case $q(n)=n^n$. Put $h=H_{0,Q}$, so

$$v_Q(n)=H_{1,Q}(n)=n^{h^{[n]}(q(n))}.$$

For $y\ge\max(6,l)$, [note 167](167-landmarks.md) gives $A(y)<h(y)< F_{y+5}^{[2]}(y)$. For all $y\ge2$ the lower inequality already follows from the feedback row construction, whose starting function exceeds successor and whose updates dominate D. For $2\le n\le y$ on the upper tail we have

$$
P(n^{h(y)})<F_{y+6}(y)< A(P(y)).
$$

Indeed the two calls of $F_{y+5}$ and two more for the power and cube fit inside y calls. Since P also pads the result before the next iteration, with $z=\max(6,l,q(n))$ we obtain

$$
A^{[n]}(q(n)) < v_Q(n) < A^{[n]}(P(z)).
$$

If the original seed is below z, use monotonicity of h. The power is needed only on the last iteration. For $n\ge\max(6,l)$ we have $q(n)\le F_4(n)$ by the application-tree bound of note 167. Thus $P(z)<A(n+1)$ and

$$ K(n)<v_Q(n)<K(n+1). $$

For V the latter sandwich holds already from two. Indeed $P(\max(6,n^n))<A(n+1)$ also for $2\le n\le5$. At two compare $216<F_3(3)$. From three on $F_2^{[2]}(n+1)>(n^n)^3$ suffices by the formula for $F_2$. In particular the even comparison follows at once, since $v(n)<K(n+1)<s(n)$.

## The odd race needs more precision

At an odd n, both records now lie in the **same gap** between $K(n)$ and $K(n+1)$. The numerical seed of the first call separates them.

Let $m=n-1$ be even. [Note 214](214-even.md) computes $s(m)$ using $m+1=n$ calls of $y_m$ and a final readout. Its local estimate gives

$$
P(D_m(y_m(u)))<A(P(u))\qquad (u\ge6).
$$

Consequently for $m\ge6$,

$$
U(n)=s(m)<A^{[n]}(P(m))<A^{[n]}(n^n)<v(n).
$$

For $n=3,5$ we need the first call separately. At $m=2,4$ the padded first output is below $F_{m(m+1)+5}(6)$, which is below $A(n^n)$ since $n^n>m(m+1)+5$ and $n^n>6$. The actual first output exceeds six. The remaining $n-1$ calls preserve the comparison, paying for the final readout. This proves the claimed alternation without an empirical cutoff.

## A decision procedure for a family

Replace the single occurrence of m in S's inner definition by any application tree $Q(m)$ of m alone. The result on $C_n$ for $n\ge2$ is $C_{s(q(n))}$ by β-conversion. A leaf has index n and an application with indices a,b has index $b^a$. Hence the clock is strictly increasing and has the same parity as n. On input one it gives one. At zero we require the tree to return $C_0$ by the [implication test](42-tree-clocks.md). The prover declines trees giving I there. No statement about those programs follows from this refusal.

For every accepted tree and $n\ge2$ the record is exactly $s(q(e))$. To see why the next odd term cannot escape, a nontrivial accepted tree has at least three leaves, $q(e)\ge16$ and $q(e)\ge l$ for even $e\ge2$. These bounds follow by tree induction using $b^a\ge a+b$ at $a,b\ge2$ and checking the two three-leaf trees. Put $w=q(e)$. The next clock satisfies $q(e+1)\le F_4(w)$, since $e+1\le w$ and w also covers the leaf count. Then $F_7(q(e+1)+2)<F_8(w)<K(w+1)$, using two of the w iterations of $F_7$. This proves the assertion. The single leaf was treated above.

[The comparison procedure](../swapped_growth.py) implements the following rules.

* Two accepted swapped trees compare by their [hereditary powers](42-tree-clocks.md). Distinct even indices give disjoint windows. Equal clocks give the same records.
* Against any accepted level-one feedback tree the original S alternates eventually, with the same signs as against V. The proof uses $q(n)\ge n^n$ on the odd side and the one-gap upper bound on the even side. **Every nontrivial accepted swapped tree wins on both parities** since its even clock is at least $e^e$.
* Every swapped tree beats feedback level zero eventually. Its record exceeds K while $h(n)< F_{n+5}^{[2]}(n)<K(n)$ on the stated tail. Every feedback level from two up wins against every swapped tree. Indeed $q(e)+2<K(n)$ for large n by the clock bound, so the swapped record is below $K^{[2]}(n)$. Two calls of $H_{1,Q}$ already exceed this. Higher feedback levels increase the result.
* All strict [transformer programs](162-transformers.md), including [product clocks](173-quadratic.md), beat these records eventually. Their depth is at least n and their initial function dominates successor. The lower estimate for R applies directly.

For the comparisons with other families $n\ge\max(6,\text{leaf counts})$ suffices unless the sharper statement above applies. The transformer lower estimate needs no threshold on its tree sizes. The code reports signs separately for even and odd records. A sign of zero means equality. An unsupported comparison or an unavailable finite cutoff stays unknown.

## An experiment on the larger family

Each extra leaf adds five BLC bits, since the input variable is under one more binder here. Among all 197 trees with one through seven leaves, 60 pass the zero test. These give programs of 41 through 71 bits. The comparator groups them into **32 distinct record laws**. Fourteen classes have one source each, eleven have two, four have three and three have four. The test sorts the sources, groups adjacent equalities, then checks all 3,600 ordered pairs against the resulting positions. This is a consistency check on one family. It does not enumerate every program at those lengths.

## Reproduce

```sh
python3 swapped_growth.py
python3 swapped_growth.py 00010001101000010110110000101110100110110 0100011001101000000101011011001101010
python3 landmarks.py 00010001101000010110110000101110100110110 --against 1,1
python3 -m unittest test_swapped_growth test_landmarks test_product_clock test_feedback_ladder
```

[The tests](../test_swapped_growth.py) include the original source ranks, the β clocks with a rigid operator, the new finite inequalities, small boundary reductions, tree families, negative controls and comparison dispatch. The inequalities above and the inductions in the two companion notes are mathematical arguments. This work does not provide a Lean verification or a ranking of every strict 41-bit program.
