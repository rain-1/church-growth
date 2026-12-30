# 480. Starting two steps late wins four cutoffs out of six

The last two contenders in the [32-bit race][278] were

~~~text
R b c = c b
J m   = m (λa.a R m) m
S m   = m (λa.a m R) m
~~~

J builds a new hierarchy from each result. S never scores above zero. Here are two ways to spend four more bits on S.

~~~text
W m = S m m                    000101011000010110110000001101101010
D m = m (λa.a m R) (λf x.x)    000101100001011011000000110110000010
~~~

In W the definition of S is expanded inside the input binder, with its input already substituted. D here denotes the delayed reversal, distinct from the [33-bit reset](278-reset.md).

Apply the closed source to $M=C_n=\lambda f x.f^{[n]}x$ and take the full normal-order β-normal form without η. Only a literal $C_q$ scores, by its index q. A program's record at cutoff N is its greatest score on inputs zero through N or $-1$ if none. **All three programs J, W and D normalize everywhere.** The numerical domains are

| Program | Inputs scoring a numeral |
|---|---|
| J | 0, 3 and every positive multiple of six |
| W | Every positive multiple of six |
| D | 0 and every $6k+2$ with $k\ge1$ |

The order of the records is exact from cutoff six.

| Cutoff | Order |
|---|---|
| $6k,6k+1$ | $W>J>D$ |
| $6k+2,6k+3,6k+4,6k+5$ | $D>W>J$ |

The two new programs choose **the same number of hierarchy-building rounds** at the second set of cutoffs. D even omits the final exponentiation. It wins because it gets to start with a slightly later input.

## One argument that detects every hit

Keep n fixed. Set $X_0=M,\ X_{i+1}=R X_i,\ B=n^n,\ L a=a\,R\,M$. A block at positive height i and weight w denotes the composition power $X_i^{[w]}$ awaiting its operand. Height zero denotes $C_w$. A positive block has one initial lambda followed by a variable with arguments. We use the [reversal identities and return laws][278], in particular $X_i R=X_i$ at positive i and $X_i X_i=C_B$ for positive n.

Let $U_0$ be **any** positive Church numeral $C_a$ or the identity I. Define

$$
U_{t+1}=U_t\,M\,R,\qquad Y_t=U_t\,M .
$$

Then $Y_0=C_p$ with $p=n^a$ or $p=n$, $Y_{t+1}=L Y_t$ and $U_{t+1}=Y_t R$. Thus U reveals the intermediate result just before the last M of the corresponding L step.

**For every $n\ge3$ and every $t\ge1$, $U_t$ normalizes and is numerical exactly when $n\equiv2\pmod6$ and $3\mid t$.**

To prove this, follow the consecutive excursions of Y from a numeral $C_p$. Its first two steps give $X_p$ and the block $(p-1,n)$. The corresponding U values are $C_p R$ and $X_p$. The former has normal form $\lambda x b.b\,u$ for a normalizable u, so its body is headed by the inner variable and has an operand. Neither can be a numeral.

* For odd n every seed p is odd and at least n. After the first two steps Y has positive even height and odd weight. Each later step removes two levels until the next numeral of odd index at least n. Indeed from $(d,w)$ with $d\ge2$ even and w odd at least n, the pre-M value is $X_d^{[w-2]}C_B$. Two calls on an odd numeral preserve odd numericality by induction on the row, using $X_d^{[2]}C_z=X_{d-1}^{[z-1]}C_B$ for $d\ge2$. The remaining odd call therefore leaves positive height $d-1$. Supplying M removes the next level by the same argument. No pre-M value scores.
* For $6\mid n$ every seed is a positive multiple of six. The [three-step return][274] gives a new such numeral. Just before M at the third step there is a positive block of height $p-2$, again a miss.
* For even $3\nmid n$ put $d=p-1$. The third pre-M value is $X_d^{[n-2]}C_B$. Here B is **standard**, meaning at least n and congruent to four modulo twelve. On standard numerals rows of height at least three have return periods 3, 2 and 4 for respective residues 0, 1 and 2 modulo three, and return a standard numeral. The [height-independent proof][278] applies even after p has grown far past B.
  * At $n\equiv1\pmod3$, p is one modulo three, so d is a multiple of three. Two calls remain modulo three, giving a block at height one. Its last M turns it into a standard numeral.
  * At $n\equiv2\pmod3$, p can be either one or two modulo three. Accordingly d uses a three- or two-cycle. The count $n-2$ is divisible by six, so the pre-M state is a standard numeral. The last M yields another one.

In the last case the initial $n^a$ need not be standard. Its residue modulo three suffices, because the inner iteration starts at B regardless of p. After the first triple all seeds are standard. This proves the assertion and normalization of the intermediate values.

## The two seeds

For S take $U_0=M$, hence $Y_0=C_B$. We have $S M=U_n$ and $W M=Y_n$. On odd $n\ge3$ the first Y excursion lasts $(B+3)/2>n$ steps. For even n at least four, Y returns to a numeral every three steps, with no intervening numerical states. Thus W hits just the positive multiples of six, after checking the small inputs below.

For D begin instead at $Z=C_0$. This gives

$$
U_1=R,\qquad U_2=R\,M\,R=X_1,\qquad Y_2=X_1 M=C_B .
$$

This is exactly S's initial observed state, two steps late. For $n\ge3$ the hit test now reads $n\equiv2\pmod6$ and $3\mid(n-2)$. At two there is no further step, and $X_1$ itself misses. At one both S and D give R, while W gives $R C_1$. At two S gives $X_4$ and W gives the positive block $(3,2)$. At zero S and D give zero and W gives I.

## How much does a returning row buy?

Use [Lambweh's scale][275]

$$
G_0(x)=x^2,\qquad G_{i+1}(x)=G_i^{[x]}(2),\qquad \Delta(x)=G_x(x).
$$

The depth at cutoff N is the largest r for which the record is at least $\Delta^{[r]}(N)$. This is a measuring convention. The actual iteration uses reversal rows.

Fix $n\equiv2\pmod6$, $n\ge8$. On a standard numeral of index z let $H_d(z)$ be the index after a full return at row d. The period is two at row two and at most four thereafter. For every $d\ge2$ and $x\ge2$,

$$
 z\ge6x\quad\Longrightarrow\quad H_d(z)\ge6G_{d-1}(x).
$$

At row two the exact answer is $e^{[z-1]}(B)$ with $e(y)=n^y$. It dominates x squarings starting at two and one more step for the factor six, since $n^y\ge y^2$ and $n^y\ge6y$ for $n\ge8,\ y\ge2$. For the induction, the first two calls give

$$
X_d^{[2]} C_z=X_{d-1}^{[z-1]}C_B .
$$

There are at least x whole lower periods since $z-1\ge4x$. Begin at $B\ge6\cdot2$. Each complete lower period preserves the factor six and applies at least one $G_{d-2}$ to the scaled argument. After x periods the weight is at least $6G_{d-1}(x)$. All residual calls, including any needed to complete the higher period, preserve or increase weight by [the block lemma][278]. The final result is again a standard numeral. This counting argument works without knowing **which** of the short periods each intervening row uses.

## Exact depth and the changing lead

For W at $n=6k$ the initial index is B and there are $2k$ complete triples. For D at $n=6k+2$ the initial index is also $n^n$ at its own n. Again there are $2k$ triples, the last ending just before M. For each triple with starting index p and resulting index q we have

$$
\Delta(p-3)+3<q<\Delta(p).
$$

For W this is the [multiple-of-six bound][276]. For D, $p\ge B$ is standard and $p-1$ is a multiple of three. The pre-M index is exactly

$$
v=H_{p-1}^{[(n-2)/3]}(B).
$$

The row estimate gives $v\ge6G_{p-2}(2)$, strictly above $\Delta(p-3)+3$ since $G_{p-3}(2)\ge p+1$ and $G_{p-2}(2)=G_{p-3}(G_{p-3}(2))$. The full triple would produce $n^v>v$. The upper bound in [note 276][276] applies to **any** seed $p\ge n\ge4$ with a completed three-step return. Thus the same two bounds hold whether we stop at v or $n^v$.

At any cutoff $n\le N\le n+5$ following a hit, the seed satisfies $N<B-3$ and $B<\Delta(n)$. Iterating the lower bound with the three-unit margin, and the upper bound without it, puts the hit strictly between $\Delta^{[2k]}(N)$ and $\Delta^{[2k+1]}(N)$. Earlier hits used fewer triples, so they are smaller by the same upper bound and monotonicity. Consequently

| Record | Exact depth | Range |
|---|---:|---|
| J | $2k-1$ | $6k\le N\le6k+5$ |
| W | $2k$ | $6k\le N\le6k+5$ |
| D | $2k$ | $6k+2\le N\le6k+7$ |

Here $k\ge1$ and the J row is [the 32-bit result][278]. At six and seven D's record is still zero. This proves all strict comparisons between differing depths.

To break the tie put $n=6k$. D starts at $(n+2)^{n+2}$, more than three ahead of W's $n^n$. If $p_D>p_W+3$, the two triple bounds give

$$
q_D>\Delta(p_D-3)+3>\Delta(p_W)+3>q_W+3.
$$

The gap persists through all $2k$ rounds, even on the final shortened round. This proves the stated order at every cutoff from six.

## Other ledger entries

Abbreviate $F_m a=a\,m\,R$. These are the two 34-bit cases from [note 300](300-clocks.md) and six entries from the [later shortlist](../results/partial37/total.csv). All normalize everywhere.

| Bits | Program under $\lambda m$ | BLC | Numerical domain |
|---:|---|---|---|
| 34 | $m\,F_m\,I$ | `0001011000010110110000001101100010` | empty |
| 34 | $m\,(\lambda a b.a\,m\,(R\,b))\,m$ | `0001011000000101110111000011011010` | 0 |
| 35 | $m\,F_m\,(\lambda a.m)$ | `00010110000101101100000011011000110` | empty |
| 36 | $m\,F_m\,(m\,m)$ | `000101100001011011000000110110011010` | empty |
| 36 | $m\,(m\,F_m\,m)$ | `000110010110000101101100000011011010` | empty |
| 36 | $m\,F_m\,Z$ (D) | `000101100001011011000000110110000010` | 0 and $6k+2$ for $k\ge1$ |
| 36 | $m\,F_m\,m\,m$ (W) | `000101011000010110110000001101101010` | $6k$ for $k\ge1$ |
| 37 | $m\,F_m\,K$ with $K x y=x$ | `0001011000010110110000001101100000110` | 1 |

The ordinary seeds I and $M M$ have no hits from three by the theorem with $t=n$. The constant $\lambda a.M$ agrees with I after the first step. K instead gives M after one step, so the test uses $t=n-1$, still never divisible by three at the required residue. Applying M to $S M$ only raises a positive block or a suspended power of R to the nth composition power. Neither can become numerical. In all these cases input two misses by the first two U values, and zero and one are direct substitutions.

For the other 34-bit program use $V_0=M,\ V_{i+1}b=V_i M(R b)$. Then $P_i=V_i M$ starts at $C_B$ for positive n and $P_{i+1}=P_i X_1$. It alternates between numerals and height-one blocks, because $X_1^{[w]} X_1$ reaches $C_B$ in one step and each remaining call exponentiates. For odd n the final result is $\lambda b x.x\,b\cdots b$ with at least one operand. For positive even n it is $\lambda b.X_1^{[w]}(R b)$ for $w\ge2$. The first two calls give $b^{[n]}M$, then $w-2$ M operands are appended. This is a one-binder normal form after normalization. At zero the result is $C_0$.

All six later entries previously had the wider bound of [note 302](302-census.md). Each is now below $L=F_{\omega\cdot2}$ eventually. Indeed $\Delta(x)\le F_\omega^{[2]}(x)$ on a tail by [the scale comparison][275]. The upper depth bound needs at most $2\lfloor N/6\rfloor+1$ calls, so even twice that count is eventually below N. Thus $F_{\omega+1}(N)=F_\omega^{[N]}(N)$ already suffices. These are pairwise comparisons and bounds, with no claim of a global 36-bit champion.

## Replay and limits

The following checks the BLC sources and the boundary normal forms on inputs zero through two, using the existing [normalizer](../tick_census.py). It converts the parser's zero-based indices to the evaluator's one-based indices. A large numerical output is never needed for the unbounded proof.

~~~python
from blocks_bound import named
from blc import encode
from tick_census import normalize

def lift(t):
    return t + 1 if type(t) == int else tuple(map(lift, t))

def church(n):
    x = 1
    for _ in range(n):
        x = (2, x)
    return ((x,),)

def index(t):
    if type(t) != tuple or len(t) != 1 or type(t[0]) != tuple or len(t[0]) != 1:
        return None
    t, k = t[0][0], 0
    while type(t) == tuple and len(t) == 2 and t[0] == 2:
        t, k = t[1], k + 1
    return k if t == 1 else None

f = r"(\a.a m (\b\c.c b))"
src = [r"\m.m "+f+" "+seed for seed in ('m', 'I', r'(\a.m)', '(m m)', 'K', 'Z')]
src.extend((r"\m.m "+f+" m m", r"\m.m (m "+f+" m)", r"\m.m (\a\b.a m (\c.c b)) m"))
for i, s in enumerate(src):
    t = named(s)
    got = [index(normalize((lift(t), church(n)), fuel=200000)) for n in range(3)]
    assert got == [0 if i in (0, 5, 8) else None, 1 if i == 4 else None, None]
    print(encode(t), got)
~~~

The [Lean proof][lean] checks J and S. The extensions, growth estimate and comparisons here are mathematical proofs.

[274]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/274-tiny.md
[275]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/275-hierarchy.md
[276]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/276-reversal.md
[278]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/278-champion.md
[lean]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/formal/period/Domains.lean
