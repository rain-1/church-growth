# 273. A terminating tower whose first wrong answer comes at five

**44-bit row 1963, rank 1381298172.** Its BLC and ordinary syntax are

```
00010101010110100000010101101101110110101010
λm. m m (λa b. b a m a) m m m
```

Juxtaposition associates to the left. Write $C_n=λf x.f^n x$ and use full
normal-order β-normalization without η. A strict numerical answer must be a
literal Church numeral up to renaming. This program normalizes on **every**
Church numeral. Its first nonnumerical answer is at **five**. The all-input
normalization proof is by induction below. The exact first failure uses
a small computer-assisted shape calculation, with no Lean verification.

## An operand that can never be multiplied

Fix $M=C_n$, $G=λa b.b\,a\,M\,a$, $X_0=M$, and $X_{i+1}=G X_i$.
For $n≥2$, the input program reduces to $X_h M M$ where $h=n^n$, because
$C_n C_n$ reduces to $C_{n^n}$. The only instruction for a positive level is

$$
X_i U = U\, X_{i-1}\, M\, X_{i-1}. \tag{1}
$$

Here and below equations between terms are β-equalities. For a positive
integer $p$, let $X_j^{[p]}=λx.X_j^p x$ denote a unary iterate. Define
$t_1=n$ and $t_{r+1}=n^{t_r}$. A **large** count is exactly some $t_r$
with $r≥2$. The shapes of operands are

| index | bare operand | result operand |
|---:|---|---|
| 0 | $M$ | $C_{t_r}$ |
| $j>0$ | $X_j$ | $X_j^{[t_r]}$ |

The height $r≥2$ may differ on every occurrence of a result.
When a result numeral takes a **bare** operand of index $a$, the output
is a result of index $a$. Indeed $C_{t_r}M=C_{t_{r+1}}$, and
$C_{t_r}X_a=X_a^{[t_r]}$ for $a>0$.

This restriction is essential. Giving $C_s$ the operand $X_j^{[p]}$
would introduce $sp$, and the arithmetic of large counts below would fail.
In (1) every operand on the right of an application is bare. Expanding
an iterate introduces applications of bare $X_j$ to intermediate results,
never a numeral applied to a powered positive-level operand. The one
exceptional count is $n$ itself when $U=M$ acts on $X_{i-1}$ with $i>1$.
It is consumed immediately by applying that iterate to $M$.

## Why normalization holds at every height

For every $i≥1$ and either kind of argument $U$ of index $j$, the call
$X_i U$ yields a result of index **strictly below** $\max(i,j)$. Here
we retain the actual tower heights. No congruence claim is needed yet.

Induct on $b=\max(i,j)$ in two stages.

1. For $i=b$ and $j<b$, every operand on the right of (1) has index
   below $b$. A numerical $U$ gives either $U M M$ (a numeral) or a
   finite positive iteration of $X_{i-1}$ on $M$. A positive-index $U$
   starts with one or more applications of $X_j$ to $X_{i-1}$. Each
   use of a positive-level function on a lower-than-$b$ operand has
   maximum index below $b$, so the induction hypothesis applies. Supply
   $M$ if still required, then $X_{i-1}$. A numerical result acts by
   the bare-operand rule. A powered result uses the same induction
   hypothesis a finite positive number of times. Every resulting index
   stays below $b$.
2. For $j=b$ and $1≤i≤b$, the first operation on the right of (1) is
   one or more calls to $X_b$ starting on $X_{i-1}$. Stage 1 applies to
   the first and to each subsequent call, since each output lies below
   $b$. The remaining two operands are below $b$ and are handled as in
   stage 1.

At $b=1$ the first stage only needs numeral arithmetic. This proves the
claim for all finite counts, however large. Every result has a normal
form. In particular $X_j$ for $j>0$ has normal form $λx.x$ followed in
the body by the three operands $X_{j-1},M,X_{j-1}$ in normal form. Its
$p$-fold iterate has the same head variable with this three-operand
block repeated $p$ times. It has only one initial binder, hence cannot
be a Church numeral. This also proves that the last application to $M$
normalizes, regardless of its output index. Normal order finds these
normal forms by standardization.

## Finite counting without ever expanding a tower

For $n=2,3,4,5$ we can forget the exact large counts, leaving one result
state per index and one bare state per index. This requires a check at
**every** use of a large count. Let $F_i(u)$ be the result state for
$X_i U$ in the two-stage order above. To compute a large iterate of
$X_i$ on $u$, follow already proved transitions

$$
u, F_i(u), F_i^2(u), \ldots
$$

until the first repetition. For a tail of length $a$ and period $d$, check
$a≤h$ and $d≤5$ (require $d=1$ at $n=2$). All counts $t_r$ with $r≥2$
are at least $h$. At the three larger inputs they are also congruent
to $h$ modulo 60, which is divisible by every allowed $d$.

* At three, every exponent $t_{r-1}$ is odd and $3$ modulo $4$.
  Thus $3^{t_{r-1}}$ is $0$ modulo $3$, $3$ modulo $4$ and $2$ modulo $5$.
* At four, the exponents are even and at least four. The powers are
  $1$ modulo $3$, $0$ modulo $4$ and $1$ modulo $5$.
* At five, the exponents are odd. The powers are $2$ modulo $3$,
  $1$ modulo $4$ and $0$ modulo $5$.

Consequently any large count selects position $a+((h-a)\bmod d)$
with positions numbered from zero. The transitions are uniform in all
large counts by the same two-stage induction. A repeated state need
not mean a repeated concrete term. It suffices that every representative
makes the same next transition between states.

The checker computes the first two applications $v=U X_{i-1} M$ together.

* If $j=0$ and $i=1$, return result zero for $v$. Otherwise for $j=0$
  iterate $X_{i-1}$ on bare $M$, exactly $n$ times for bare $U$, or by
  the orbit rule for a large numeral.
* If $j>0$, start on bare $X_{i-1}$ and take one $F_j$ step for bare
  $U$, or use the orbit rule for a powered $U$. Supply bare $M$ to
  the resulting state using the numeral rule or another large iteration.

Finally supply bare $X_{i-1}$ to $v$ by the same rule. Every transition
lookup must already exist, and the checker enforces the strict level
drop before entering the new result. If any check fails there is no
certificate. The table has $2h(h+1)$ populated cells. The extra initial
bare state in an orbit is included when measuring its tail.

## Reproduction and first failure

From the repository root, using [operand44.cpp](../operand44.cpp),

```sh
c++ -std=c++17 -O3 operand44.cpp -o /tmp/operand44
/tmp/operand44 00010101010110100000010101101101110110101010
```

The checker constructs the BLC from the displayed syntax and compares it
to the fixed row and the supplied argument. The columns `first` and
`second` give the result indices for $X_h M$ and $X_h M M$. The next
two columns show maxima over all checked large iterations.

```
n h first second tail period orbits
2 4 3 0 2 1 45
3 27 24 0 6 5 2628
4 256 255 0 4 2 221637
5 3125 3122 3116 10 5 36445463
```

For zero, $M M$ reduces to identity. For one, $M M$ reduces to $C_1$.
In either case $(M M)G M$ reduces to $X_1$, and $X_1 M M=M M M M M$
reduces to $M$. Combined with the checked rows this gives the first
failure. At five the answer has the form $X_{3116}^{[t_r]}$, with
$r≥2$. The checker determines neither $r$ nor the later set of
nonnumerical inputs. Its period bounds are local to these four runs.
