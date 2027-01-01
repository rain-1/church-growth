# 663. The difference between two placements of a binder's last use

[Checker](../seed663.py) · [Tests](../test_seed663.py) · [Sources](../results/size652/race32.csv) · [29-bit benchmark I](653-exchange.md)

Give each closed program the input $M=C_n=\lambda f z.f^{[n]}z$.
Count the unshared BLC bits of its full β-normal form under normal order,
including under binders, without η. Work pointwise on a positive tail.
Rows here count only 30-bit programs in file order, starting at one.

Of rows 35–58, set aside the three earlier exclusions 52, 55, 56.
The remaining 21 split into four more exclusions, sixteen primitive
recursive size bounds and one diagonal. Here is the closest race.

| Row | Program | Eventual result |
|---|---|---|
| 44 | $\lambda m.m\,(\lambda a b.b\,((a\,a)\,b))\,m$ | No full normal form |
| 47 | $\lambda m.m\,(\lambda a b.b\,(a\,a)\,b)\,m$ | $F_\omega(2n-1)<s(n)<F_\omega(2n)$ |

Both outcomes generalize when we replace $a\,a$ by **any fixed nontrivial
application tree** $T(a)$ with leaves a. In the second case the general
upper bound is $F_\omega(2n+1)$, still below I. Use $F_0(x)=x+1$,
$F_{j+1}(x)=F_j^{[x]}(x)$ and $F_\omega(x)=F_x(x)$.

## The common calculation

Write $X_0=M$, $W_i=T(X_i)$. The next $X_{i+1}$ either maps b to
$b\,(W_i\,b)$ or to $b\,W_i\,b$. We need $X_n$.
In either case $W_0=C_{p_0}$ with $p_0\ge n^n$ by combining numeral
indices $x,y\mapsto y^x$.

**Row 44.** Use the unwrapped [persistence rules](20-persistence.md).
Each $X_i$ at $i\ge1$ has class P. Indeed, assuming b has P, $W_0\,b$
has P by the numeral rule, giving a P-P collision and hence D for
the body. Now any nontrivial tree on P leaves has D by the same
collision and weakening D to P. Thus $W_i$ has D and $W_i\,b$ has D
for *any* b, sufficient to repeat the P proof. For a fresh variable b
the head of $b\,(W_i\,b)$ is inert. Its operand has D, excluding a
full normal form for every $n\ge2$ even though a leading lambda appears.

**Row 47.** Put $B_u=\lambda b.b\,u\,b$. Here each $X_i$ for $i>0$
is a single $B_{W_{i-1}}$. Consequently $W_i$ is a power of this
same base of count $p_i$, by the [right-rank proof](19-ranks.md).
Indeed a rank a acting on rank b keeps the right base at rank b.
A call of one generator unfolds as $(Y\,W_{a-1})\,Y$ with both
applications at rank sum $a+b-1$. Numerals exponentiate each other
or scale the count of a positive power. Neutral arguments stay neutral
at positive ranks, proving normalization of the powers themselves.

Use the action $A_{a,b}(y)$ of [653](653-exchange.md) with $p_0$
in place of n in the seed. It gives the new count after a single
generator of rank a acts on rank b with count y. For this tree the
only changed recurrence is the choice of counts. Evaluate T on ones
combining x and y by $A_{i,i}^{[x]}(y)$ to get $p_i$.
In particular for the pair $p_i=A_{i,i}(1)$, giving
$p_1=(n^n)^{(n^n)^{n^n}}$. Even at $n=2$ this count is $2^{512}$.
With $S_i=|\mathrm{NF}(W_i)|$, duplication on a neutral gives

$$
 S_0=5p_0+6,\qquad
 S_i=(S_{i-1}+6)2^{p_i}-S_{i-1}-2,\qquad
 s(n)=S_{n-1}+10.
$$

The last step is essential. The answer uses the previous tree **once**.

### Why the pair falls one diagonal interval short of even reaching input 2n

Use $g_0(x)=x^n$, $g_{j+1}(x)=g_j^{[x]}(x)$.
For $x\ge n\ge24$ we use $g_j(x)\ge F_{j+1}(x)$ and
$g_j(x)\le F_{j+1}^{[6]}(x)$ for $j\ge1$ from 653.
The action estimates there still apply. More explicitly,

* $A_{a,0}(x)\ge g_a(x)$ for $x\ge n$ since the new seed is larger.
  For $a,b>0$ and $y\ge2x$, $A_{a,b}(y)\ge2g_{a+b}(x)$.
  For $a=1$, the y calls of $A_{b,0}$ from $p_0$ spend x reaching x
  and x simulating $g_{b+1}$. The final multiplier y covers two.
  At larger a the inner loop yields at least y repetitions of
  $A_{a-1,b}$, so x of these suffice by induction.
* For $a,b\le i$, $a>0$, $y\le z$ and
  $z\ge\max(n,p_0,\ldots,p_{i-1})$, one has
  $A_{a,b}(y)\le g_{a+b}^{[4]}(z)$ on the admissible counts.
  The changed base case is $y^{p_0^y}\le z^{z^z}\le g_1^{[2]}(z)$.
  The rest of the rank-sum induction is unchanged. Each inner or
  outer loop at rank sum r needs at most $4z^2$ calls of $g_{r-1}$
  from its current budget z, covered by two $g_r$ calls. Restart
  the budget after the inner loop.

In the pair case every $p_i$ for $i>0$ is at least
$A_{1,i}(1)=A_{i,0}(p_0)>4n+2$, by taking just one outer action
at each descent. For $i\ge2$,

$$
 p_i=A_{i-1,i}^{[A_{i,i-1}(p_{i-1})]}(1).
$$

The number of outer calls exceeds $4n+2$. Spend the first to reach
at least $2(2n-1)$ by the preceding descent, then $2n-1$ more
to reach $2g_{2i}(2n-1)$. At $i=n-1$ this proves the lower bound.
A larger T also suffices since the final combination has positive
counts and all actions increase their counts and are monotone.

For the pair $S_i\le g_{2i}^{[6]}(n)$ for $i\ge1$. Indeed the previous
sizes and counts fit in $z=g_{2i}(n)$, initially since
$S_0=5n^n+6$, thereafter by absorption of six calls of a lower row.
The action costs four calls from z. The last call covers the size
formula since $(u+6)2^u<g_{2i}(u)$ for such u. Allow one further
call for ten extra bits. Hence eventually
$s(n)\le F_{2n-1}^{[42]}(n)<F_\omega(2n)$.

For fixed T with k leaves, $S_0\le g_2(n)$ eventually since each
numeral application costs at most one $g_1$ call on a common bound.
At positive i start with $z=g_{2i+1}(n)$ covering all previous sizes
and counts. Each of the $k-1$ combinations uses at most $4z$ calls of
$g_{2i}$ on its current budget z. Update z by two $g_{2i+1}$ calls.
One additional call covers $S_i$ just as above. Thus
$S_i\le g_{2i+1}^{[2k]}(n)$, establishing the budget induction for
$n>2k$. At $i=n-1$, one more call and conversion to F gives
$s(n)<F_\omega(2n+1)$ eventually, also valid for the trivial tree.

## The other nineteen programs

Write $K a b=a$, $R a b=b a$, $J a=a a$, and $K^d u$ for d unused
outer binders. The checker allows any fixed application tree of M as
iteration clock in these cases. Nested clocks multiply their counts.
Hence the number q of updates is primitive recursive (PR) and at
least n. The following calculations use β conversion with no η.
PR bounds on normal-form nodes suffice since closed BLC cost is at
most quadratic in nodes.

**35, 36, 37.** Let $D_d a=a(K^d a)$ and $U=C_r D_d$, with r
another growing clock. Begin with U or a fixed number of unused
binders around it. Each $D_d$ peels a binder. When $r>d$, demanding
$D_d U$ at the head gives $U(K^d U)$ and then $D_d^{[r-d]}U$.
The head must again demand $D_d U$ with possibly more pending
arguments. This gives infinite head reduction, including $(d,r)=(2,n)$
and $(1,n)$ in 35 and 36. For 37 start at $K H$, $H b c=b b$.
One J gives H, the next gives $H H\to\lambda c.H H$ without a
normal form. Further J steps give $H H$ again up to conversion.

**38–43, 48, 58.** These are small transitions with explicit bounds.

| Row | Operation | Reduction |
|---|---|---|
| 38 | Supply q copies of M to $\lambda a.a K$ | First $M K$, then $K^n M$, peel n copies, then iterate numeral exponentiation |
| 39 | Supply q copies of K to $\lambda a.a M$ | $K M$, M, $M K$, $K^n K$, peel to K and alternate K with $K K$ |
| 40 | $(R^{[q]} M)K$ | $K(R^{[q-1]} M)$ |
| 41 | Supply q copies of R to $K M$ | M, $M R$, $R^{[n]}R$, then fixed since $(R u)R=R u$ |
| 42 | Supply $q=n^2$ copies of K to $K M$ | As 39 starting one state later |
| 43 | $X_0=M$, $X_{i+1}=R(X_i K)$ | $X_i K=K^i(M K)$ |
| 48 | $X_0=M$, $X_{i+1}b=X_i K b$ | Supply K repeatedly as in 39 starting at M. Each state already reduces to a lambda |
| 58 | $(R^{[q]} K)M$ | $M(R^{[q-1]} K)$, a power of an affine term |

Each reversal adds constant size to a closed normal form. In 58
the n copies of the affine term act on a fresh variable, with every
contraction decreasing node count. All listed transitions have PR
size bounds even with general clocks.

**45, 46, 57.** Allow $X_0=M$ and $X_{i+1}b=X_i E(b)\,Z_1\cdots Z_r$
for any b-tree E and a nonempty list of $Z_j$ chosen from K and
$X_i$. On a fresh variable, unfold i times. The head becomes
$M(E^{[i]}b)$ applied to a nonempty list of previously normalizable
arguments. The first operand starts a chain of n applications of a
neutral term. All remaining arguments append to that neutral head.
The tree $E^{[i]}b$ grows at most exponentially in i, and the list
has length $ri$ with each entry bounded by the previous maximum.
This is PR by ordinary recursion on i.

**49–51.** Start at M and supply q copies of f.

* In 49, $f b=K(b M)$ and $f(f b)=f b$. From any positive numeral,
  two applications give $f f$, then $f M$, then $M M$, a new numeral.
  The one-application state is the power of f, equal by reduction to f.
* In 50, $f b=K(M b)$ and $M(K u)=K u$. From $M f$ one application
  gives $K^n(M f)$, then n applications return to $M f$.
* In 51, $f b=b(b M)$ and $f C_t=C_{n^{t^2}}$. Two applications
  to a numeral $C_t$ give $f^{[t]}f$, already numerical since
  $f f=f(f M)$. This is a fixed PR update by iteration of exponentiation.
  The intermediate power of f normalizes on a fresh neutral by repeated
  duplication, still PR.

**53.** $X_0=M$, $X_{i+1}u=(b\mapsto K(X_i b))^{[n]}u$.
Then $X_i u=K^{d_i}(M u)$, where $d_0=0$ and $d_{i+1}=n(d_i+1)$,
since M preserves an unused binder. Consequently the exact size is
$5n+6+(n+2)d_q$. Each new binder shifts n references to u.

**54.** $X_0=M$, $X_{i+1}u=(b\mapsto X_i(J b))^{[n]}u$.
Expand each $X_i$ into a word of M and J of length
$\ell_0=1$, $\ell_{i+1}=n(\ell_i+1)$. The word always applies J
before any subsequent M (including across copies, since each copy
begins with J in evaluation order). J on a neutral stays neutral.
M on a neutral A gives a power $P=\lambda z.A^{[n]}z$.
Crucially $J P=A^{[n]}P$ is neutral again. This bounds each word
step by a fixed polynomial in n and current nodes. Even though the
output at three has 76,087,271,402,133,343,644,324,660 bits, the
overall bound is PR.

## Replay

Run `python3 -m unittest test_seed663` at the repository root.
The tests check coverage, restrictions on the new schemas and several
literal β-normalizations. These finite checks complement the arguments
above. No formal verification or claim about unrelated sources is implied.
