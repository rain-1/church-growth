# 404. Following the 43 programs that build a numeral at run time

In the [experiment of 397](397-runtime.md), 43 programs without a literal $C_j$ for $j\ge2$ exposed such a numeral during a bounded probe. **Twenty-two normalize below Melo and twenty have no full normal form.** The remaining case is A of [392](392-latent.md). These are the [43 sources and decisions](../results/hits49.tsv) in increasing bit-string order. Row numbers in this report refer to that list alone.

Use full β-normalization without η and count unshared BLC syntax bits. Application associates left, $I x=x$, $Z a b=b$, $\Delta x=x x$, $M=C_2$, $C_n=\lambda f x.f^{[n]}x$. A word spells a composition, outermost letter first. In particular put $B_x=x\circ M=\lambda f.x(\lambda y.f(f y))$. This spelling can implement the action of M without paying for M as a literal subtree.

| Test or argument | Below | No full normal form |
|---|---:|---:|
| Lazy flow with [certificate checking](393-literal.md) | 0 | 7 |
| [Actions](397-runtime.md) after β-reduction | 11 | 0 |
| [Orbit prover](400-orbits.md) | 1 | 0 |
| Exact shared reduction | 8 | 0 |
| Word arguments below | 1 | 6 |
| Five placements in a collision | 0 | 5 |
| B, C and E of [392](392-latent.md), rows 29, 31 and 43 | 1 | 2 |

The largest **shared-reduction readout** here is row 32 with 12,846,124,767,841,741 bits. This comparison excludes the symbolically bounded answers. A large subcomputation gives little information about the final length. For example, row 8 needs a higher reduction budget than row 32 in this evaluator and finishes at only 9,273 bits.

## Row 2. A word with $25\cdot 2^{510}$ letters

The source has an unused outer lambda enclosing $(\lambda x.x x x)F$ where $F x=x I B_x$. Composition powers are written $p^k$. For any positive numeral, $F C_n=C_{2n}$. Also $F I=M$. Thus

$$
 F F F\to^*(F\circ M)^2 F
 \to^*F(M(F(F^2))) .
$$

Since $F^2 I=C_4$, we have $F(F^2)=(F^2\circ M)^4$. Squaring gives $p=(F^2\circ M)^8$. Finally $F p=p I (p\circ M)$. Applying the block $F^2\circ M$ to a numeral changes its index by $n\mapsto 4n^2$. Starting at I the first block gives $C_4$, just as if starting at index one. Eight blocks give $q=4^{255}=2^{510}$. The result is the word $(p\circ M)^q$.

To read back this composition apply the letters from right to left to a fresh variable. Each result is neutral or a lambda with a neutral body where the variable is never an operator, as in [400](400-orbits.md). M composes the input twice and gives such a lambda. F gives a neutral head by applying the input to I and then to $B_x$, itself normalizable by the same passive substitution. No redex can be triggered by an argument substituted into a passive position. For a current node bound $s\ge16$, $(s+10)^4$ suffices for either letter, since each application of a passive body uses at most s copies of its operand. Even $2^{520}$ iterations of this polynomial from 16, followed by two binders and quadratic bit readout, are below $2\uparrow\uparrow 6$. For instance the binary logarithm of the node bound grows by at most a factor of eight per step. This is already small against [Melo](385-melo.md).

## Six failures from the same notation

Rows 3–7 have an unused outer lambda enclosing $\Delta F$. Row 30 is $\Delta F$ directly. Let p be a positive composition power of F in the first three lines of the table. In the last three lines p is any composition word of F and M containing F, including the single letter F.

| Row | $F x$ | Consequence for $F p$ |
|---|---|---|
| 3 | $B_x(x I x)$ | $p(M p)$ |
| 4 | $x I B_x x$ | $p(M p)$ |
| 30 | $B_x(x Z x)$ | $p(M p)$ |
| 5 | $x I x B_x$ | $p^{[n]}B_p$ |
| 6 | $x I(x B_x)$ | $C_n(p B_p)$ |
| 7 | $x(x I B_x)$ | $p((B_p)^n)$ |

For 3 and 4, $F I=I$. For 30, $F Z=F I=I$. Thus $p I=I$ or $p Z=I$ as required in the first three cases. Each F forces its argument, so these rows give the descent of [401](401-powers.md).

For the last three, $F I=M$ and F preserves numerals of index at least two by substitution, using $C_m I=I$ and $B_{C_m}=C_{2m}$. M fixes I and also preserves these numerals. Hence $p I=C_n$ for some $n\ge2$. Each displayed result contains p applied to a word containing F. Strip p down to its rightmost F. The M letters to that F's right merely square the word by composition. This exposes a new subterm F applied to a word containing F. Iteration gives an infinite β-path, which suffices by [relevance](398-lower.md) in these cores. In particular row 6 can hide the witness under a lambda.

## Rows 35–39. Moving the numerical action

All five have the form $\Delta W$ with $W x=x B'_x$ and $B'_x a=x(T_x a)$. Here $T_x a=\lambda b.t$ with t respectively

$$
 (x I)a(a b),\quad (x I)(a(a b)),\quad
 a((x I)a b),\quad a((x I)(a b)),\quad a(a((x I)b)).
$$

These share the collision argument of [392, case D](392-latent.md). We give the extension explicitly. Class zero consists of I and positive numerals. Class one contains W, each $B'_f$ with f of class one, and nonempty compositions of the two classes with at least one class-one factor.

All members take class zero into class zero. In W, a class-zero input x gives $x I=I$, so every placement reduces $T_x a$ to $\lambda b.a(a b)$. This gives $W I=M$ and $W C_n=C_{(2n)^n}$. In $B'_f$, the induction hypothesis gives $f I$ in class zero. When $f I=C_n$, the first and third placements turn $T_f a$ into $a^{n+1}$. The other three give compositions containing two copies of a and one numerical factor. When $f I=I$ we get the double application. Hence $T_f$ preserves class zero and also takes class one to class one. This proves the required induction using closure of class zero under composition.

With at least one additional argument waiting, a class-zero operation applied to p exposes p with at least the same number waiting. A class-one operation adds at least one. W does this directly. In $B'_f p$, f exposes $T_f p$ with at least one more argument. The latter consumes one to expose a composition containing two p's with class-zero factors, which supplies the needed additional argument again. These lower bounds add under composition.

Now suppose $f g$ with a nonempty suffix reaches weak head, for f and g in class one, and take a counterexample of least head length. W yields $g B'_g$. The constructor $B'_h$ yields $h(T_h g)$, another pair. In a composition, strip factors down to its rightmost class-one factor while preserving a waiting argument. Class-zero factors to its right act on g by positive repetition or identity, giving class one again. Each branch has spent a forced contraction, contradicting minimality by [115](115-spine.md). Taking $f=g=W$ and a fresh variable for the suffix rules out full normalization. Applying a normal form to a fresh variable would preserve normalizability.

## Replay and remaining problem

Reproduce the event ledger by [397](397-runtime.md). With the same pinned Lambweh checkout, run

~~~sh
python3 -BO hits49.py ../lambweh > /tmp/hits49.tsv
diff -u results/hits49.tsv /tmp/hits49.tsv
~~~

[The driver](../hits49.py) verifies the absence of literal numerals, checks the generic decisions and matches the handwritten cases to source templates. The finite readouts use 30,000 interned nodes, raised to 300,000 for row 8. The proofs about arbitrary words and classes are handwritten.

Row 14 is `0100010110101000000101110100101110000111100011010`. Its opening $H H H$ with $H a b=a b(a R_a b)$ and $R_a c=a(\lambda z.c)$ synthesizes M through $R_H$. Unlike the five placements above, the constant function can discard a waiting argument. [392](392-latent.md) gives the initial reductions. [405](405-demand.md) derives an exact stack test and a finite lower bound. No verdict is inferred from exhausting the probe. The snapshot and the probe budget both restrict this list, independently of the exhaustive result in [403](403-boundary.md).

> **Follow-up.** [The relay proof](407-relay.md) settles case A by weak-head divergence. See also [the automatic entrance test](408-aha.md) and [its converse](409-converse.md).
