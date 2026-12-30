# 513. A three-cycle inside a four-cycle

The first open program after [507](507-counter.md) never produces a numeral. Studying it led to [an automatic rule](../repeat513.py) which also identifies two different periodic numerical domains at 41 bits. Here are all four successes. Use $M=C_n=\lambda f x.f^{[n]}x$, full normal-order β normalization without η and literal numeral scores. Every displayed hit scores n. **All four normalize on every input.**

Write $K a b=a$, $I a=a$, $B b c=b\,c\,(K c)$ and $X b c=b\,c\,(c I)$. Let $A_L a=a L$ and $D_L(s)=M A_L s$.

| Bits | Rank | Applied source | Hits below six | Hits at $n\ge6$ |
|---:|---:|---|---|---|
| 38 | 22418547 | $M(D_B(M))$ | none | none |
| 41 | 142676070 | $M(D_B(K M))$ | 1 | none |
| 41 | 210240226 | $D_B(K M)\,M$ | 0, 1, 3 | $2,9\bmod12$ |
| 41 | 211731064 | $D_X(M)\,M$ | 3 | $2,3\bmod6$ |

[All four sources in BLC and ordinary syntax](../results/round507/proofs513.csv). The first is `00011001011000011000000101110100011010`, or $\lambda m.m(m\,(\lambda a.a\,(\lambda b c.b\,c\,(\lambda d.c)))\,m)$.

## The rule

Suppose $L b c=b\,c\,w_1(c)\ldots w_r(c)$, with no free b in the payloads. The payloads may refer to M. Let $[w(c)]_p$ mean p successive copies of the entire list, applied on the right. Then

$$
(C_p L z)\,c = z\,c\,[w(c)]_p.
$$

One application of L contributes the final block, so induction gives the identity. In particular starting with $C_p$ and appending L **three** times gives

$$
 C_p L L L=(L L)[w(L)]_p.
$$

The initial $L L$ matters. There are exactly p further copies of the payload list.

The checker looks for a loop appending L with a seed $K^{[j]}C_p$, $0\le j\le12$. The seed index and outer repeat count can each be any nonempty application tree of M interpreted as a numeral. Both counts are at least n on the positive tail. The first j appends peel off the constants. The next three give the displayed identity.

Keeping M as a free variable, β-normalize the initial pair and repeatedly append the block $w(L)$ until a normal form repeats. From **each** cycle state repeat the search appending L itself. Finite equality certifies an infinite orbit by congruence, including after any substitution for M. The checker allows at most 12 transitions in each search. At $n\ge32$ even the outer loop has at least $32-12-3=17$ steps left. Both cycles have been reached.

When both counts equal n, keep the prefix lengths and the least common multiple of the periods, up to 120. At residue n the inner position is n minus its prefix length modulo its period. In the corresponding outer cycle subtract $j+3$ and its own prefix length from n. Reinsert that result into the original application context. For other clocks or a larger period, keep every pair of cycle states as an overestimate and require a bound on every possible result.

The checker uses [510](510-orbit.md) for numerical and miss judgments. For $C_p V$ it also checks two direct obstructions. If $V x$ has head x, iterating on a fresh variable keeps that head under just one binder. If $V x y=x\,v_1\ldots v_r$ with no x in the arguments, any positive iteration still has just one x at head, so a score can be at most one. For $r>1$ at least two arguments remain on x. For $r=1$ with $v_1$ a lambda, the innermost application at x still has a lambda as argument. Both shapes miss. Other fallback rules accept a constant residual program or require a previous computable-bound proof. A failed search is inconclusive.

## Deriving the first three rows

Put $H=B B=\lambda c.c(K c)(K^{[2]}c)$ and $F=B(K B)=\lambda c d.c(K d)$. The inner orbit appends $K B$. Direct substitution gives

$$
 H\to K^{[2]}B\to K B\to B\to F\to K B.
$$

For example $H(K B)=B(K^{[3]}B)=K^{[2]}B$. The outer orbit appends B. Its arrows are

$$
 B\to H\to K^{[2]}B\to K B\to B,\qquad F\to F.
$$

For $n\ge3$ the inner output at residues $0,1,2$ modulo three is respectively $B,F,K B$. Applying M to any of the five outer states gives a normalizing miss. Constant wrappers persist. Iterating H on a fresh variable yields a neutral term with that variable at head. Iterating B gives $\lambda a c.a\,c\,[K c]_n$ and iterating F gives $\lambda a c.a(K^{[n]}c)$. These prove the first two rows once the three appends have occurred.

For the third row the state acts on M. Only $H M=M(K M)(K^{[2]}M)=M$ scores. Indeed $B M$ has the first variable at head underneath one binder, $F M$ reduces to K, and the two wrappers give B and $K B$. There are $n-4$ outer steps. To land at H from B we need $n-4\equiv1\bmod4$, and from $K B$ we need $n-4\equiv2\bmod4$. Combining with the inner residues gives 9 and 2 modulo twelve.

## Replacing one payload

The fourth row uses $U=X I=\lambda c.c(c I)$ and $H'=X X=\lambda c.c(c I)((c I)I)$. Appending U gives $H'\to I\to U\to I$. Appending X gives $I\to X\to H'\to I$ and $U\to V\to I$ where $V=\lambda c.c(c I)(c I)$. Each arrow follows from the definitions and $U I=I$.

For odd n the inner orbit gives I. For even n it gives U, spending two more outer steps to reach I. The total number of outer steps is $n-3$. Only I among $I,X,H'$ scores on M, since $X M=\lambda c.M c(c I)$ and $H'M=I$. Thus for odd n we need $n-3$ divisible by three, and for even n we need $n-5$ divisible by three.

## Early inputs, limits and replay

At zero the four results in order are I, I, $C_0$, I. At one they are B, $C_1$, $C_1$, $X M$. At two the first two are M acting on $M B B$ and $M B$ respectively. The former acts neutrally on a variable, and the latter is a power of B. The last two are $M B M$ and I. All four miss. At three the second program applies M to the neutral-preserving $M B B$ and the third gives $(B M)[K M]_3=M$. The fourth gives M at three, $V M=I$ at four and $H'M=I$ at five. The orbit arguments cover the remaining entries.

The automatic certificates cover the tail from 32, with `m` for miss and `n` for an input score, listed from residue zero. The proofs above sharpen the thresholds and prove normalization. Run `python3 -B -m unittest test_repeat513` and `python3 -B repeat513.py`. [Tests](../test_repeat513.py) include a two-payload family and the original terms at inputs 0–49. The latter are finite checks only.

The four additional exclusions leave **10,304** candidates from [round 507](507-counter.md). The revised lists are [422 at 38](../results/round507/after513-38.csv), [965 at 39](../results/round507/open39.csv), [2,780 at 40](../results/round507/open40.csv), and [6,137 at 41](../results/round507/after513-41.csv). The five-way comparison is frozen before this follow-up.
