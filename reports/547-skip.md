# 547. Reopen the path after a pair of low positions

[Lean proof](../Church/Skip.lean) · [Ordinary transfer](353-stairs.md) · [Two-link obstruction](540-context.md) · [Stock of copies](543-fourth.md) · [Restart](544-restart.md)

One copied subtree can play two quite different roles. Store the payload in its first copy. In its twin, use the high labels hidden under the two low ones to make the **next marked path**. The supply for this trick is a single leaf. We can repeat it through as many periods as a fan can pay for.

## A physical theorem

Consider $H=\lambda g a b y.y\,g\,g\,a\,b\,y$ and $P=\lambda m.m\,H\,m\,m\,m\,m$. Supply the Church numeral $M=C_n$ separately and use ordinary full β-normalization without η. Write $X_0=M$, $X_{j+1}=H X_j$. A tree $j[t_1,\ldots,t_s]$ denotes $t_s(\cdots(t_1 X_j))$. For a frame $A$ already carrying children, $A[T]$ appends one more. A projection arrow permits [the edits of 342](342-projection.md), under which the resulting calculation gives a lower bound. The arrows below are not claimed to be β-equalities.

Take $n\ge2$, a positive low label $l$, a high mark $p=l+1$, and the spare $S=1$. Fix arbitrary frames with the following root conditions.

| Frame | $D$ | $X$ | $B$ | $Y$ | $F$ | $A$ |
|---|---:|---:|---:|---:|---:|---:|
| Root | $l$ | $\ge l$ | $\ge l$ | $>l$ | $>l$ | $>l$ |

Each frame can contain any earlier siblings. A word of frames acts on a tree by nesting them along the last-child path, leftmost outermost. Thus $YFA(T)=Y[F[A[T]]]$. Exponents on a word or unary frame mean repetition along a path. Inside a list of children we specify sibling multiplicities separately.

Let a positive-rooted tree $W$ project onto the fixed tree

$$
X[B[Y[F[A[p[S],S]]]]].
$$

For $k+1\le n^{n^n}$ define the word

$$
C_k=D\,X\,B\,(Y\,F\,A\,l\,l)^k\,Y\,F\,A\,l^{10k+14}.
$$

**Theorem** ([`Church.Skip.substitute`](../Church/Skip.lean)). For every $r\ge0$,

$$
D[\underbrace{W,\ldots,W}_{2r+1}]
\quad\longrightarrow\quad
C_k^{[r]}(D[W]).
$$

The outer word has length $15k+20$, a multiple of five. With $l=h-4$ at source height $h\ge5$, start $D$ in phase two of [the depth table](540-context.md). The labels of $X,B$ can both be $l$ in phases three and four. The $Y,F,A$ group falls in phases zero, one and two. The initial mark $p$ fits in phase three, with a leaf of label one in phase four. Each generated period preserves this alignment. These are cap checks, not a proof of reachability of arbitrary supplied frames.

For instance $k=2$ produces the path

~~~text
D X B   Y F A l l   Y F A l l   Y F A   l^34
~~~

in each of $r$ substitutions. No mark above $l$ was demanded at phase four. No additional children were required in the starting tree to change $k$ from zero to two.

## How to get through the gap

The [ordinary shift](353-stairs.md#one-round) moves a stored tree one frame deeper by firing a mark two places ahead. Each firing produces two adjacent lower links. To make a second shift past a weak position it matters **what sits immediately under those links**.

Write $T$ for arbitrary payload. Prepare $F[A[p],T,S,S]$ under $Y$. The first two siblings obtained by fanning the last spare can be pruned independently. On one side store the desired part of the frame with a spare. On the other retain the mark inside $A$. Fire that mark. Under $A$ we obtain

$$
l[l[Y[U[S]]]],
$$

where $U$ is whatever we kept from the stored frame. The old transfer reduced the copied $Y$ to a bare $l$. Here we preserve $Y$ and its high root. This is `splitStart`.

A simple use is to propagate the spare up to the outermost low link, then duplicate the whole packet. Trim the second packet to $l[l[p]]$. Firing that $p$ copies $A$ with the first packet inside it. Discard the original first packet. Lower the copied $A$ and $Y$ to bare $l$ while keeping the packet and payload attached. There are now eight $l$ links above $U$ under the original $A$. See `jump`.

The more useful operation duplicates the **inner** low link. Begin with one extra spare so that each duplicate still contains $Y[U[S]]$. Keep the first untouched. If the second can supply $Z[p]$ in place of $Y[U[S]]$, we reach

$$
A\big[l\big[l[Y[U[S]]],\ l[Z[p]]\big]\big].
$$

The mark under $Z$ copies the outer low node with the first duplicate. Its two new links together with the outer low node, the inner low node and the copied $Y$ give five links over $U[S]$. Propagating the spare up those links gives

$$
A\big[l\big[l\big[Z[l^5(U),S,S]\big]\big]\big].
$$

We are on the far side of the gap with a fresh pair of return leaves. This is `bridgeAt`. It includes a testable supply condition on $Z$. The next step meets it repeatedly.

## Regenerating the next three high frames

Set $R_j=A[p,S^{j}]$, where the $j$ spares are siblings. Start one period with

$$
Y[F[R_{j+1},T,S,S,S]].
$$

Spend two spares on the first split, leaving one extra. On the working side retain $F[A[p]]$. On the stored side keep $U=F[R_{j+1},T]$ together with the extra spare. In the second copy of $Y[U[S]]$ we can now do the following.

1. Fan on $U$'s spare. Keep two copies $U$, reducing the last to $p$.
2. In the first copy discard $T$. Fan the final spare of $R_{j+1}$. Keep one $R_j$ and trim the next copy to a mark $p$.

This produces $Z[p]$ for $Z=Y[F[R_j,p]]$, exactly as required by the inner split. The same payload is still present in the first, untouched packet. The lemma `supply` checks these moves.

The resumed frame is $Y[F[R_j,p],l^5(U),S,S]$. Use the mark inside $F$ for one ordinary shift. On the stored side trim $U$ to $l[T]$. The five links, that one additional link and four from the shift make ten. In the last return fan keep three spares, possible because four copies are affordable at every base $n\ge2$. The new state is

$$
Y[F[R_j,l^{10}(T),S,S,S]]
$$

under $YFA\,l\,l$. Thus each period costs one spare in $A$, independently of the size of the stored data. This proves `period`. At zero spares use the mark in $A$ for one last shift, contributing four more low links. Induction gives `iterate`. The original $A[p[S]]$ can make $A[p,S^k]$ by one fan, which proves `generate` with its stated budget.

## Entering and repeating

For one substitution use the last of the $2r+1$ waiting trees as the entry path. Trim the penultimate one to a spare under $D$. Mark the path upwards from $A$ using its extra spare, preserving the child $p[S]$. Fire the mark at the $Y$ position to copy the anchor underneath $X,B$. Its copy contains the remaining stock and one spare. Use that spare to reach $B$ with the stock under two low links. The marks at $F$ and $A$ move it twice more, four links each, ending in $F$ with three spares. At this point the payload consists of ten unary low links over the remaining stock. Apply `generate`. Its $10k+4$ additional links give $10k+14$ in all. This is `enter`. Keep the waiting trees only in the inner copy and discard the final extras. Apply induction there. Each substitution consumes two trees, proving the displayed theorem.

## Scope

[Report 549](549-seventh.md#a-second-use-for-the-same-five-triggers) derives the entry pattern from the very same stock used for the seven-constructor row. The [Lean proof](../Church/Seventh.lean) starts at five triggers.

This is a way to generate a periodic path of arbitrarily many high frames separated by pairs of low nodes as the base grows. The two decrement links survive. The obstruction in 540 concerns *successive complete sweeps over the resulting links*. Here the continuation is reconstructed from a second copy, and the ten new low links per period accumulate around the payload.

The frames $Y,F,A$ recur identically. Individual copies can be pruned differently afterwards, provided the desired data were available in those frames. A full ordinal compiler would need to show that arbitrary edited waiting forests and later reactivations can always recover the required input shape. The result alone gives no new comparison between $P(C_n)$ and the same-input Buchholz diagonal.

~~~sh
lake build Church.Skip
lake env leanchecker Church.Skip
~~~

The Lean proof uses the contextual projection relation `Basic`. The final theorem derives its four-copy rule from $n\ge2$. It needs no empirical assumptions about a sample of runs.
