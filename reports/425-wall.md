# 425. A rigid variable stops the feedback

**Wrapper 140 normalizes. Its full normal form contains at least $2^{872\,415\,232}$ variable occurrences and has fewer bits than Melo's answer.** Use full β-reduction without η and count unshared BLC bits. Number just the wrapper lines of [the input roster](../results/open49.tsv) from one.

~~~text
0100011010000110011001100000000111100111100111010
(λu.u u) X
X x = x (x (x B))
B a b c = a (a (b c))
~~~

At first the program constructs enormous compositions. The trick is to locate the variables introduced by normalizing under lambdas. They will cut the computation into finite pieces. The [checker](../wall49.py) discovers the relevant word pattern by reducing the launch. The unbounded argument below is handwritten.

## A machine on words

Write words for composition, leftmost letter outermost, and $w^k$ for concatenating k copies. Words have three kinds of letter.

* The letter B stands for the program above.
* $D(w)$ stands for $\lambda b c.w(w(b\,c))$. Write $d=D(B)$.
* N stands for a rigid variable or a neutral with normalized arguments, for example $x\,u\,v$ with x rigid.

A singleton is its letter. Longer words have a fresh final argument, as in $[u\,v]=\lambda z.u(v z)$. In particular a singleton neutral is never silently expanded. To compute a word on an argument word v, work from right to left. At each letter the current word changes as follows.

| Letter | New word |
|---|---|
| B | $D(v)$ |
| $D(w)$ | $w\,w\,v$ by concatenation |
| N | A new neutral with the normal form of v appended |

The first two rules follow by β-reduction, including substitution under the last binder. Concatenation is flattened by contracting the application of each composite word to its own operand. The last rule creates a **separate obligation to normalize v**. Never drop it. The new neutral can be used opaquely before that obligation is solved, since its head is rigid.

To read back a word other than a singleton neutral, open its first lambda on a fresh N, use these rules, and read back the resulting word under the binder. One such operation is a round. This is valid for a singleton B or D as well as a composition because each is syntactically a lambda. A singleton neutral is already finished.

## The exact entrance

Applying X to a word w amounts to starting at B and acting by w three times. Apply this transformation three times starting at B, since the source reduces to $X(X(X B))$. Brackets below only group words. The resulting word and the next two rounds are

$$
\begin{aligned}
 W_0 &= d^{12}\,D(d^{12}\,D(d^{13})),\\
 W_1 &= B^{24}\,d^{12}\,D(d^{13})\,d^{12}\,D(d^{13})\,N,\\
 W_2 &= D^{24}(B^{24}\,d^{26}\,B^{24}\,d^{26}\,N).
\end{aligned}
$$

The superscript on D denotes nested boxes. Already a neutral at the very end distinguishes this pattern from ones whose iterations can interact freely.

## Unbox, separate, unbox again

Consider the whole family

$$
 D^r(V),\qquad V=B^s\,d^t\,B^u\,d^v\,N
$$

for positive $r,s,t,u,v$. Each readback round replaces an outer layer of D by two copies of the inside and keeps a final neutral. Thus r rounds give $V^{2^r}\,N$ with decorated neutrals. This is an induction on the number of layers removed. At an intermediate stage the word is $[D^{r-j}(V)]^{2^j}\,N$ for $1\le j\le r$.

Act on a fresh variable. Each V first encounters its **trailing N**, which saves the entire previous result as an operand of a rigid head and starts again with a neutral. Since d prepends two B's, the result of each V is

$$
 Z=D^s(B^{2t}\,D^u(B^{2v}\,N)).
$$

Consequently we need only understand Z with arbitrary normalized neutral payloads. The copies are processed from right to left, so each uses a neutral whose arguments have already been justified.

Unbox again. Write $M=2^s$. After s rounds on Z we get $[B^{2t}\,D^u(B^{2v}\,N)]^M\,N$. On the next fresh variable this gives $Y_M$, where

$$
 Y_0=N,\qquad
 Y_{i+1}=D^{2t}\left([D^{u-1}(B^{2v}\,N)]^2\,Y_i\right).
$$

For the present program $r=s=u=24$ and $t=v=26$. The path down to $Y_0$ now passes through $52\cdot2^{24}=872\,415\,232$ boxes.

## Why this terminates

Call a word protected if every run of B letters is immediately followed by N **in the same word**, recursively in every box payload. Every $Y_i$ is protected. Ignore the already normalized arguments stored in a neutral when inspecting this property.

In a round on a protected word, the current argument at the start of each B run is neutral. Thus those B's wrap only B-free syntax. They cannot bury another B. Every B which survives in any successor word must have come from inside a D payload. Each such B loses one enclosing D, even if the payload is copied. Its following N stays in place. These statements also hold for the separate obligations created when a neutral consumes the current argument. This follows directly by scanning the letters from right to left. In particular every child is protected.

Therefore the largest number of boxes above a B falls strictly on each branch until no B remains. Once only D and N remain, the maximum box depth itself falls on every round with a box. A word of neutrals finishes in one round, since every operand then is neutral. Each stage has only finitely many children. This proves termination for the whole family.

## Why the answer is so large

Give a neutral the number of variable leaves in its already normalized syntax. Add weights across a word, give B zero and give $D(w)$ twice the weight of w. For any successful readback the final number of variable leaves is at least this weight. To see it, induct on the finite tree of readbacks. During a scan, acting by D adds exactly twice its payload weight. Acting by B doubles the weight of the argument. Acting by a neutral adds its own weight to the number of leaves of the quoted operand, which by induction covers the operand weight. Putting the binder back preserves the number of leaves.

The innermost $Y_0$ contributes at least one leaf. Thus $Y_M$ alone contributes at least $2^{2tM}$. Each earlier round places the result beneath a binder or inside the argument of a rigid neutral. It survives in the final tree. This proves the claimed lower bound.

## A deliberately loose upper bound

Here are details to keep the comparison quantitative. Count one unit per B, D or neutral in a word, including recursively inside D. Treat a normalized neutral payload as a reference. A round on size n produces children of **total** size at most $4n$. The one fresh variable starts the scan. Each D adds twice its payload, each B adds one box, and each N saves the current word as a child and replaces it with one new neutral. Each current word is saved at most once before replacement.

In this example $Y_M$ has fewer than $2^{33}$ units and fewer than $2^{30}$ boxes on any path. Within $2^{30}$ rounds every remaining obligation is B-free. Its size, hence its box depth, is below $2^{2^{32}}$. So every branch finishes within $R=2^{2^{33}}$ rounds. The two preliminary unboxings use only 24 rounds each and there are $2^{24}$ separated copies. Even allowing twice R rounds on a path and counting all side obligations, the sum of all word sizes processed is below $4^{3R}$ by the total-size estimate.

A shared readback builds a fresh variable and a binder per round and at most one neutral application per neutral letter. It may keep the existing pointers to normalized operands when copying a letter. Thus fewer than $G=4^{4R}$ nodes suffice. Binding links point to the variable's owner and are ignored when unfolding the unary and binary tree. Unsharing gives fewer than $2^{G+1}$ nodes, and the bit length is at most the node count times one plus that count. With $A_1=2$ and $A_{j+1}=2^{A_j}$, even $A_{20}$ exceeds this bound. [413](413-bridge.md) shows that Melo exceeds $A_{1010}$.

The exact normal-form size remains unknown. The lower bound concerns actual output, unlike the [large intermediate term](421-cursor.md) built by feedback 148. The guard hypothesis is directional. Moving the rigid variable from the end of a word to its beginning does not justify reusing the proof.

## The nearest open test

[Wrapper 136](../results/wrapper-open49.tsv) has the same launcher X with $B' a b c=b(a(a\,c))$. It reaches a lambda. Just moving b past the two copies of a reverses the order in the second word rule. Now $D'(w)$ applied to v gives $v\,w\,w$. The neutral that protected the right end in this proof can end up at the left end. The present theorem leaves that full-normalization problem open.

~~~sh
python3 -BO wall49.py
~~~

This checks the original BLC, the finite entrance and small instances of the two unboxing laws. [426](426-wrapper.md) records the rest of the wrapper round.
