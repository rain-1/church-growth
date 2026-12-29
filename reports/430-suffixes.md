# 430. Nine suffixes inside wrapper 14

**Open.** I get a finite reduction to nine kinds of segment and a normalization proof for four of them. The other five have overlapping delays. The proof for [wrapper 13](429-separator.md) cannot be reflected through this change of order.

~~~text
0100011010000110011000000001111001110011100111010
(λu.u u) (λx.x (x B))
B a b c = a (b (b (b c)))
~~~

Use full β-normalization without η. The program reaches a lambda by [427](427-composition.md). Follow the segment convention of [429](429-separator.md), including the separate operand obligation at every neutral. Write $g(S,T)$ for scanning the segment S on the word T and $g(S)$ for starting on a neutral. Here a box acts by **prepending** its payload and repeating the accumulator,

$$
 F_U(T)=U T^3,\qquad
 g(D(U),T)=F_U(T),\qquad g(B,T)=D(T).
$$

Write powers on words for concatenation and $F^{[i]}$ for function iteration. The abbreviation $\Phi_U(T)=D(F_U^{[3]}(T))$ is useful. Set

$$
 H_j=D^j(N),\quad R=B H_3^3,\quad
 V=B(D^3(R))^3,\quad U=B(D^3(V))^3.
$$

Distinguish two sets of boxes

$$
 L=D(R),\quad X=D^2(R),\qquad A=D(V),\quad Z=D^2(V).
$$

## The exact nine

The launch gives $d(d B^3)^3$, where $d=D(B)$. Its scan gives $B U^3$. Peel the leading B by 429. Each U acts by $\Phi_Z$, giving $\Phi_Z^{[3]}(N)$.

To see what is inside, begin with a single marker for that word. If a marker represents $\Phi_Z(T)$, its action on the current argument Y is $F_Z^{[3]}(T)Y^3$. Regard each T as the next marker. A prefix of boxes before the old marker puts their payloads before that output, with repetitions. Thus one old block gives the new blocks computed by the following rule.

1. Write $F_Z^{[3]}(T)$ as a word. It ends in T.
2. Working back through the old prefix, for each letter $D(C)$ replace the word W by $C W^3$.
3. Split just after each T and retain the distinct prefixes.

The omitted $Y^3$ starts after a complete block. It carries the blocks to the right, which are handled by the same rule. In a scan starting on N, the very last tail contributes only neutrals. So the rule preserves the set of blocks exactly, ignoring multiplicity. On the third pass the new marker is N itself.

In each pass the possible prefixes are all suffixes of a single longest prefix, including the empty one. This follows directly by expanding the three repetitions. The successive longest prefixes are $Z^3$, $A^3 Z^3$ and $V^3 A^3 Z^3$. The [checker](../remaining49.py) also performs this finite calculation. The resulting demands are

| Nonempty segment | Range | Full normalization |
|---|---|---|
| $Z^j$ | $1\le j\le3$ | proved below |
| $A Z^3$ | one case | proved below |
| $A^j Z^3$ | $j=2,3$ | open |
| $V^j A^3 Z^3$ | $1\le j\le3$ | open |

The counts are distinct segment shapes. Many copies have different neutral arguments. The proof must work uniformly in the already normalized arguments.

## A compositional rule for arbitrary repetitions

Call a collection of blocks licensed if arbitrary finite concatenations can be quoted, including after any finite number of additional boxes around whole concatenations. Here is a sufficient rule with an explicit induction. Start with N and add blocks in stages. At a new stage one may add

* a block ending in N whose scan, after that final reset, yields a concatenation of earlier blocks,
* a segment whose action on an arbitrary argument T yields a concatenation of earlier blocks and copies of T.

The second rule allows $D(C)$ whenever C is already a concatenation of licensed blocks. For the first rule a reset stores the incoming argument for separate quotation. All internal resets must likewise have their operand obligations discharged.

To justify the rules, induct on stage. Scan a finite word of available blocks from right to left starting with a neutral. The accumulator after every block consists only of earlier blocks. Each separate quotation therefore succeeds by the induction hypothesis. The final accumulator also quotes by that hypothesis. To box any such concatenation, add another stage. This argument uses a strict distinction between copying T and putting **a new box around T**. Only the former is licensed by the second rule.

For instance the following are licensed terminal blocks for arbitrary nonnegative a, b and c,

$$
 R^a L^b X^c N .
$$

Indeed $R$ acts by $\rho=\Phi_{H_2}$. The suffix $L^b X^c$ on a fresh N gives $F_R^{[b]}(F_L^{[c]}(N))$, a concatenation of $R^i L^j N$ with $i\le b,j\le c$. The surrounding $\rho$ operations use only concatenation and fresh boxes on that output, with the already licensed $H_2$. Repeat the same reasoning for $R^i L^j N$, then for $R^k N$, which reduces to boxes and neutral letters. This proves the claim in finitely many stages. The argument works with more levels $D^j(R)$ in increasing order, by induction on the highest level.

## Four suffixes

Define $Q_k=\Phi_X^{[k]}(N)$ for $0\le k\le 3$. The same marker calculation with X in place of Z reduces $Q_k$ to terminal blocks $R^a L^b X^c N$, which we have just handled. Thus $V^k$ scans to a word that can be quoted. The scans of $A^j$ give copies of $V^k$ separated by neutrals, $k\le j$. Similarly $Z^j$ reduces to demands for $A^i$, $i\le j$. This settles the first three suffixes.

Now scan $A Z^3$. The result $F_V(F_A^{[3]}(N))$ has segments $V A^3$ and $A^i$ for $i\le3$. For the new segment,

$$
 g(V A^3)=\Phi_X(F_V^{[3]}(N)).
$$

Opening that one box and splitting on N gives segments $X^c V^k$, with $c,k\le3$. Their scans give $F_L^{[c]}(Q_k)$.

* For $k=0$ the terminal blocks already suffice.
* For $k\ge1$ this word is a concatenation of $L^i Q_k$. Scan the concatenation. Each such block acts on an accumulator T by $F_R^{[i]}(F_X^{[3]}(Q_{k-1})\,T^3)$. For $k=1$ the result consists of licensed $R^a X^b N$ blocks and copies of T. For $k=2,3$ the scan therefore gives a sequence of $R^a X^b Q_{k-1}$, with possible additional neutral separators.
* Scan that last sequence from the right, now maintaining that the current accumulator T is a concatenation of licensed blocks. The action is
$$
 \rho^{[a]}\left(F_L^{[b]}\left(F_X^{[3]}(Q_{k-2})\,T^3\right)\right).
$$
Before the outer $\rho$ operations the output consists of $L^e X^f Q_{k-2}$ and copies of T. For $k=2$ these new blocks end in N. For $k=3$ each $L^e X^f Q_1$ acts on an arbitrary Y by $F_R^{[e]}(F_L^{[f]}(F_X^{[3]}(N)\,Y^3))$. This is a concatenation of $R^i L^j X^s N$ and copies of Y. Both cases are licensed. The outer $\rho$ operations preserve the accumulator invariant because here T is already licensed. This is a finite right-to-left induction over the actual sequence.

That proves the fourth suffix. The difference between the last two bullets is essential. The last scan can wrap an accumulator known to be licensed. It does not show that the same block can be placed inside an arbitrary box and still be treated as an earlier-stage block.

## What remains

With two A's before the three Z's the marker reduction introduces an additional prefix of R's. Now the delayed block that would have to pass the second licensing rule can wrap its arbitrary continuation in a fresh box. Multiple copies can emerge together before a neutral separates them. The preceding proof gives no rule to accept this. A proposed repetition in the delayed blocks also used a trailing active argument that disappears in the next iteration. I have no proof of divergence or full normalization for wrapper 14.

~~~sh
python3 -BO remaining49.py
~~~

The script verifies the literal source, entrance, nine suffixes and small instances of the basic actions. The four conclusions above are handwritten. The recursive suffix test identifies the cases covered by those rules. There is no claim of an executable checker for those inductions.
