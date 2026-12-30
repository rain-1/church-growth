# 573. A 75-bit tree can hide any program under a normalizing root

[Source and address compiler](../vertex573.py) · [The 77-bit tree](570-tree.md) · [Complete enumeration at 90 bits](552-fold.md)

Use untyped β conversion, without η. Write $N=C_n=\lambda f x.f^{[n]}x$, $Z=C_0$, and $E(t)=K\,t$. Charge the source only. The new program V uses the same step as the [77-bit program U](570-tree.md).

~~~text
K = λa b.a
S = λf g z.f z (g z)
G = λg x.g (x S K) (g (λa.a x))

V = λn.n G n n
000101011000000101110010110000000010111101001110100000110011100001101101010
~~~

**Theorem.** For every closed lambda term P, including one with no weak head, there is an effectively computed n for which all four claims hold.

1. In V's expanded application tree, vertex n on input n is β-convertible to P.
2. In U's tree the **same vertex at the same input** is β-convertible to P.
3. V itself has a full normal form of exactly $8n+6$ BLC bits.
4. U exposes infinitely many leading lambdas and has no full normal form.

The vertex numbering is fixed, with root 1 and children $2i,2i+1$. The source supplies all the parentheses. Reading an internal vertex is an **external observation** of a specified expansion, which can inspect a subtree ordinary normal order erases. Neither the observation nor this theorem gives a 75-bit enumerator returning P at the root.

## Replacing I at every leaf

Unroll the n steps before evaluating the application tree. From a seed x the new height-zero tree is $V_0(x)=N\,x$. The step gives
$$
V_{h+1}(x)=V_h(x\,S\,K)\,V_h(\lambda a.a\,x).
$$
Start with $V_n(N)$. The older tree starts at $U_0(x)=x$ and follows the same recurrence. Eliminating the literal identity saves two bits.

At any residual height $h\ge1$ a seed $E^{[3h]}P$ suffices for **both** trees. At the leftmost leaf, h pairs of S and K have consumed $2h$ erasers. Now the new version has $N\,(E^{[h]}P)$ where the old one had $E^{[h]}P$. Both will face h right siblings. On the first sibling Y the new leaf gives
$$
N\,(E^{[h]}P)\,Y=_\beta E^{[h-1]}P
$$
because the last of the n iterations discards everything that came before it. This uses $n>0$. Each remaining sibling consumes one eraser. None has to terminate.

## Routing both trees to the same vertex

Use the [self-description compiler](570-tree.md#making-the-numeral-equal-its-own-vertex-number) with a different spelling of each instruction. In the following path, zero means $x\mapsto x\,S\,K$ and one means $x\mapsto\lambda a.a\,x$. The first binary digit 1 of the heap index is **outside** the path.

| Instruction | Path | Action |
|---|---|---|
| Header | 1111010100 | Reset to I |
| A | 111100110111101100110111011000011101100 | $\lambda a b.x\,(a\,b)$ |
| K | 110111100111011001101110110000 | $x\,K$ |
| S | 111110001100 | $x\,S$ |

The header prepends one digit to the old reset. Each other word inserts the open identity 11100 from [552](552-fold.md). The binary value of 1 followed by the header is 4 modulo five. For each instruction word w the integer $4\cdot 2^{|w|}+[w]_2$ is also 4 modulo five. Thus all compiled n are 4 modulo five.

For clarity, let W be the concatenated instruction words and Q the prefix SK quotation of a string as fold data. Use the path
$$
p=\text{Header}\ \Vert\ W(\texttt{AAA}\ a\ Q(a)\ Q(b)\ b).
$$
The fixed arithmetic term whose SK code is a takes a and b as data, rebuilds those path digits with the new table and computes $n=[1p]_2$ and $h=n-|p|$. It returns $C_{3h}\,K$. The SK tree b for P supplies the final argument, giving $E^{[3h]}P$ at the entrance to the subtree. We always have $h\ge1$. The header resets the starting numeral, and the argument above takes care of both leaf conventions. The code of the arithmetic term is fixed before being passed to itself as a string. No evaluation of P enters the address construction.

The explicit arithmetic term has 21,753 SK nodes. The binary length of n is
$$
40\,138\,961+1944\,\#A(b)+1815\,\#K(b)+1677\,\#S(b).
$$

## The roots disagree

At $n\equiv4\pmod5$ and $n\ge9$, the first two path values before the leaf operation are K and $D(Z)$, where $D(x)=\lambda a.a\,x$. This is the [five-cycle calculation](552-fold.md#the-fold-still-chooses-a-program). Thus the first two leaves in V combine to
$$
N\,K\,(N\,(D(Z)))=_\beta E^{[n]}(N\,(D(Z))).
$$
There are exactly $n-1$ further right subtrees along this spine. Their erasure leaves $E(N\,(D(Z)))$, with full normal form
$$
\lambda u v.v\,\underbrace{Z\,\cdots\, Z}_{n\ \mathrm{arguments}}.
$$
The two binders and v cost six bits. Each Z and its application cost eight. The answer records n in unary even when the internal vertex contains a divergent computation. In U the same residue meets the infinite-lambda case of [the root classification](570-tree.md#what-happens-at-the-root).

## Replay and limits

Run **python3 -B vertex573.py** and **python3 -B -m unittest -v test_choice574**. The first checks the BLC length, open instruction table, residues, erasure and representative root reductions. The second symbolically checks the arithmetic programs against small quotation inputs. With the SK spelling AASKK for I, the address has 40,148,156 digits and SHA-256 `b3774c91d311b16329564760680a2f67fec200a66ff981902ecdbd4aa4886010` (ASCII without newline). The checks never construct that Church numeral.

The theorem concerns this one residue for the new root. Its behavior on other residues is a separate problem. A larger unresolved question is how much source code it costs to make the desired vertex control the actual returned value. The proofs are handwritten with executable checks.
