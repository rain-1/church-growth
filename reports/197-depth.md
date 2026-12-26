# Iterating a map that preserves every depth

Two 41-bit ranks are strictly numerical on every Church input. Write $D a=a\,a$, $R x y=y\,x$ and $M=C_n$. Use full β-normalization without η. In each row the program is $D F$.

| Rank | BLC | $F a b$ |
|---|---|---|
| 221828519 | `01000110100000010111001011011000011011010` | $a\,(b\,a\,(R b))\,b$ |
| 221830900 | `01000110100000010101101100111000011011010` | $b\,a\,(a\,(R b))\,b$ |

The key is to iterate a function without assigning it a fixed finite depth. Instead we show that it preserves every depth bound on its argument.

## Reversal blocks

Depth zero consists of literal positive Church numerals. A block of depth $d+1$ is a positive composition power of $R v$ for $v$ of depth $d$. Take β-conversion throughout. Application of two blocks stays within the maximum of the two depths, with strict decrease whenever the left depth is positive.

Indeed, positive numerals applied to numerals perform exponentiation, and on higher blocks multiply the power. For the other cases induct on the maximum $H>0$. First a block of depth $H$ acting on a lower block appends one or more copies of a lower block. These operations stay below $H$ by induction. Now for any positive depth on the left and a depth $H$ argument, the first append acts with a top operator on a lower block, just proved to stay below $H$. Subsequent appends stay lower.

Call $J$ admissible if it sends blocks of depth at most $h$ to blocks of depth at most $h$ for **every** $h$. In particular $R M$ is admissible for $n>0$ since it appends a numeral. For $b$ of depth $h$, $b J$ has two useful interpretations.

- If $h=0$, then $b J$ iterates $J$, so it too is admissible.
- Otherwise $b J$ is $J v$ with further copies of $v$ appended, for some $v$ of depth $h-1$. It is a block of depth at most $h-1$.

## A syntactic test for builders

For $F=\lambda a b.E$ substitute an arbitrary admissible $J$ for $a$, and a block of depth $h$ for $b$. Mark 0 promises depth at most $h$ and mark 1 promises depth at most $h+1$.

- Give $b$ mark 0 and $R b$ mark 1.
- Both $a\,t$ and $(b\,a)\,t$ inherit the mark of $t$, by admissibility and the two cases above.
- An ordinary application of two marked expressions inherits the mark of the right child. In the only delicate case the left block has depth $h+1$ and the right has depth at most $h$. The strict decrease proves the result.

Require mark 0 at the root. This proves $F J$ is again admissible. Both rows of the table pass.

## Two ways of using the result

Let $V=M F (R M)=F^{[n]}(R M)$. In the first row

$$F F M=F V M=V (M V (R M)) M=V^{[n+1]}(R M)\,M.$$

For $n>0$, $V$ is admissible. Here $R M$ also serves as a block of depth one. The repeated action of $V$ leaves a block of depth at most one, so applying to $M$ gives depth zero.

In the second row

$$F F M=M F (F(R M))\,M=F^{[n+1]}(R M)\,M.$$

Here the operator preceding the last $M$ is admissible and sends $M$ straight to depth zero. For $Z=C_0$, both original programs reduce on zero to $(R Z)(R Z)Z=Z$.

[The prover](../finish41.py) additionally accepts $\lambda m.Q F(R m)m$ and $\lambda m.P (Q F(R m))(R m)m$, where $P,Q$ are application trees of $m$ alone. On positive inputs those trees give positive numerals by exponentiation. In these generalizations the zero case is checked separately by reading a literal numeral. An unmarked expression or a failed zero check leaves the method inconclusive. Replay `python3 -m unittest -v test_finish41`. No output index estimates are needed for numericality.
