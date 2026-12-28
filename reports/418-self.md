# 418. Two counters, a repeated subterm and a learned table

Three of the [remaining runtime probes](../results/open49.tsv) have no full β-normal form. Rows 234 and 272 return lambdas at weak head. For 290 the result here concerns full normalization only. Use β alone. All bit strings below are closed and 49 bits long.

## Row 234. A race between two counters

~~~text
0100011010000000010101111000000101101101110101110
(λx.x x) H
H a b c = a (J c) c a
J t u v = v u t
~~~

Write $J^i t$ for i wrappers $\lambda u v.v\,u\,(\cdots)$ around t. Here is a whole family. Suppose $H\,a\,b\,c$ takes positive head steps to $a\,(J^d c)\,c\,a$ on fresh variables, for a fixed $d\ge1$. Consider

$$
 H\,(J^i F)\,b\,(J^j G).
$$

It diverges at weak head with any further arguments under either of these hypotheses.

- $F=H$ and $i\le j$.
- $G=H$ and $i\ge j+d$.

Indeed let $X=J^{j+d}G$. We have reached $(J^i F)\,X\,(J^j G)\,(J^i F)$. When $i,j$ are both positive, two J calls decrement **both** counters, leaving X and the last operand in place. If $i\le j$ we reach $F\,X\,(J^{j-i}G)\,(J^i F)$. Otherwise we reach $G\,X\,(J^{i-j-1}F)\,(J^i F)$. The middle operand of the next H call is ignored. The new counters are $(j+d,i)$ with the bases exchanged.

The first hypothesis thus implies the second at the next call, and conversely. Two calls raise both counters by d. Every round has actual forced contractions, which proves divergence. In particular with $d=1$ the smaller counter wins, with ties going to the left.

The original program reaches $\lambda b c.H\,(J c)\,c\,H$. Open the two binders with distinct rigid names. The second hypothesis holds with $i=1,j=0$. The body has no weak head normal form, so the two lambdas cannot be fully normalized.

[The recognizer](../self49.py) discovers the stride by giving the head three fresh names. It checks up to nine head contractions for the equation, with $1\le d\le6$. It inspects the actual first and third operands, peeling only wrappers whose payload is independent of both local binders. It tests lengths and base terms separately.

## Row 272. The identical pair returns under a binder

~~~text
0100011010000110000001010101111000101011001111010
(λx.x x) H
H a = a P_a
P_a b c = a I c b (a c)
I x = x
~~~

Set $S=P_H$, $T=P_S$. The launch reaches $H H$, $H S$, then $S T$. Under the remaining binder, write c for the bound variable. The two identities

$$
 S\,b\,c\to^* b\,c\,b\,(H c),\qquad
 T\,b\,c\to^* c\,I\,(H c)\,b\,(S c)
$$

follow by reducing $H I$ to $P_I$ and then applying the rule of S. Consequently

$$
 S\,T\,c\to^*T\,c\,T\,(H c)
 \to^*T\,I\,(H T)\,c\,\boxed{(S T)}\,(H c).
$$

The boxed subterm is the starting pair. Each return is inside the body of the previous one. Every binder is used, so an infinite β-path suffices by the [non-erasing lemma](398-lower.md). The binder that hides the divergence is also what lets us find the repeated term.

The general test stores earlier whole applications after reaching a relevant expression. A step h contracts the head, p opens an exposed binder with a permanent distinct rigid name, and i contracts literal identity applications throughout the tree. Opening a binder just selects its body. The algorithm tries with and without the identity simplifications. After each move it searches the current expression for a stored application. At least one real contraction separates a stored application from a match because its next move must be h. An identical subterm can repeat the path with fresh local names. Checking relevance before storing applications is essential, since a repeated term in an erased operand alone would prove nothing.

The path on 272 is **hhhhphihhhh**. Its stored application after three moves occurs at path 01 in the final tree. Zero selects the function or lambda body and one selects the argument. In particular the internal contraction $I T\to T$ exposes an exact match.

## Row 290. One more table

~~~text
0100011010000110000111001011100010000101110100010
(λx.x x) (λa.a (λb.a (a I (λc.b c I))))
~~~

[Root synthesis](414-roots.md) gave the following eight rows in order. Entry j of row i is the output label of applying i to j. Indices start at zero.

~~~text
00000000
07735537
07001417
07704447
01734577
07744477
07004467
07777777
~~~

The [checker](../eager49.py) verifies the hypotheses of [410](410-tables.md) and derives zero on the original source. Both operands of an application may supply a zero proof, and lambda labels must cover every positive argument label. This proves full divergence in the relevant fragment. The same table transfers to other bit sizes in [419](419-portfolio.md).

## Replay

~~~sh
python3 -BO self49.py
~~~

For optional rediscovery use `synth49.py --root --max-states 8` on the last string with Z3 installed. The solver can return a different valid table or time out. The stored table and both structural proofs replay without it. The inductive arguments are handwritten.
