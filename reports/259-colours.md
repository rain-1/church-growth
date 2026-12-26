# Four colours suffice where exact heights got stuck

Let $M=C_n=\lambda f x.f^{[n]}x$, $K x y=x$, with composition powers in brackets. Define

$$X_0=M,\qquad X_{i+1}b=X_i X_i b X_i.$$

[Rows 108 and 266](../results/strict42-round5.csv) return literal Church numerals on every input, using full β-normalization without η. On $n\ge2$ they ask for $X_{n^n}(K M)$ and $X_n(K M)M$ respectively. Zero and one are checked on the actual sources. The small cases two and three use [the level checker](262-levels.md).

For even n the diagonal $X_i X_i$ varies with i. In some auxiliary calls both heights recede from the top of the tower, at different rates. A table tracking fixed distances from that top can end up needing infinitely many entries. Here the [finite relation prover](../colour42.py) forgets those distances altogether.

## What the machine finds for every even $n\ge4$

Use N for an even numeral of index at least four. A positive block is a single $X_i$ or a long composition power of it, meaning at least four copies and even. Colour positive heights by their residues modulo four, with colour 4 for positive multiples of four. Keep zero separate. Allow $K N$ as another height-zero value.

| Colour of i | $X_i(K N)$ |
|---:|---|
| 1 | N |
| 2 | N |
| 3 | A long block of colour 2 |
| 4 | N |

These are inclusions valid for whole classes. The checker also proves that every long block of colour 2 sends N to N. Thus one additional numerical operand suffices at **every** height. At height $n^n$ the colour is 4, so row 108 needs no extra operand.

## How to synthesize and certify this table

Read a constructor $X_{i+1}b=E(X_i,b,M)$, where E is an application tree. Try 1, 2 and 4 colours. A cell for a single positive operator and a right class holds a **set** of output classes. Start every cell empty. Numerals on the left preserve the right class, converting any single level to a long power. A constant numeral on the left always returns N.

For an operator with a long count, advance the set of possible arguments through the single-copy relation four times. Then take the closure under another two steps at a time. This covers all even counts at least four. At odd inputs the corresponding search starts at five. All numerical arithmetic preserves the chosen count convention.

Substitute each possible child colour into E, treating the seed separately. For each right class evaluate all combinations of intermediate answers and add the resulting classes to the cell for the successor. Repeat until a full pass changes nothing. The verifier requires nonempty cells and checks the following descent conditions on this final pass. Stale power results during search are harmless because every pass starts with an empty power cache and a successful final pass never changes the table.

### Why there is no circular assumption

Induct on the sorted pair of heights, larger first. Prove the single action first. For left height i positive and right height $j<i$, both the child and the operand lie below i. Every internal call is smaller. For $j\ge i$ track bounds on subexpressions.

| Label | Height bound |
|---:|---|
| 0 | Below i |
| 1 | Below j |
| 2 | At most j |

The child starts at 0 and the right operand at 2. A call involving a 2 must pair it with a 0. Otherwise both arguments are below j. In either case the sorted pair is smaller. A numerical operator preserves the right bound. An output of height zero gets label 0. A positive operator reduces the maximum strictly, so label 2 can be lowered to 1 after its action. Two label-0 inputs stay at 0. The output must be below j. This proves strict decrease for each single positive operator.

For powers at a new maximum i, first prove all single calls with smaller right height. Their outputs stay below i, so repetitions are safe. When the right operand has maximal height j at least i, one action drops it below j. Subsequent actions use a smaller maximum or the already proved single calls at i. This staging justifies the set iteration. A fixed point without the descent checks would supply no such proof.

## A sharper odd argument

At odd n a different invariant wins. For all i the diagonal $X_i X_i$ is an odd numeral, and an odd number of applications of $X_i$ to itself also gives an odd numeral. This holds at zero by arithmetic.

Suppose $X_i X_i=C_p$ with p odd. Put $Y=X_{i+1}$. Then $Y b=b^{[p]}X_i$. It sends odd numerals to odd powers of $X_i$, and an odd power $X_i^{[q]}$ to $X_i^{[pq]}X_i$, numerical by induction. Consequently $Y Y=Y^{[p]}X_i$ is numerical, and the remaining even number of actions in any odd power on Y preserves numericality by alternating the two descriptions. Finally $Y(K N)=N$ for any odd numeral N. This covers both suffixes. The odd branch is an explicit lemma matched by the checker.

Run `python3 -m unittest test_round5_42.RoundFive.test_colours`. The method is incomplete. In particular a coarse colour relation can mix several incompatible answers, and a constructor calling the argument on itself can fail the descent check.
