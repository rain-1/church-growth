# 576. How many leaves can a selector survive?

[The 90-bit enumerator](552-fold.md) · [The 75-bit tree](573-vertex.md) · [Finite proof checks](../selector576.py) · [Soundness of the flow test](562-front.md)

Replacing the right branch of the enumerator by self-application saves three bits. It still lets the input select a leaf. Unfortunately any **204 consecutive leaves** in the first quarter, applied left-associatively, diverge. The bound is exact. One window of 203 survives. Two further attempts save bits by making the input itself serve as the seed of the fold. One manufactures an immense power, but a short recurrence absorbs it.

We use ordinary β-conversion without η and the Church input $C_n=λf x.f^{[n]}x$. A weak head for a closed term means a leading abstraction under call-by-name evaluation. An enumerator must return a term β-convertible to any requested closed target on some input, including targets with no weak head.

## The 87-bit change

~~~text
I x = x       S f g x = f x (g x)      K x y = x
L x = x S K   R x = x x
F g t x = g (g t (x S K)) (x x)
U n = n F I n n
000101010110000000010111100101111011001011000000001011110100111010000011001101000101010
~~~

**Theorem.** $U C_n$ has a weak head exactly when $n=0,1,2$. None of these answers is a Church numeral.

Let $x_i$ be the value obtained by reading the $n$-digit binary expansion of $i$ from left to right, using L on zero and R on one, starting with $C_n$. As in [552](552-fold.md), induction on depth gives

$$
U C_n =_β C_n x_0 x_1 ⋯ x_{2^n-1}.
$$

Write $Z=C_0$ and $M=λa b.a b a$. For $n≥7$, $L^2 C_n=_β I$. Indeed $(S^{[j]}K)u v$ gives $a_j$ for $a_0=u$, $a_1=v$, $a_{i+2}=a_i a_{i+1}$. At $u=S,v=K$ the sequence starts $S,K,Z,K Z,I,Z,Z,I,I$ and stays at I. Further L steps cycle through $I,Z,K,S,M,I$. When $n≡4$ modulo 5, $x_0=K$ and $x_1=R Z=I$, so the root becomes

$$
x_{n+2}\ x_{n+3}\ ⋯\ x_{2^n-1}.
$$

The selector works. To check what else the root can do we need to understand *consecutive* leaves, including runs starting at arbitrary offsets.

## Closing the tree under a finite substitution

For $n≥7$ the leaves with initial bits 00 are exactly the depth-$n-2$ descendants of I. Give a letter to each β-class reached from I and group all terms without a weak head together as $⊥$. They need not be β-convertible to one another.

| State | Definition | L | R |
|---|---|---|---|
| I | identity | Z | I |
| Z | $C_0$ | K | I |
| K | $λa b.a$ | S | A |
| S | $λf g x.f x (g x)$ | M | B |
| M | $λa b.a b a$ | I | H |
| A | $K K$ | A | K |
| B | $S S$ | I | C |
| C | $B B$ | I | D |
| D | $C C$ | E | $⊥$ |
| E | $D S K$ | F | $⊥$ |
| F | $E S K$ | Z | G |
| G | $F F$ | I | $⊥$ |
| H | $M M$ | Z | $⊥$ |
| $⊥$ | no weak head | $⊥$ | $⊥$ |

Here F in the table is a state, separate from the fold operator. Every transition between ordinary letters is checked by normalization. The four transitions into $⊥$ use [lazy closure flow](562-front.md) at depth one, saturating with an empty root result. The last row is valid because both children apply the divergent term as operator. Thus replacing each letter by its two children in order gives a substitution $T$ with exactly the right meaning at every depth.

**Window lemma.** Every 204 consecutive symbols of $T^h(I)$, applied left-associatively, have no weak head. Further arguments can be arbitrary.

Here is a finite proof. First collect the 14 child pairs and repeatedly insert the middle pair of $T(a)T(b)$ whenever $ab$ is already known. The fixed point contains 40 pairs. Induction shows that every adjacent pair is covered, since two neighbours are either siblings or straddle adjacent parents. At height at least eight, split the word into aligned blocks of 256 symbols. Every window of length 204 lies in one block or crosses a single boundary. Therefore it suffices to inspect $T^8(ab)$ for those 40 pairs and all offsets from 0 to 255. This also covers a window wholly in the last or only block, since each letter has some right neighbour in the fixed point. At smaller heights there is no such window.

The checker deduplicates to 6,272 windows. It uses one free marker for all $⊥$ occurrences. The first demand for the marker ends the trace, so the proof also works when different occurrences stand for different divergent terms. Of these windows, 6,010 force the atom in a finite head trace. Substituting any corresponding divergent term makes that trace diverge. In the other 262, lazy flow proves that already the first 20 symbols applied left-associatively cannot produce a weak head, even with the atom counted as a successful return. Such a computation can never inspect an atom, so arbitrary replacements preserve its divergence. No timeout counts as a proof.

At $n=14$ the 203 leaves starting at zero-based index 1,941 in $T^{12}(I)$ give a leading abstraction without forcing an atom. This proves sharpness, since a shorter divergent prefix could never be repaired by more arguments.

The checker can **discover the cutoff** from the transition table. Every letter is reachable from I, so every initial child pair actually occurs. Each new pair occurs by expanding an existing occurrence once. Thus a surviving window in this cover is a genuine witness. Search lengths by doubling and then bisection. At length $k$, use blocks of the least power of two at least $k$. A single leading abstraction proves the length insufficient. To prove sufficiency every window needs a divergence proof. If neither condition is met, the search reports an unresolved length. This method applies to other finite tables with the same binary branching, independently of how the root chooses its offset.

## All five residues

For $n≥10$ the first quarter has $2^{n-2}≥n+2+204$ leaves. The indicated initial letters follow from the five-cycle and the table.

| $n$ mod 5 | Prefix | Effect |
|---|---|---|
| 0 | S A Z I | $C_n S A Z I=I$ by the recurrence above on $Z,I$. Continue at index 4. |
| 1 | M B A | $(M^{[5]}B)A$ has no weak head by depth-one flow. Each extra M only appends an argument, since $M y A=y A y$. |
| 2 | I | $C_n I x_1=x_1$. Continue at index 1. |
| 3 | Z | $C_n Z x_1=I$. Continue at index 2. |
| 4 | K I | Continue at index $n+2$ by the selector calculation. |

In every row that continues, the window lemma applies. For $n=9$ the selector already hits a divergent leaf in the first quarter. At $n=5$ the M B A argument applies. The other small cases use $v=L C_n$. At $n=3,4$ the leaves starting with 011 descend from $R(R v)$, and at $n=6,7,8$ the first leaf starting with 01 descends from $L(R v)$. The checker proves the indicated ancestors divergent by flow and verifies that the head computation forces a divergent leaf. For $n=0,1$ the result normalizes to I. At $n=2$ the first leaf is Z, so the result becomes $x_2 x_3=(S^{[4]}K) C_{256}$, using $C_2 C_2=C_4$ and $C_4 C_4=C_{256}$. This reduces to $λv.v^{[257]}(λb.v^{[256]}b)$, which has just one leading binder.

## An 88-bit fold with a power at every leaf

Return to the [90-bit enumerator](552-fold.md), retaining the right action $P x=λa.a x$, and use the input itself in place of its identity seed.

~~~text
G g t x = g (g t (x S K)) (λa.a x)
W n = n G n n n
0001010101100000000101111001011110110010110000000010111101001110100000110000110110101010
~~~

**Theorem.** For $n≥7$, four residues have no weak head. On the fifth, $n≡4$ modulo 5, the result is $P Z$ under exactly $n^{n+1}-2^n+2$ unused binders. Consequently W cannot be an enumerator.

Use the leaf notation above with P in place of R. A depth-zero fold now sends $t,x$ to $C_n t x=t^{[n]}x$. Thus the result is the last of the following accumulators, by induction on depth.

$$
H_{-1}=C_n,\qquad H_i=H_{i-1}^{[n]}x_i,\qquad 0≤i<2^n.
$$

Induction on $j≥1$ gives $C_n^{[j]}x=_β λy.x^{[n^j]}y$. In particular $H_1=x_0^{[r]}x_1$ with $r=n^{n+1}$. A divergent accumulator stays divergent, since the next power applies it as operator.

* **K.** $H_1=K^{[r]}(P Z)$. As long as an unused binder remains, each subsequent leaf removes exactly one, independent of the inner $n-1$ applications. There are only $2^n-2$ leaves left.
* **I.** $H_1=P M$ and $H_2=(P M)^{[n]}M=M M M ⋯$. The prefix $M M M$ reduces to itself.
* **M.** $H_1=M^{[r]}(P S)$ and $x_2=I$. Applying $H_1$ to I reaches the divergent prefix $(M^{[3]}(P S)) I$ with further arguments. The proof of this prefix uses depth-four flow, saturating in 3,474 events. Moreover $H_1 y$ demands y since repeated steps $M f y=f y f$ reach $(P S)y=y S$. Thus all positive iterates on I diverge.
* **Z.** $H_1=I$, $H_2=U'=λx.x (K x) x$, $x_3=P(P M)$. The second iterate of $U'$ on $x_3$ diverges by depth-one flow. Each further iterate demands the previous result.

### The S residue forgets the exponent

Here $x_1=P K$, $x_2=K$, $x_3=P(P Z)$. Write $Q=S^{[r]}(P K)$ and $B_i=Q^{[i]}K$. Then $H_1=Q$, $H_2=B_n$. The pivotal identity is

$$
B_i y =_β Z \qquad(i≥1,\quad y∈\{P(P Z),Z\}).
$$

Indeed take $a_0=B_{i-1}, a_1=y, a_{k+2}=a_k a_{k+1}$. The S recurrence gives $B_i y=(P K) a_r a_{r+1}=a_r K a_{r+1}$. By induction $a_2$ is either $K y$ or Z. All four initial pairs $(a_1,a_2)$ reach $(I,I)$ by $(a_{11},a_{12})$. For example, writing $Y=P(P Z)$, the longest trajectory starting at $a_1$ is

$$
Y,\ K Y,\ Y,\ Y,\ I,\ P Z,\ P Z,\ I,\ Z,\ Z,\ I,\ I.
$$

This pair is fixed, so the huge exponent is immaterial and $I K I=Z$. Consequently $H_3=Z$. The next few leaves need only a parity calculation. Write $J=λx.x(K x)$ and $E=λa b.a b$, keeping E distinct from I.

| Index | Even n | Odd n |
|---|---|---|
| 4 | I | I |
| 5 | $P J$ | $P J$ |
| 6 | J | J |
| 7 | $P^3 I$ | $P^3 I$ |
| 8 | $P^2 I$ | I |
| 9 | $P I$ | $P E$ |
| 10 | I | E |
| 11 | $P^2 U'$ | $P^2 U'$ |

These are accumulator values. To verify every row, rewind four L steps from S to M and expand the sixteen depth-four descendants. At each row the checker verifies that applying the preceding accumulator to the corresponding leaf twice for the even column, or three times for the odd column, gives the value shown. Applying it twice more fixes that value, proving the row for every relevant n.

Finally $x_{12}=S$ and $P^2 U'$ appends one argument $P U'$ to its input. After three appends $S (P U') (P U') (P U')$ reduces to $(U' U')(U' U')$. The prefix $U' U'$ unfolds to $U'(K U')U'$, which repeats. The divergent accumulator at index 12 settles the last residue.

## An 89-bit right fold

Keep the original continuation $P x=λa.a x$, interchange the order of the fold parameters and replace the identity seed by the input itself.

~~~text
G g x t = g (x S K) (g (λa.a x) t)
V n = n G n n n
00010101011000000001011110010111000000001011110100111010000011001011110000110111010101010
~~~

Use the same leaf notation with P in place of R. Induction on the depth gives a right fold
$$
V C_n =_β x_0^{[n]}(x_1^{[n]}(⋯(x_{2^n-1}^{[n]} C_n)⋯)).
$$

**Theorem.** V cannot enumerate all closed terms. For $n≥7$, $x_0$ is in the left cycle. If it is K, S, M or Z, applying it to any single argument gives a leading lambda. In the remaining case $x_0=I$, rewind three L steps to K. Expanding its first five depth-three descendants gives

$$
I,\ P M,\ M,\ P(P S),\ Z.
$$

The Z at index four discards the entire rest of the right fold and leaves I. All the surviving terms use every bound variable. This property is preserved by β-reduction, since a used binder keeps at least one copy of its argument.

Let $Ω=(λx.x x)(λx.x x)$. Every target $Ω K ⋯ K$ with at least one K has no weak head, contains an unused binder and reduces only to itself. By confluence neither kind of output can equal it. These targets are pairwise inequivalent, so the seven exceptional inputs cannot fill the gap.

## Replay and limits

Run `python3 -B selector576.py --discover` from the repository root. Without `--discover` the script skips the cutoff search. In both modes it checks the lengths, open fold steps, left cycle, state table, complete window cover, sharpness witness, small cases, recurrence and parity table. The inductions are mathematical. These results exclude three specific root selectors. The last proof leaves open what the 89-bit term might achieve on numerical targets.
