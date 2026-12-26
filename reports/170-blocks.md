# When the new argument occurs twice

The [word rule](169-words.md) allows one occurrence of the argument along a word's application path. Case 212 at 39 bits puts the incoming argument in two operator positions.

```text
000101100101100000011001011011101101010
M = C_n
X_0 = M
X_(i+1) b = b (b M X_i)
answer = X_n iterated n times on M
```

For the families recognized by [blocks_bound.towers](../blocks_bound.py), **if the program is strictly numerical then its running record is bounded eventually by a fixed row below $\omega^\omega$**. We use full β-normalization without η and the unshared BLC size of the normal form on Church inputs. We need the tail $n\ge2$ only. The proof does not require the final function to have any particular number of binders.

## First handle the top operator, then the top argument

Depth zero consists of I and positive numerals. At a new height i take abstractions $\lambda b.E$ with previously constructed blocks as parameters, including arbitrary positive composition powers of the abstractions at that same height. A constant $K v$ and reversal $R v=\lambda b.b\,v$ can always be built one height above v. In the following test the parameters must be strictly below i.

Mark the argument b with 2. A static expression built entirely from parameters has mark 0. For the other applications use these rules.

* If the right side is marked 2, the left must be static. The result is marked 2.
* If the right side is marked 0 or 1, any of the three left marks is allowed and the result is marked 1.

Require mark 1 at the root, except for the separately admitted constant blocks. An unused binder enclosing a static value and an append of a static value are permitted in the parameters. Insert intermediate heights for these, before the abstraction using them. The numeral parameter M is static.

**Lemma.** For maximum available height d, application stays within d. Any positive-height operator produces a result below d whenever $d>0$.

At zero this is ordinary arithmetic and identity. Assume the assertion through $d-1$. First compute the action of **height d on lower arguments**. Every ingredient in the body is lower, so application there uses only the old evaluator and returns a lower value. This works repeatedly for every copy of a power. We now have all operators through d acting on lower arguments with lower results.

Next compute the action on arguments of height d, in order of increasing operator height i. At zero we repeat the argument or retain it. At positive i, mark 0 denotes something below i, mark 1 something below d, and mark 2 something at most d. In the first application rule the static operator is below i, so we already have its action even on a top argument. In the second the argument is below d, so even a top operator can act by the first part of the proof. The result is below d. Further copies have lower inputs. This finishes both inductions.

Case 212 is now immediate. The inner $b\,M$ has mark 1, then so does $b\,M\,X_i$, then the body itself. The test also accepts $X_i\,b\,(b\,(X_i\,b\,X_i))$. In contrast it rejects $b\,b$. This distinction is essential and recurs in [the divergence example](171-races.md).

## Bounding a numeral without reading an arbitrary block

The proof constructs an evaluator from two nested height loops, finite body evaluation and iteration of positive powers. Static application trees of copies of M supply the counts in `towers`, and a chain of numeral iterators multiplies the counts. Formal blocks carry exact exponents. A new stage with a fixed number of static wrappers and application operations needs only a fixed number of extra heights. These constructions use the data and first-order routine operations of [note 169](169-words.md).

Suppose the answer block of depth d is β-equivalent to a positive numeral $C_k$. Append M repeatedly. At most d such applications reach depth zero because the right argument is always at zero. At each step the numerical index changes from u to $n^u\ge u$. At depth zero we can read the index directly. The identity is distinct from any literal numeral. An original zero output needs only the trivial bound zero. This supplies a fixed-row majorant on all numerical outputs even if literal numericality remains open. Prefix maxima obey the same eventual upper bound since the chosen reference row increases without bound.

## Two self-applications that manufacture clocks

Write $D a=a\,a$. In both cases set $X_0=M$ and $X_{i+1}=F X_i$. The marked-body test applies to F in both cases. We must also put the initial self-application into the block language.

**39.364, `two-clocks`.** $F a b=a\,b\,(b\,(a\,b\,a))$. Then
$$
F\,M\,F=F^{[n]}(F(F^{[n]}M))=X_{2n+1},\qquad
D\,F\,M=X_1(M\,X_{2n+1}).
$$
A numeral on a block produces a power, so the lemma and readout apply.

**40.881, `square-clock`.** $F a b=a\,b\,(a\,(a\,b)\,a)$. Then
$$
F\,M\,F=F^{[n]}((F^{[n]})^{[n]}M)=X_{n^2+n},
\qquad D\,F\,M=X_1(X_2 F).
$$
Expand $X_2 F=(X_1 F)(X_1(X_1 F)X_1)$. Both occurrences of $X_1 F$ have just been computed. Again all remaining applications are block applications. These formulae use the same height argument even though the two internal clocks differ.

## Two other 39-bit towers

**39.258, `right-duplicate`.** Put $S a b=b\,a\,b$, $X_0=M$, $X_{i+1}=S X_i$. The program is $X_n D M$. We use the [right-base lemma](116-right.md). For powers of these blocks, application returns a power of the right base, treating all positive large numerals as one base. The proof decreases the two heights sorted largest first. In $b\,X_i\,b$ the first application returns the lower base $X_i$, allowing the second comparison with b.

D on any such block yields a block of its own base, by applying the lemma to two copies. Conversely $X_i$ on **any positive power of D** returns a power of D. At zero this is numerical iteration. At the next stage $D^{[p]}X_i$ has the base of $X_i$, so it can act on $D^{[p]}$ by the induction hypothesis iterated as necessary. The answer is therefore a power of D acting on M, a numerical result. Both height indices range over a finite square, and each cell is an arithmetic recipe with counted loops over earlier cells.

**39.347, `commuting`.** Put $G c d=d(c\,d)$ and iterate $b\mapsto b\,G$ from M for n steps, then apply three copies of M. With $Y_0=G$, $Y_{i+1}=G Y_i$ we have $Y_i G=Y_{i+1}$, by induction using $Y_{i+1}G=G(Y_iG)$. The first two steps give $G^{[n]}$ and $Y_n$. Thus the remaining answer is $Y_{2n-2} M M M$. Now $Y_{i+1}M=M(Y_i M)$, so $Y_i M$ is a composition power of $G M$ of length $n^i$. On a numeral of index y the map $G M$ gives $(y^n)^y$. One final application to M is exponentiation with base n. This example has a primitive recursive bound.

## Replay

The [ledger](../results/ordinal40.csv) contains each source, including the unreduced 40.883 which is recognized after β simplification. `height-original` and `height-reduct` are syntax-directed derivations. The two self-applications and the final two families use separate structural matches. The tests exercise passing and forbidden mark combinations, the exact source spellings and the refusal of the [41-bit transformer](167-landmarks.md).

```sh
python3 -m unittest test_ordinal40.Blocks
```

The mathematical upper bounds are hand proofs. No assumption that the counters of a finite abstraction stay small is used.
