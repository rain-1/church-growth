# 355. Lean proofs of the six Church growth bounds

> **Update.** [Report 357](357-buchholz.md) supplies the ordinal interpretation and Bachmann–Howard comparison left open here. [Report 358](358-uniform.md) proves a uniform numerical comparison for these sequences. The original account follows.

**The 87-bit term has a full β-normal form. Its bit length is at least**

$$
5\cdot 2^{(F^B_{B_{11}})^{[4]}(4)}+6.
$$

[The checked statement](../Church/Records.lean) supplies a closed source, a normal reduct and a size inequality. [The stronger program-specific statement](../Church/Two.lean) identifies the source, proves that the reduct is a literal Church numeral, and bounds its index. Neither theorem has a termination, compiler correctness or ordinal well-foundedness premise.

The 94-bit term has the same result with $B_{12}$. Both theorems use the exact finite syntax, ordering and branch rule from [352](352-branches.md). The bounds in [354](354-launch.md) now follow by kernel-checked proofs. A new [three-number invariant](356-reserves.md) makes the two-copy termination argument local.

## What was checked

Let $C_n=\lambda f x.f^{[n]}x$ and $H_c=\lambda g a b y.y\,\underbrace{g\ldots g}_c\,a\,b\,y$. Use full β-reduction under abstractions without η. Write $B_i=D_0D_i0$ for $i\ge1$ and $E(x)=F^B_{B_x}(x)$ for positive x. The hierarchy starts at $F_0(x)=x+1$, iterates the predecessor x times on x at successors, and takes the x-th branch at a limit.

| Bits | Source, with the displayed definitions expanded | Theorem | Guaranteed output index p |
|---:|---|---|---|
| 61 | $\lambda m.m\,H_2\,m\,m\,m\,m$ | [Two.bound61](../Church/Two.lean) | $p>E(n-5)$ for $n\ge7$ |
| 65 | $\lambda m.m\,H_2\,m\,m\,m\,m\,m$ | [Two.strict65](../Church/Two.lean) | $p>E(n-5)$ for $n\ge7$ |
| 68 | $\lambda m.m\,H_3\,m\,m\,m\,m$ | [Three.bound68](../Church/Three.lean) | $p>E(n-4)$ for $n\ge6$ |
| 69 | $\lambda m.m\,(m\,H_2)\,m\,m\,m\,m\,m$ | [Two.strict69](../Church/Two.lean) | $p>E(n)$ for $n\ge3$ |
| 87 | $(\lambda m.m\,m\,m\,H_2\,m\,m\,m\,m)\ C_2$ | [Two.bound87](../Church/Two.lean) | $p>E(11)$ |
| 94 | $(\lambda m.m\,m\,m\,H_3\,m\,m\,m\,m)\ C_2$ | [Three.bound94](../Church/Three.lean) | $p>E(12)$ |

The first four functions receive one literal Church input outside the size budget. All return literal numerals on every positive input. At zero the 61- and 68-bit programs return the identity. The 65- and 69-bit programs return $C_0$ and are strictly numerical on every input. [Beta.lean](../Church/Beta.lean) proves the exceptional cases. All six literal strings are checked against the BLC encoder in [Records.literals](../Church/Records.lean), in table order.

~~~text
0001010101011000000000010101010110111101111011101101010101010
00010101010101100000000001010101011011110111101110110101010101010
00010101010110000000000101010101011011110111101111011101101010101010
000101010101011001100000000001010101011011110111101110110101010101010
010001010101010101101010000000000101010101101111011110111011010101010100000011100111010
0100010101010101011010100000000001010101010110111101111011110111011010101010100000011100111010
~~~

For every countable legal notation a, [Two.direct](../Church/Two.lean) and [Three.direct](../Church/Three.lean) also give actual closed functions that return a numeral of index at least $(n+2)^{F^B_a(n+2)}$ on **every** $C_n$. [The generator](../Church/Compiler.lean) constructs the staircase in Lean and [the emitter](../Church/Evaluation.lean) translates it into lambda syntax. The shift by two is part of the compiled program.

## How to follow the proof

The argument can be read in two independent parts. One proves that a particular calculation **finishes**. The other proves how much work **any completed calculation** must have done. Combining them gives the result even though writing out the numeral is out of the question.

1. **The calculation.** [Beta](../Church/Beta.lean) defines de Bruijn syntax, capture-avoiding substitution, β-reduction, normality and bit encoding. [Evaluation](../Church/Evaluation.lean) defines a finite run following the active spine. A completed run of count k at positive base n supplies a directed reduction to $C_{n^{n^k}}$. The count records saved outer applications. It is distinct from the number of β steps. The extra arguments of the 65- and 69-bit programs contribute another exponentiation.
2. **Why it finishes.** [Saturation](../Church/Saturation.lean) proves progress and the equivalence between a run and accessibility on saturated trees. [GameWF](../Church/GameWF.lean) proves the comparison game well-founded. Its auxiliary replacements must pass the ancestor test along their whole spine. The three-copy proof uses [window labels](../Church/Window.lean), [context contraction](../Church/Nest.lean), [positive](../Church/Positive.lean) and [zero](../Church/PaintSpine.lean) moves. The two-copy proof uses [local reserves](356-reserves.md). Both simulations produce nonempty descents.
3. **Why pruning works.** [Embedding](../Church/Embedding.lean) proves [strict loss from deleting a subtree](355a-strict.md). [Parallel](../Church/Parallel.lean) preserves the count under parallel contraction. [Fan](../Church/Fan.lean) tracks one marked occurrence to derive arbitrarily large paid repetitions. [Transport](../Church/Transport.lean) justifies the simpler structural repetition rule by pruning only the copied occurrence to zeros. Thus the bound can be proved without assuming in advance that the operands terminate.
4. **Why the hierarchy exists.** [Buchholz](../Church/Buchholz.lean) proves legality, strict descent, increasing cofinal sequences and cofinality of the diagonal. [WellFounded](../Church/WellFounded.lean) proves well-foundedness of the entire finite-index order on legal terms and defines the numerical recursion. [352a](352a-accessibility.md) explains the accessibility proof.
5. **How one calculation performs another.** [Code](../Church/Code.lean) permits extra copies of the first label of each staircase. [Edits](../Church/Edits.lean) handles successors and ordinary limits. For a positive terminal, [Frames](../Church/Frames.lean) identifies the context, [Anchor](../Church/Anchor.lean) pays for tokens, and [Carry](../Church/Carry.lean) moves the context by as many rounds as requested. [Split](../Church/Split.lean) proves that the resulting longer path encodes exactly the requested branch. This is the part where equality of the old and new path lengths would have been too strong.
6. **The lower bound.** [Finite.realizes](../Church/Finite.lean) performs well-founded induction on the notation. A request x is allowed whenever $2\le x\le\nu(V)$, where $\nu(V)$ counts the run on $V\,C_n\,C_n\,C_n$. A successful call can therefore pay for the next, larger request. [Launch](../Church/Launch.lean) constructs the initial paths, [Height](../Church/Height.lean) proves the label ceiling, and [Bounds](../Church/Bounds.lean) derives the six inequalities from individual runs. The unconditional theorems in the table supply those runs.

For example, the 87-bit launch reaches the code of $B_{11}$ with four applications and starting credit four. Iterating the same row four times gives the bit bound. For the diagonal comparison, the first two calls supply at least eight and sixteen, since every nonzero row doubles above one. The third can request eleven and the fourth preserves that lower bound. This uses no monotonicity in the ordinal index or in the argument.

## Replay

From the repository root with the pinned Lean 4.37.1 toolchain, run

~~~sh
lake build
lake env lean Audit.lean
lake env leanchecker Church
~~~

[Audit.lean](../Audit.lean) prints the dependencies of 48 declarations and the types of the main results. The clean build and replay of all 42 modules passed. No proof uses an admission, a project axiom or compiler-trusted evaluation.

For an independent check run

~~~sh
bash replay-lean.sh
~~~

[The script](../replay-lean.sh) exports the public bounds and their dependencies to Nanoda. With Nanoda 0.4.31, [this configuration](../nanoda.json) accepted **4,409 declarations** and allowed just `propext`, `Classical.choice` and `Quot.sound`. A separate attempt at loading the binary object files directly in lean4lean failed on an incompatible header. The Nanoda check reads the exported proof data.

## Scope of the result

- `Records.BBLower` exhibits a closed source of exactly the stated length and a normal reduct meeting the bound. This suffices for either the exact-size or at-most-size lower bound. It establishes neither optimality nor a comparison of the two actual output sizes.
- The formal hierarchy uses our explicit notation and fundamental sequences. Lean checks $B_2<B_{11}<B_{12}$ in that order. The set-theoretic interpretation by collapsing functions and the comparison with Bachmann–Howard in [351](351-collapse.md) remain mathematical arguments outside the development.
- The proofs establish existence of full β-normal forms. They leave strong normalization, exact normal-order reduction counts, external record priority and equivalence to any other implementation open. No Python trace, wiki claim, search result or external ordinal library is trusted by these proofs.
