# 355b. A depth test for termination of the raw Church game

The first two positive labels admit a short termination argument by logical relations. The key is that **once a term has a finite run, it can also serve as an operator at any level of the argument**. This lets a proof forget the whole computation of a copied argument and start again at a much higher level.

The argument is checked in [Church/Saturation.lean](../Church/Saturation.lean). It gives an infinite class of terminating applications for every seed index and every copy count. It also isolates the well-foundedness statement needed for a separate, unrestricted hydra proof.

## Programs and theorem

Fix natural numbers $n,c$. Set $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, and

$$
H_c=\lambda g a b y.\ y\,\underbrace{g\ldots g}_{c}\,a\,b\,y,
\qquad X_{j+1}=H_c X_j .
$$

A raw term is an application tree over the atoms $X_j$. Assign its root depth zero. In an application $f\,x$ at depth $d$, visit $f$ at $d+1$ and $x$ at $d$. This is the tree distance convention of [315](315-hydras.md), where the operator becomes a child of the operand.

**Theorem.** A finite raw run exists whenever every atom passes the following test.

| Label | Allowed depths |
|---|---|
| 0 | All |
| 1 | $3$ through $c+3$, inclusive |
| 2 | $3$ |

No other label passes. The width is unrestricted. In particular $X_h M M M$ has a run for $h\le 2$, for all $n,c$, including zero. For $n>0$, a run of count $k$ gives a full β reduction without η to the literal Church numeral $C_{n^{n^k}}$ by [Run.answer](../Church/Evaluation.lean). Thus the theorem applies, for example, to the linear programs D and E in [354](354-launch.md) on inputs one and two. The theorem about runs at $n=0$ does not use this positive-seed readout.

One family illustrating the width freedom is $X_2^{[r]} M$ followed by three copies of $M$, for **every** $r$. Here the iteration is right nested, so every occurrence of $X_2$ is at depth three.

## What counts as a run

Read the application spine from the head, keeping any remaining arguments. There are four cases.

* $M$ alone finishes at count zero.
* With exactly one argument, $M\,a$ saves one application and continues on $a$. Its count is the count of $a$ plus one.
* $M\,a\,b$ becomes $a^{[n]}b$, retaining the remaining arguments.
* $X_{j+1}\,a\,b\,y$ becomes $y\,\underbrace{X_j\ldots X_j}_{c}\,a\,b\,y$, retaining the remaining arguments.

The last two cases preserve the count. The count measures saved applications. An arbitrarily long sequence of contractions might add nothing to it.

For all-zero trees there is also a direct formula. Put $v(M)=0$ and $v(f\,a)=v(a)+n^{v(f)}$. Then the tree has a run of count $v$, by structural induction using `Run.composite`. This is `AllZero.run`.

## Logical relations for the positive labels

Fix $n,c$ throughout. Define predicates $R_d$ on raw terms by

$$
R_0(t)\iff t\text{ has a finite run},\qquad
R_{d+1}(t)\iff \forall x,\ R_d(x)\Longrightarrow R_d(t\,x).
$$

Application is now built into the proof. If each atom at depth $d$ satisfies $R_d$, structural induction gives $R_0$ for the whole tree. We need to prove the entries of the table.

**Head expansion.** Suppose every run of $u$ with any suffix of arguments lifts to a run of $t$ with that same suffix and count. Then $R_d(u)$ implies $R_d(t)$. At zero use the empty suffix. At a successor, prepend the test argument to the suffix and use the induction hypothesis. Both contracting rules above allow this expansion.

**The seed belongs to every level.** At zero use the terminal run. At one use the save rule. At level $d+2$ take $R_{d+1}(a)$ and $R_d(b)$. The operator $a$ preserves $R_d$, so $a^{[n]}b$ belongs to $R_d$. Head expansion proves the claim for $M\,a\,b$.

**Every finite run belongs to every level.** Induct on the run with the level arbitrary. The terminal case is the seed lemma. A save is application of the seed at level $d+1$ to the inductive result at level $d$. Both remaining cases follow by head expansion, since the same contraction still works after appending more arguments. This is `Depth.of_run`.

**Label one.** Suppose $d\le c$. To prove $R_{d+3}(X_1)$, take $a,b,y$ at levels $d+2,d+1,d$. The head contracts to

$$
(y\,\underbrace{M\ldots M}_{c})\,a\,b\,y.
$$

The first $d$ seeds bring $y$ down to level zero. The remaining seeds preserve finite runs by application. Consequently the parenthesized operator belongs to **every** level, in particular $d+3$. The three remaining applications land at level $d$. Head expansion finishes the proof.

**Label two.** For $R_3(X_2)$ take $a,b,y$ at levels $2,1,0$. The argument $y$ already has a finite run, hence belongs to $R_{c+3}$. Its next $c$ arguments are copies of $X_1$, required at levels $c+2,c+1,\ldots,3$. Every requested level is in the label-one interval. After the copies we have level three, exactly enough to apply $a,b,y$. Head expansion gives the result.

The proof checks only the initial tree. No preservation of the narrow depth table during evaluation is required.

## The unrestricted game

There is a second, weaker depth condition. A tree is **saturated** if positive atoms have depth at least three. In particular $t\,M\,M\,M$ is saturated for every raw $t$. Saturation is preserved by each move. In a zero contraction each repeated operator keeps its old depth, and the final argument stays at its old depth. In a positive contraction the inserted operator is already at depth at least three, and the old arguments retain their depths. Saving an application retains the operand's depth.

A saturated term is either the terminal seed or has a unique next move. This gives the equivalence

$$
\exists k,\ \mathrm{Run}(n,c,t,k)
\quad\Longleftrightarrow\quad
\mathrm{Acc}(\mathrm{Next}_{n,c},t)
$$

for saturated $t$, with successor on the left of the relation. From a finite run, induction and uniqueness give accessibility. Conversely, accessibility induction supplies a run for the saturated successor, which lifts through the move. See `run_iff_accessible` and `observation_iff_accessible`.

The theorem `run_of_simulation` therefore needs only a well-founded relation and a map sending each step of a saturated term to a strict decrease. It does not construct that map. The handwritten simulations in [315](315-hydras.md) and [340](340-paths.md) cover much more than the logical relation above. In particular the depth test leaves the height-16 closed candidate outside its scope. Failure of the test carries no evidence of divergence. The [full formalization](355-lean.md) proves termination for both copy counts by well-founded games.

## Replay

From the repository root with its pinned Lean toolchain, run

~~~sh
lake build Church.Saturation
~~~

The main declarations are `Church.Depth.Valid.run`, `Church.Depth.Valid.observe`, `Church.start_small`, `Church.linear_small`, and `Church.run_of_simulation`. They quantify over natural numbers and finite terms. The build checks proofs without evaluating the huge output numerals.
