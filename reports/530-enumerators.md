# 530. How much universality fits in 93 bits?

> **Later result.** [A 90-bit source](551-wire.md) now gives a shorter enumerator and a [stronger bound on the gaps](554-density.md). The 93-bit construction below is preserved as originally studied.

> **Follow-up.** [The paper](../output/pdf/enumerator-93.pdf) and [note 531](531-enumerator.md) give an explicit arithmetic program for the 93-bit decoder, check two complete symbolic address traces and prove a bound on gaps. The original account below records the earlier construction.

[State of Church Growth](529-state.md) · [Source checks](../enumerators530.py) · [93-bit proof](499-shorter.md) · [94-bit proof](496-fold.md) · [157-bit proof](492-universal.md)

**One Church numeral suffices to address every closed lambda term.** This is a classical theorem. Our contribution is a small explicit implementation, a bound on the number of binary digits needed for an address, and a way to find the decoder by searching for identities on an unknown operand. The smallest source we have proved works costs **93 bits** in Tromp's binary lambda calculus (BLC).

This note compares the constructions with prior work, repairs the one exceptional address in our direct Jot implementation, and relates the resulting records to the closed-term Busy Beaver problem. It also shows why even a perfect database of full normal forms could miss the difference between two kinds of universality.

## What exactly is universal?

Give a closed term $U$ one free input $C_n=\lambda f x.f^{[n]}x$, starting at zero. Only the source of $U$ is charged. Full normal order reduces under lambdas, using β alone. A **hit** means that the normal form is literally $C_j$ up to renaming. Let $R_U(N)$ be the largest hit index through input $N$, initially $-1$. Neither divergence nor a different normal form adds a score.

* **Enumeration.** For every closed term $P$ there exists an address $n$ such that $U C_n =_\beta P$. This includes programs with no normal form. It is a statement about β-convertibility, stronger than producing every natural number.
* **Record growth.** For every total computable $g$, there is an $N_g$ such that $R_U(N)>g(N)$ for every $N\ge N_g$. This concerns the maximum taken by an outside observer who can ignore every unsuccessful computation.

Enumeration implies record growth. The converse fails, even for programs with identical full-normalization behavior. Proofs follow below. Every individual evaluation is still partial computable.

## The closest precedents

| Earlier work | What the input supplies | How closely it matches |
|---|---|---|
| [Kleene's enumeration, discussed by Polonsky, §1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol012-csl2011/LIPIcs.CSL.2011.458/LIPIcs.CSL.2011.458.pdf#page=2) and [Barendregt, 1992](https://doi.org/10.1017/S0956796800000356) | One Church numeral coding a term | The **same mathematical property**. Barendregt traces the first construction to Kleene in 1936 and credits P. de Bruin with another. These sources give no comparable minimum BLC budget. |
| [Barker's Jot, semantics and compiler in Tables 2–3 of *Visualizing the Turing Tarpit*](https://tarpit.github.io/TarpitGazer/jot-visualization.pdf#page=3) | An arbitrary binary word, including its length | This supplies the two operations and the SK encoding used here. Reading a word directly is easier than reconstructing it inside a term from one numeral. |
| [Marvin Borner, *Unary Combinatory Logic*, 2023](https://text.marvinborner.de/2023-10-05-15.html) | The length of a unary string. Jottary assigns $w$ the address $[1w]_2-1$. | **The closest implementation precedent.** The address scheme is exactly the one in [492](492-universal.md). Borner's evaluator uses lists and Mogensen ternary numbers and describes a 541-byte BLC conversion. Our 161-bit version below takes the length directly as a Church numeral. The interfaces differ. |
| [Mogensen, 1992](https://doi.org/10.1017/S0956796800000423) | A structured representation of a lambda term | An evaluator can exploit syntax already present in its input. Our caller supplies only an iteration count. |
| [Tromp's BLC history](https://tromp.github.io/cl/cl.html) and [a9lim's *blam*](https://github.com/a9lim/blam#readme) | A prescribed BLC bit stream with a parsing and continuation convention | The 162-bit self-interpreter has a Lean correctness proof. The project also reports 172- and 184-bit universal machines with different interfaces. Our address compiler is free to choose a code and makes no stream-consumption guarantee. |

One classical result **strengthens what we can say** about our terms. By [Statman's theorem as presented by Barendregt](https://doi.org/10.1017/S0956796800000356), every enumerator is reducing. For each closed $P$ there is some $m$ with $U C_m\to_\beta^*P$ as actual syntax up to renaming bound variables. This need not be our compiler's address, the normal-order path, or a witness satisfying our address-length bound. See also [the constructive treatment](https://doi.org/10.1016/0168-0072(94)00022-U).

**Priority assessment.** I found no smaller published BLC source in the works reviewed for the same single-Church-numeral task. Those works establish substantial prior art and do not constitute an exhaustive search. We claim an explicit upper bound. In particular 93 does not supersede the 162-bit BLC interpreter, establish an optimal description language, or set a closed BBλ record.

## Four implementations

Here $I x=x$, $K x y=x$, $Z x y=y$, $S x y z=x z(y z)$. In the table $w$ for the two folds is the **augmented** word, including the code that clears unwanted arguments. Its size is linear in an SK expression for the target, with a large fixed constant. An address of $k$ binary digits can cost almost $5\cdot 2^k$ bits when written out as a Church numeral.

| Source bits | Address property | Why keep this version? |
|---:|---|---|
| [157](492-universal.md) | Direct Jot address $[1w]_2-1$ except at input one | The cleanest proof relating finite cutoffs to all Jot words of a given length. |
| **161**, below | The same address for **every** word | A direct comparison with Jottary, including the empty word and `0`. |
| [94](496-fold.md) | At most $162+6\lvert w\rvert$ digits | First fold with an arithmetic payload. Each Jot one uses six instructions. |
| [93](499-shorter.md) | At most $34+13\lvert w\rvert$ digits | Shortest source here. Each Jot one now uses thirteen instructions. A smaller source can require a longer address. |

### Why the 93-bit decoder works

~~~text
000101010110000000010111100101111011001011000000001011110100111010000011000000110111000101010

G g t x = g (g t (x S K)) (λa b.b x)
U n     = n G I n n
~~~

Expand the abbreviations in place. Each use of G doubles a list of arguments. After $n$ rounds there are $2^n$ leaves, one per binary path of length $n$. Moving left replaces $x$ by $x S K$. Moving right replaces it by $\lambda a b.b\,x$. We can synthesize the missing Jot operation by testing words on a **free** $x$. The word `1011100110000` yields $\lambda a b.x(a b)$ by β alone, so the equality survives substitution of *any* program, including a divergent one.

A five-cycle lets us arrange that leaf $n+3$ carries the desired computation. There is a catch. It will be applied to $Z$ and all the later leaves, a total of $2^n-n-3$ arguments. The selected program must already know how many to erase.

The compiler puts a fixed arithmetic program, a numerical encoding of that program's own code, the target's code and the target itself into the selected word. The arithmetic program reconstructs the address from the two numbers and puts the required number of K wrappers around the target. It operates on **digits**, so it can be defined before taking its own code. This is the delicate step in [496](496-fold.md) and [499](499-shorter.md). The implementation checks the component identities. Existence of the whole arithmetic payload uses λ-representability. We have yet to emit that payload or check this argument in Lean.

### A 161-bit exact Jottary evaluator

Use the following term, with $n$ bound in the definition of $A_n$. The only change from [492](492-universal.md) is replacing the seed in $n\,A_n\,n$ by $Z$. The old seed costs two bits and the new one costs six.

~~~text
00010101100001100000110010110000001011001110010111100000000001011000010110011111011111000000111111001110100101110000000010111101001110100000110100010000010000010

F g t x c = c (λd.d (t g) (λa b.x (a b))) (x S K)
Aₙ u c    = c (u (n F c)) I
V n       = n (λs.s K) (n Aₙ Z) Z
~~~

**Claim.** Starting at $I$, read a word $w$ from left to right with operations $x\mapsto x S K$ and $x\mapsto\lambda a b.x(a b)$, yielding $J_w(I)$. For every word, $V C_{[1w]_2-1}=_\beta J_w(I)$.

**Proof.** The prefix induction of [492](492-universal.md) starts with **any** seed representing an empty known prefix. Each step prepends $I$ and adds the children of up to $n$ known entries. The certified length goes from $j$ to $1+2\min(j,n)$. After $n\ge2$ steps it covers entry $n$, numbered from zero. The outer loop takes $n$ tails and $Z$ selects the entry. The seed can therefore be changed freely on this range. At zero the result is $Z Z=I$. At one the result is $A_1 Z K Z=Z(C_1 F K)Z=Z$, exactly $I S K$. This covers both missing base cases. ∎

For instance `11111000` has address 503 and yields S, as in Borner's example. The extra hit at one has index zero. From cutoff two the 157- and 161-bit records coincide. In particular at $2^{k+1}-2$ for $k\ge1$ they give the largest literal numeral index among all Jot words of length at most $k$. The record is one at 500,000, first reaches two at 588,825, and is still two at 2,097,150. **We have no corresponding prefix claim for the 93-bit term.**

## What follows just from enumeration?

**Proposition.** Every λ-enumerator has a running record that eventually strictly exceeds every total computable function and has Turing degree $0'$. No assumption about coding efficiency is needed.

**Proof.** Given a closed $P$, search all addresses and all finite proofs of β-convertibility in parallel. One succeeds. This gives a total computable choice of address $a(P)$ even without a supplied compiler. Let

$$
b(k)=k+\max(\{0\}\cup\{a(P):P\text{ closed},\ \operatorname{bits}(P)\le k\}).
$$

This is strictly increasing and computable. Given a total computable $g$, choose a fixed lambda program for $h(k)=1+\max_{i\le b(k+1)}g(i)$ with literal numeral output. Combining that program with a binary construction of $C_k$ costs $O(1+\log(k+2))$ bits, hence at most $k$ eventually. Its answer has therefore appeared by address $b(k)$. For every $b(k)\le N<b(k+1)$ we get $R_U(N)\ge h(k)>g(N)$. This fills the gaps between arbitrarily sparse addresses.

To decide whether a machine halts, compile a simulator that returns its halting time as a numeral if it stops and diverges otherwise. A single record query at the compiled address gives an upper bound on the time if it exists. In the other direction a halting oracle decides the finitely many searches for a literal numeral up to any cutoff. Successful outputs can then be computed. ∎

Both the set of inputs with a normal form and the set of hits are many-one complete for the computably enumerable sets. Use the same simulation with a fixed successful answer. In contrast an undecidable domain alone gives no growth guarantee, since one can return zero on every success. If a program normalizes except at finitely many inputs, its record is computable by hardwiring the exceptions. No uniform way of finding them is needed.

### A separation invisible even to full normalization

**Claim.** Given any closed enumerator U, form $W=\lambda n f.U\,n\,f$. Then on every Church input W has **exactly the same full normal form, or the same failure to have one**, as U. Yet W cannot enumerate all closed terms.

**Proof.** Put $A=U C_n$. If A reaches $\lambda y.B$ at weak head, then $\lambda f.A f$ reduces to $\lambda f.B[y:=f]$, the same abstraction up to renaming. This uses only β and freshness. Otherwise the closed A never exposes a lambda. The head evaluation of $A f$ must first expose one, so even under the outer binder W has no full normal form. In both cases the full-normalization outcomes agree.

But W exposes a lambda immediately at **every** address. It cannot be β-convertible to $\Omega=(\lambda x.x x)(\lambda x.x x)$, since every reduct of $\Omega$ is itself and a lambda remains a lambda under β reduction. Confluence rules out conversion. ∎

Inserting the 93-bit body directly gives **102 bits**. The extra binder and application to f cost six bits, and the three occurrences of n each move one binder further away.

~~~text
000001010101011100000000101111001011110110010110000000010111101001110100000110000001101110001011011010
W n f = n G I n n f
~~~

Thus even access to every full normal form, with exact knowledge of which inputs diverge, cannot identify enumeration from behavior on the Church inputs alone. A **weak-head** proof can separate these examples. An exclusion based only on always reaching weak head would incorrectly reject W from the record search.

Let $m_R$ and $m_E$ be the minimum source lengths for record growth and enumeration. We obtain

$$
\boxed{35\le m_R\le m_E\le93.}
$$

The first inequality uses the [computer-assisted unrestricted census](302-census.md). The last uses the [fold proof](499-shorter.md). The counterexample separates the properties. It does **not** show that the two minimum lengths differ.

## A quantitative bridge to Lambweh

Let $B(b)$ be the largest unshared BLC size of the full normal form of any closed source of **at most** $b$ bits, or zero when none normalizes. Put $D_U(k)=R_U(2^k-1)$, so the input index has at most $k$ binary digits, allowing leading zeroes. This converts the free-input experiment to a description-length scale. It parallels the general [Busy Beaver comparison by program length](https://scottaaronson.com/bb.pdf#page=3).

**Proposition.** For each of the four enumerators above there are positive integer constants $a,c$ such that

$$
B(b)\le D_U(ab+c),\qquad
5D_U(k)+6\le B(5k+\operatorname{bits}(U)+81).
$$

These inequalities compare two maxima after a linear change of budget. They do not predict which term wins at a fixed small size.

**From closed terms to Church inputs.** Use a fixed partial computable routine that reads a binary source prefixed with a one, parses the BLC, normalizes by normal order, and returns the unshared bit length of the result as a literal Church numeral. Simulate on syntax so even a nonnumerical normal form contributes. The routine has a fixed SK implementation. Supplying the source as data uses a fixed SK block for doubling or doubling and incrementing per bit, so the combined expression has size $O(b+1)$. This avoids any assumption that bracket abstraction of an arbitrary source is linear. All four compilers have linear binary address length in SK size. For the direct Jot versions the push codes always have length greater than one. Hence an address below $2^{ab+c}$ exists for each successful source. Choose $c$ also large enough to include a zero hit. Taking the maximum proves the first inequality.

**From Church inputs to closed terms.** Share two closed operations

~~~text
D₀ m f x = m f (m f x)
D₁ m f x = f (m f (m f x))
~~~

In $(\lambda d_0 d_1.T)\,D_0\,D_1$, start T at $C_0$ and wrap it with $d_i$ for each digit $i$ from most to least significant. Induction gives $C_n$ since $D_i C_m=_\beta C_{2m+i}$. The operations cost 30 and 35 bits, the two binders and two applications cost eight, and the seed costs six. Each digit costs at most five. Thus the input costs at most $79+5k$ bits. Apply U with two more bits. A hit of index $j$ has literal size $5j+6$. In the empty case the left side is one and the budget already admits I. ∎

For the **93-bit** fold this gives $5D_U(k)+6\le B(5k+174)$. The reverse constants include a full simulator and compiler. In particular any two of the four records can simulate each other after a polynomial rescaling of the numerical input cutoff. The size of the decoder, the efficiency of its address language and its early scores remain three distinct comparisons.

## Replay and limits

From the repository root run

~~~sh
python3 -B universal492.py
python3 -B -m unittest test_universal496
python3 -B fold499.py --discover
python3 -B enumerators530.py
~~~

The [new checks](../enumerators530.py) rebuild the sources, normalize the actual 161-bit program at all 511 addresses through eight digits of Jot, compare full forms against direct Jot interpretation, check the 503 example and wrapper substitutions, and test the compressed-numeral construction on 511 digit strings. The [longer prefix check](../universal492.py) uses the tree identity and duplicate elimination. All tests passed. The general proofs in this note are handwritten. No test timeout is used to infer divergence.
