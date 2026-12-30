# 530. Two kinds of universality in 90 bits

[State of Church Growth](529-state.md) · [Two programs](#the-two-programs) · [Comparison table](#which-construction-to-use) · [Closed BBλ](#a-quantitative-bridge-to-lambweh) · [Checks](../enumerators530.py) · [Earlier 93-bit paper](../output/pdf/enumerator-93.pdf)

**Swap two arguments in a 90-bit lambda term and you change what can be done with a whole sequence of inputs.** Both versions return every closed lambda term somewhere. **W** can return the identity at every input along an arithmetic progression. For **U**, if a progression contains even one identity answer at $n\ge9$, every closed program appears farther along that progression.

W can reproduce **all** the answers and failures of a chosen program at equally spaced inputs. Once the program has been chosen, each additional bit of input costs at most one more bit in the address budget. [This sharpens the comparison with closed Busy Beaver lambda](592-overhead.md).

## What exactly is universal?

Give a closed source T the Church input $C_n=\lambda f x.f^{[n]}x$, starting at zero. We charge the binary lambda calculus (BLC) length of T. An **address** is n itself. Its binary length and the size of the expanded Church numeral are different costs. For instance $C_n$ itself takes $5n+6$ BLC bits, supplied free in this experiment.

Use β conversion without η. Weak-head evaluation of a closed term stops at the first exposed lambda. Full normal order keeps reducing under binders. A **numerical hit** means the full normal form is literally $C_j$ up to renaming. Let $R_T(N)$ be the largest j hit through input N, initially $-1$. Divergence and other normal forms add no score.

| Question | Required property | Current bounds on minimum BLC size |
|---|---|---:|
| Can the running record beat every total computable function? | For each such g, eventually $R_T(N)>g(N)$ at every N. | **[36](597-frontier.md)–[90](552-fold.md)** |
| Can one input select any program? | For every closed P there is some n with $T\,C_n=_\beta P$, including P with no weak head. | **[42](574-choices.md)–[90](552-fold.md)** |
| Can equally spaced inputs reproduce a whole program? | Given P, compute $0<a<b$ such that $T\,C_{a+bj}=_\beta P\,C_j$ for every $j\ge0$. | **[42](574-choices.md)–[90](586-shortfold.md)** |

We call the third property **affine simulation**. It implies enumeration by choosing the constant function $\lambda x.P$. Enumeration implies the record property by the [argument below](#what-follows-just-from-enumeration). Both converses fail. The counterexamples separate the properties, leaving open whether their minimum sizes differ.

The lower bounds come from different searches. The [unrestricted growth census](597-frontier.md) gives a computable ceiling through 35 bits. The [enumeration census](574-choices.md) excludes all 526,039,969 closed sources through 41 bits. To exclude enumeration one missing answer suffices, even if the program's numerical record remains mysterious. The bounds are computer-assisted mathematical results. We have no proof of global optimality for either 90-bit construction.

## The two programs

~~~text
I x       = x
K x y     = x
S x y z   = x z (y z)
G g t x   = g (g t (x S K)) (λa.a x)

U n       = n G I n n
W n       = n G n I n
~~~

Expand the abbreviations literally. Here are U and W in that order.

~~~text
000101010110000000010111100101111011001011000000001011110100111010000011000011011000101010
000101010110000000010111100101111011001011000000001011110100111010000011000011011010001010
~~~

The first few full normal forms already distinguish them. Here $I=\lambda x.x$ and $C_1=\lambda f x.f x$ are different.

| Input | Original U | Swapped W |
|---:|---|---|
| 0 | I | $C_0$ |
| 1 | I | I |
| 2 | $C_4$ | $\lambda u.C_4$ |

### How the swap gives the selected program a counter

Write $N=C_n$, $Z=C_0$, $L x=x S K$ and $D x=\lambda c.c x$. The step G generates the same $2^n$ leaves for both programs. Leaf $x_i$ follows the n digits of i from N, taking L at zero and D at one. Only the rule for using a leaf changes.

| | Initial accumulator t | At leaf $x_i$, replace t by |
|---|---|---|
| U | $N$ | $t\,x_i$ |
| W | $I$ | $N\,t\,x_i=t^{[n]}x_i$ |

Brackets denote iteration. For $n\equiv4\pmod{10}$ from 14, the [left-edge calculation](552-fold.md#the-fold-still-chooses-a-program) gives $x_0=K$ and $x_1=D Z$. In U the first two steps yield $N K(D Z)$. In W the first gives K, then the second gives $K^{[n]}(D Z)$. This is the same state. It has n leading erasers. Each of the next n leaves consumes precisely one in **either** fold, since the outer copy of a constant function ignores every inner iteration.

At leaf $m=n+2$ the difference becomes decisive. U applies $D Z$ once, yielding $x_m Z$. W iterates it n times, yielding $x_m$ applied to **n copies of Z**. The next leaf is $D y$ because m is even. A controller at the selected leaf can count zeroes and stop at this neighbour without evaluating y. The [open instructions](552-fold.md#rediscovering-k) let the compiler build this controller from a path. A reset discards the earlier path history, then three words implement application, S and K. The proof uses a free variable, so it remains valid even when the discarded state diverges.

For example, set $A_i b=b\,H_i\,A_{i+1}$. Then $A_i Z=A_{i+1}$ and $A_i(D y)=H_i\,y\,A_{i+1}$. In W the latter call starts with $i=n$. The [90-bit compiler](../short586.py) makes it return the intended answer under $2^n+n-6$ erasers. The other $n-1$ applications of $A_n$ remove two each, leaving exactly $2^n-n-4$ for the remaining leaves. [Report 586](586-shortfold.md) gives the finite recursive controller and the address construction.

The compiler places the code in low digits of $m=n+2$. Its padding tells the decoder how many digits to strip. This recovers j on a whole progression $n=a+bj$ without putting a or b into the code. With the target I, W therefore returns $C_0,C_1,C_2,\ldots$ at the successive entries. A different mode returns I at every entry.

### Why the old order cannot do the same

[Reports 588](588-first.md) and [589](589-first.md) prove that U has no weak head on any $n\ge5$ outside $4\bmod5$. All its large successes are confined to the remaining class. On that class the selector can be made to run a previous computation **as an operator** in the middle of a new one.

Suppose a progression of step d contains an input $n\ge9$ returning I or any Church numeral. Choose a larger address $N'=p2^n+n$ on the same progression, with p even and divisible by five. The selector now lands at offset $n+2$ in a block of $2^n$ leaves. Give that block the old seed $C_n$. The old computation is replayed exactly, but the result now faces a new stack of arguments.

The key is to control the next block independently. Their common parent $y=\lambda s c.c\,C_n\,b$ satisfies $L y=C_n$, while $L^3(D y)=b\,S\,(K S)\,K$. The first block copies the old answer. The next one uses b to deliver a chosen target under enough erasers to survive the rest of the stack. [The extension theorem](587-extension.md) works out the counts, the special case of zero and the congruence for every d.

Thus the same progression contains every closed program arbitrarily far out. To see the consequence directly, choose the target $\Omega=(\lambda x.x x)(\lambda x.x x)$. The replay now diverges at weak head. Further arguments cannot rescue it, and the extension proof gives a whole subprogression of such failures. In particular U can never return I on a whole progression. Yet each fixed target occurs in every sufficiently large interval $(N,N+6N^{13/24}]$ by the [gap theorem](554-density.md). Frequent recurrence and exact spacing are different demands.

### Two independent domains on the same inputs

Let $V\,n=n\,G\,I\,n\,n\,n\,n$ be the [98-bit construction](583-relay.md). For any closed P and Q, the [joint compiler](../duet591.py) produces **one** progression $n=a+bj$ with

$$
\begin{aligned}
V\,C_n&=_\beta P\,C_j,\\
W\,C_n&=_\beta Q\,C_j,\\
U\,C_n\text{ fully normalizes}&\iff P\,C_j\text{ fully normalizes}.
\end{aligned}
$$

The distinction between one zero and n zeroes is enough to dispatch by parity. U exposes two lambdas on this progression. P's computation sits under them, where full normalization has to evaluate it. V supplies two extra arguments to return it directly. W runs Q. Hence U and W can realize any two computably enumerable full-normalization domains on the same progression. For instance, W can return zero everywhere on it while the existence of U's full normal form encodes the halting problem. [Proof and examples](591-duet.md).

## Which construction to use

| Bits | Guarantee | Reason to use it |
|---:|---|---|
| [90 · U](552-fold.md) | Every program, with [sublinear gaps](554-density.md) | Study the distribution of hits, [extend one successful address](587-extension.md) or [read instructions back from neighbours](590-dictionary.md). |
| [90 · W](586-shortfold.md) | Every Church-input program on a progression | Preserves results, weak-head behavior and full normalization. Gives [additive address overhead](592-overhead.md). |
| [93](499-shorter.md) | At most $34+13\lvert w\rvert$ address digits for the original augmented Jot word w | [Paper](../output/pdf/enumerator-93.pdf) with explicit arithmetic, complete symbolic address traces and an [earlier gap bound](531-enumerator.md). |
| [94](496-fold.md) | At most $162+6\lvert w\rvert$ digits for its augmented word | First fold with an arithmetic payload. Each Jot one uses six instructions. |
| [98 · V](583-relay.md) | Every Church-input program on a progression | Counts unused pairs. Its two final arguments expose the computation embedded in U. |
| [127](581-binary.md) | Every target on an entire binary suffix class | Selection costs $8+12n-3\,\mathrm{popcount}(n)$ β contractions through arrival at the payload. This excludes running the payload and charging for substitution size. |
| [157](492-universal.md) | Jot address $[1w]_2-1$ except at input one | Direct comparison of early records with Jot words. |
| [161](#a-161-bit-exact-jottary-evaluator) | The same Jot address for **every** word | Use when the input numbering is part of the task. |

### How expensive is the identity?

For the identity $I=S K K$, the prefix spelling **AASKK** uses A for application. The last two columns give the number of binary digits in the address emitted for that spelling. For progressions we use the first address. These are sufficient addresses, often far from the earliest success.

| Source | Return I | Return $C_j$ at entry j |
|---|---:|---:|
| [U · 90 bits](../wire551.py) | 210,444 for one address | Impossible on a progression |
| [W · 90 bits](../short586.py) | 12,168 | 987,543 |
| [V · 98 bits](../relay583.py) | 2,167 | 1,422,422 |
| [Binary selector · 127 bits](../binary581.py) | 135 for the generic suffix | No claim here |

The 127-bit selector also has a shorter **nine-digit** suffix for I, starting at input 464. For U the [self-reading compiler](590-dictionary.md) uses 2,934,983 digits. It writes each instruction once and recovers it from a neighbouring leaf by adding eight to a 15-bit tag. Removing quotation and minimizing address length lead to different designs.

### What the shorter trees still need

The [75-bit source](573-vertex.md) contains every program at vertex n on a suitable input n. A vertex is an externally selected part of a particular expansion. The [ordinary root](579-stream.md) never returns even $\lambda x.x x$. The [76-bit source](560-supply.md) produces a basis, while a [79-bit source](564-synthesis.md) produces the leaves in order. Both rely on an outside choice of application tree.

Two 79-bit jumps help isolate the remaining cost. One can [execute a sequence of instructions](584-reverse-stack.md) if supplied with a specially prepared seed. Can one numeral generate that seed and use it within the budget? On the other route [every fixed closed leaf controller](585-fibonacci-stack.md) yields at most logarithmically many numerical hits through input X. This still permits a sparse enumeration. The [80-bit lower bound for open pushes](559-budget.md) constrains a specific compiler interface. The general enumeration lower bound is 42.

## The closest precedents

The comparison below retains the sources reviewed for the [93-bit paper](531-enumerator.md). It is a comparison of input conventions, with no claim of historical priority for the new bit counts.

| Earlier work | What the input supplies | How closely it matches |
|---|---|---|
| [Kleene's enumeration, discussed by Polonsky, §1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol012-csl2011/LIPIcs.CSL.2011.458/LIPIcs.CSL.2011.458.pdf#page=2) and [Barendregt, 1992](https://doi.org/10.1017/S0956796800000356) | One Church numeral coding a term | The same enumeration property. Barendregt traces the first construction to Kleene in 1936 and credits P. de Bruin with another. These sources give no comparable minimum BLC budget. |
| [Barker's Jot, semantics and compiler in Tables 2–3 of *Visualizing the Turing Tarpit*](https://tarpit.github.io/TarpitGazer/jot-visualization.pdf#page=3) | An arbitrary binary word, including its length | This supplies the two operations and the SK encoding used here. Reading a word directly is easier than reconstructing it inside a term from one numeral. |
| [Marvin Borner, *Unary Combinatory Logic*, 2023](https://text.marvinborner.de/2023-10-05-15.html) | The length of a unary string. Jottary assigns $w$ the address $[1w]_2-1$. | **The closest implementation precedent.** The address scheme is exactly the one in [492](492-universal.md). Borner's evaluator uses lists and Mogensen ternary numbers and describes a 541-byte BLC conversion. Our 161-bit version below takes the length directly as a Church numeral. The interfaces differ. |
| [Mogensen, 1992](https://doi.org/10.1017/S0956796800000423) | A structured representation of a lambda term | An evaluator can exploit syntax already present in its input. Our caller supplies only an iteration count. |
| [Tromp's BLC history](https://tromp.github.io/cl/cl.html) and [a9lim's *blam*](https://github.com/a9lim/blam#readme) | A prescribed BLC bit stream with a parsing and continuation convention | The 162-bit self-interpreter has a Lean correctness proof. The project also reports 172- and 184-bit universal machines with different interfaces. Our address compiler is free to choose a code and makes no stream-consumption guarantee. |

By [Statman's theorem as presented by Barendregt](https://doi.org/10.1017/S0956796800000356), every enumerator is reducing. For each enumerator T and closed $P$ there is some $m$ with $T C_m\to_\beta^*P$ as actual syntax up to renaming bound variables. This need not be our compiler's address, the normal-order path, or a witness satisfying our address-length bound. See also [the constructive treatment](https://doi.org/10.1016/0168-0072(94)00022-U).

Our compiler chooses the numbering of programs. A stream interpreter must respect a supplied representation and input convention. The two bit counts answer different questions.

## Earlier constructions

### Why the 93-bit decoder works

~~~text
000101010110000000010111100101111011001011000000001011110100111010000011000000110111000101010

G₉₃ g t x = g (g t (x S K)) (λa b.b x)
U₉₃ n     = n G₉₃ I n n
~~~

Expand the abbreviations in place. Each use of the step doubles a list of arguments. After $n$ rounds there are $2^n$ leaves, one per binary path of length $n$. Moving left replaces $x$ by $x S K$. Moving right replaces it by $\lambda a b.b\,x$. We can synthesize the missing Jot operation by testing words on a **free** $x$. The word `1011100110000` yields $\lambda a b.x(a b)$ by β alone, so the equality survives substitution of *any* program, including a divergent one.

A five-cycle lets us arrange that leaf $n+3$ carries the desired computation. There is a catch. It will be applied to $Z$ and all the later leaves, a total of $2^n-n-3$ arguments. The selected program must already know how many to erase.

The compiler puts a fixed arithmetic program, a numerical encoding of that program's own code, the target's code and the target itself into the selected word. The arithmetic program reconstructs the address from the two numbers and puts the required number of K wrappers around the target. It operates on **digits**, so it can be defined before taking its own code. This is the delicate step in [496](496-fold.md) and [499](499-shorter.md). The original proof appealed to λ-representability. [Report 531](531-enumerator.md) and its [runnable companion](../paper/93/README.md) subsequently supplied explicit SK compilers and complete symbolic address traces. The [93-bit paper](../output/pdf/enumerator-93.pdf) documents this stage.

### A 161-bit exact Jottary evaluator

Use the following term, with $n$ bound in the definition of $A_n$. The only change from [492](492-universal.md) is replacing the seed in $n\,A_n\,n$ by $Z$. The old seed costs two bits and the new one costs six.

~~~text
00010101100001100000110010110000001011001110010111100000000001011000010110011111011111000000111111001110100101110000000010111101001110100000110100010000010000010

F g t x c = c (λd.d (t g) (λa b.x (a b))) (x S K)
Aₙ u c    = c (u (n F c)) I
J₁₆₁ n    = n (λs.s K) (n Aₙ Z) Z
~~~

**Claim.** Starting at $I$, read a word $w$ from left to right with operations $x\mapsto x S K$ and $x\mapsto\lambda a b.x(a b)$, yielding $J_w(I)$. For every word, $J_{161} C_{[1w]_2-1}=_\beta J_w(I)$.

**Proof.** The prefix induction of [492](492-universal.md) starts with **any** seed representing an empty known prefix. Each step prepends $I$ and adds the children of up to $n$ known entries. The certified length goes from $j$ to $1+2\min(j,n)$. After $n\ge2$ steps it covers entry $n$, numbered from zero. The outer loop takes $n$ tails and $Z$ selects the entry. The seed can therefore be changed freely on this range. At zero the result is $Z Z=I$. At one the result is $A_1 Z K Z=Z(C_1 F K)Z=Z$, exactly $I S K$. This covers both missing base cases. ∎

For instance `11111000` has address 503 and yields S, as in Borner's example. The extra hit at one has index zero. From cutoff two the 157- and 161-bit records coincide. In particular at $2^{k+1}-2$ for $k\ge1$ they give the largest literal numeral index among all Jot words of length at most $k$. The record is one at 500,000, first reaches two at 588,825, and is still two at 2,097,150. The two 90-bit folds have their own address conventions, so these early scores do not transfer to them.

## What follows just from enumeration?

**Proposition.** Every λ-enumerator has a running record that eventually strictly exceeds every total computable function and has Turing degree $0'$. No assumption about coding efficiency is needed.

**Proof.** Fix an enumerator T. Given a closed $P$, search all addresses and all finite proofs of β-convertibility in parallel. One succeeds. This gives a total computable choice of address $a(P)$ even without a supplied compiler. Let

$$
b(k)=k+\max(\{0\}\cup\{a(P):P\text{ closed},\ \operatorname{bits}(P)\le k\}).
$$

This is strictly increasing and computable. Given a total computable $g$, choose a fixed lambda program for $h(k)=1+\max_{i\le b(k+1)}g(i)$ with literal numeral output. Combining that program with a binary construction of $C_k$ costs $O(1+\log(k+2))$ bits, hence at most $k$ eventually. Its answer has therefore appeared by address $b(k)$. For every $b(k)\le N<b(k+1)$ we get $R_T(N)\ge h(k)>g(N)$. This fills the gaps between arbitrarily sparse addresses.

To decide whether a machine halts, compile a simulator that returns its halting time as a numeral if it stops and diverges otherwise. A single record query at the compiled address gives an upper bound on the time if it exists. In the other direction a halting oracle decides the finitely many searches for a literal numeral up to any cutoff. Successful outputs can then be computed. ∎

Both the set of inputs with a normal form and the set of hits are many-one complete for the computably enumerable sets. Use the same simulation with a fixed successful answer. In contrast an undecidable domain alone gives no growth guarantee, since one can return zero on every success. If a program normalizes except at finitely many inputs, its record is computable by hardwiring the exceptions. No uniform way of finding them is needed.

### A separation invisible even to full normalization

**Claim.** Given any closed enumerator T, form $H_T=\lambda n f.T\,n\,f$. On every Church input $H_T$ has exactly the same full normal form, or the same failure to have one, as T. Yet $H_T$ cannot enumerate all closed terms.

**Proof.** Put $A=T\,C_n$. If A reaches $\lambda y.B$ at weak head, then $\lambda f.A f$ reduces to $\lambda f.B[y:=f]$, the same abstraction up to renaming. This uses only β and freshness. Otherwise the closed A never exposes a lambda. Evaluating $A f$ must first expose one, so even under the outer binder $H_T\,C_n$ has no full normal form.

But $H_T$ exposes a lambda immediately at **every** address. It cannot be β-convertible to $\Omega=(\lambda x.x x)(\lambda x.x x)$, since every reduct of $\Omega$ is itself and a lambda remains a lambda under β reduction. Confluence rules out conversion. ∎

Inlining the body of W gives a **99-bit** example. The additional binder and application to f cost six bits, and the three occurrences of n each move one binder farther away. The older 93-bit body gives the original **102-bit** example. In the following order they are

~~~text
H_W n f = n G n I n f
000001010101011100000000101111001011110110010110000000010111101001110100000110000110110110001011010

H₉₃ n f = n G₉₃ I n n f
000001010101011100000000101111001011110110010110000000010111101001110100000110000001101110001011011010
~~~

Thus even a complete database of full normal forms and failures would give identical rows for W and $H_W$. Their numerical records are identical. A weak-head proof distinguishes them. This is why an exclusion based on always reaching weak head would be unsound for the record search.

## A quantitative bridge to Lambweh

Let $B(b)$ be the largest unshared BLC size of the full normal form of any closed source of **at most** $b$ bits, or zero when none normalizes. Put $D_T(k)=R_T(2^k-1)$, so the input index has at most $k$ binary digits, allowing leading zeroes. This converts the free-input experiment to a description-length scale. It parallels the general [Busy Beaver comparison by program length](https://scottaaronson.com/bb.pdf#page=3).

**Proposition.** For each of the eight enumerators in the comparison table there are positive integer constants $a,c$ such that

$$
B(b)\le D_T(ab+c),\qquad
5D_T(k)+6\le B(5k+\operatorname{bits}(T)+81).
$$

These inequalities compare two maxima after a linear change of budget. They do not predict which term wins at a fixed small size.

**From closed terms to Church inputs.** Use a fixed partial computable routine that reads a binary source prefixed with a one, parses the BLC, normalizes by normal order, and returns the unshared bit length of the result as a literal Church numeral. Simulate on syntax so even a nonnumerical normal form contributes. The routine has a fixed SK implementation. Supplying the source as data uses a fixed SK block for doubling or doubling and incrementing per bit, so the combined expression has size $O(b+1)$. This avoids any assumption that bracket abstraction of an arbitrary source is linear. Each of the eight constructions admits a compiler with binary address length at most linear in SK size. For W and V choose constant mode. For the 127-bit selector use the suffix itself. For the direct Jot versions the push codes always have length greater than one. Hence an address below $2^{ab+c}$ exists for each successful source. Choose $c$ also large enough to include a zero hit. Taking the maximum proves the first inequality.

**From Church inputs to closed terms.** Share two closed operations

~~~text
D₀ m f x = m f (m f x)
D₁ m f x = f (m f (m f x))
~~~

In $(\lambda d_0 d_1.X)\,D_0\,D_1$, start X at $C_0$ and wrap it with $d_i$ for each digit $i$ from most to least significant. Induction gives $C_n$ since $D_i C_m=_\beta C_{2m+i}$. The operations cost 30 and 35 bits, the two binders and two applications cost eight, and the seed costs six. Each digit costs at most five. Thus the input costs at most $79+5k$ bits. Apply T with two more bits. A hit of index $j$ has literal size $5j+6$. In the empty case the left side is one and the budget already admits I. ∎

For either 90-bit source the right-hand budget is $5k+171$. For the 93-bit fold it is $5k+174$. The constants a and c in the first inequality include a full simulator and compiler.

**The swap sharpens the other direction.** W can simulate any *fixed* Church-input program P at $a+bj$. For $0\le j<2^k$ this address is below $b2^k$, so
$$
D_P(k)\le D_W(k+\lceil\log_2 b\rceil).
$$
Use one fixed P that interprets the digits after the leading one of j as a closed BLC source, normalizes it and returns its unshared BLC size as a numeral. A t-bit source takes $t+1$ bits including the leading one. Consequently, for a fixed constant c,
$$
\boxed{B(t)\le D_W(t+c).}
$$
This is **one extra address bit per extra source bit**, with a fixed startup cost. The compiler constant may be enormous. [Report 592](592-overhead.md) proves the stronger statement for arbitrary partial computations on finite binary words, explains the costs and gives a worked example.

## Replay and limits

From the repository root run

~~~sh
python3 -B enumerators530.py
python3 -B short586.py --check
python3 -B extend587.py --check
python3 -B duet591.py --check
python3 -B -m unittest -v test_extension587 test_relay583 test_fold552 test_wire551
~~~

The [report checker](../enumerators530.py) reconstructs the eight enumerators and two wrappers, matches all six BLC strings printed here, checks the small U and W examples and compares the identity addresses. It also checks the additive translation on all 511 binary words through eight digits, normalizes the actual 161-bit Jottary program on 511 inputs and tests 511 compressed numerals. [Replay for this revision](530-replay.txt) · [Component checks for reports 582–591](587-replay.txt) · [Longer Jot prefix check](../universal492.py).

These are mathematical proofs supported by executable checks. The readers, integer addresses and open β identities can be checked separately. We have neither a Lean proof of this collection nor end-to-end reductions at the enormous compiled addresses. No timeout establishes divergence. The [earlier report](https://github.com/rain-1/church-growth/blob/bbea518d5f718906f92fb847b9f26285c8dd17b2/reports/530-enumerators.md) and the [93-bit paper](../output/pdf/enumerator-93.pdf) preserve the previous comparison.
