# How a word can act on its own evaluator

[The 39–40 bit audit](172-minimum.md) needs upper bounds on numerical outputs. We can often get one without knowing whether the output is numerical. Here is a sufficient test for an infinite family, including 39-bit case 281.

```text
000101011000000101101100001101100011010
M = C_n        R v x = x v        K v x = v
X_0 = K M      X_(i+1) b = b X_i (R b)
answer = X_n M
```

Use full β-normalization without η and $C_n=\lambda f x.f^n x$. For every $n\ge2$ this answer has a normal form. Its unshared BLC size is eventually bounded by **one fixed** $F_{\omega^j}$ for some natural j independent of n, using [note 167](167-landmarks.md). The same holds for any successful `word_bound.prove`. A β-normal form can have the wrong shape, and a tail argument says nothing about the prefix. This distinction lets us use the result even on very difficult strict-numeral questions.

## A budget for algorithms that build algorithms

Here is the quantitative principle used throughout the audit. On increasing functions at least successor put

$$
D_0p(x)=p^{[x]}(x),\qquad D_{j+1}p(x)=(D_j^{[x]}p)(x).
$$

The brackets at the second step count operations on a function. With s the successor, $D_js=F_{\omega^j}$. These operators are monotone in p, preserve increasing functions and strictly enlarge them on $x\ge 2$. At larger j a single operation dominates any fixed number of the preceding operations on a sufficiently late tail.

Consider fixed finite recipes on natural-number data. Include lengths, all counters, and the total encoding size of any lists or tuples in the current size bound. We allow elementary operations, tests, composition, finite cases, counted loops, and calls to a fixed finite collection of **first-order** routines. A first-order routine accepts data and returns data. One may also build a new tuple of first-order routines from the old tuple by fixed recipes, and iterate this construction a previously computed number of times. The recipe syntax can nest these operations to any **fixed** depth. A routine can capture old routines. Scratch calculations can use them to build other routines locally. No routine in the tuple takes an arbitrary routine as its input.

**Budget lemma.** If the initial data and the argument are bounded by x and the available calls are bounded by p, then any fixed such recipe admits a bound $D_jp(x)$ for some fixed j on a common tail. Here p is an increasing expansive majorant at least $F_5$. When producing a routine the assertion is pointwise for all future argument bounds at least x. Choose a common majorant for the entire tuple and all retained data. One can charge space and data size together, increasing the fixed index for encoding and copying.

* A fixed elementary calculation fits in some finite number of applications of p, and so does a call to a supplied routine. All elementary coding below can equally use a fixed finite fast-growing row by increasing j.
* Enlarge all subrecipe indices to a common j. A constant number of successive transformations of this joint bound fits in $D_{j+1}p$. If the old joint bound is h and a calculation needs to use a result of size $D_j h(x)$ as its next input, allow one extra transformation. Indeed $D_j(D_jh)(x)\ge (D_j h)^{[2]}(x)$. This pays for moving the argument as well as increasing the bound. Taking maxima, retaining a parameter and forming a tuple cost only fixed additional transformations. For a closure built with enlarged data z, bound its application at $y\ge x$ by running the same estimates with y in place of x, so the bound includes z even when $y<z$.
* For a loop of at most x steps use a fixed number c of transformations per step, including closure construction if the state consists of routines. At any $y\ge x$, $(D_j^{[cx]}p)(y)\le (D_{j+1}^{[c]}p)(y)$ by monotonicity and the definition. Absorb c at the next index. A computed loop count can be evaluated first. Start the loop with an argument bound enlarged to include that count, using the composition rule just given.
* This is structural induction on the **recipe**, independent of how often the recipe is used. In particular a generic step that replaces a routine has a bound uniform in the old routine's majorant. It is essential that the step itself is fixed.

With no external routines start from a fixed finite row. This is bounded on a tail by $D_1s$ and increasing the final index absorbs this initial transformation too. Any fixed program so described therefore has a fixed row bound. Exact ordinals from this argument are deliberately loose. It gives no such conclusion for a loop replacing a **transformer on arbitrary first-order routines**. The hyper-Ackermann example of note 167 uses just that extra operation.

## Hereditary instruction words

A word W is a unary function represented by a finite sequence of these instructions, in execution order.

| Instruction | Effect on x |
|---|---|
| Positive Church numeral $C_m$ | Replace x by its m-fold composition |
| Append v | Replace x by $x\,v$ |
| Constant v | Replace x by v |

Every payload v is itself a word of smaller depth. The empty sequence denotes I. A composition is written with a lambda around the argument. Each word has an abstraction at the head, so a one-copy expansion preserves β equivalence. Depth zero permits only numeral instructions. Otherwise depth is the maximum of one plus the depths of the payloads. Width and all exponents are ordinary finite data.

**Application lemma.** Applying a word A of depth at most d to a word B of depth at most d gives a word of depth at most d. When B has depth below d, the result stays below d. When A contains an append or constant instruction and $d>0$, the result is below d even for B of depth d.

At zero, composition powers just repeat a sequence. At d positive first handle every A on lower inputs. Repetition preserves depth. Constants reset to a lower input. Appending v asks for application of two lower words, covered by the induction hypothesis. For a top-depth input the initial numeral instructions only repeat the word. The first constant resets it. The first append asks for a top word acting on a lower word, just handled. All remaining instructions therefore operate below d.

This proof constructs an evaluator. At each depth first build the lower-input routine using the previous depth, then the unrestricted one using these routines. Each scans a finite sequence and uses explicit repetition. Thus the budget lemma applies even when the working depth depends on previously calculated numbers.

**Reading out the normal form.** A constant instruction discards its entire prefix. After the last such reset compute the remaining suffix on its lower payload by the lemma and normalize that lower representation under the unused binder. If there is no reset, start with a fresh variable. An initial run of numeral instructions gives a positive composition power of it, or the bare variable. An append supplies a normalized lower payload and exposes a neutral head. Subsequent positive powers of a neutral term can be expanded as a lambda with a chain of neutral applications. The next append substitutes a normalized payload for the final variable of that chain. No application of the payload as operator is needed. This is counted copying and lower-depth readout. It also handles a final power with no append. The resulting explicit normal form, including de Bruijn shifts, obeys the same budget lemma.

## The unexpected extra application rule

Write $P=W\to W$, meaning functions taking any word to a word. We have $W\subseteq P$. More surprisingly,

$$
W\ \subseteq\ P\to P.
$$

Give a word an arbitrary first-order routine g realizing a member of P. A prefix of positive numerals just composes g with itself, still in P. A constant resets to a word. An append supplies an actual word v to the current routine and gets a word back. From that point the application lemma suffices. If the word ends before the first append or reset, the result is a first-order routine implemented by counted calls to g. This is a fixed construction on the old routine.

Case 281 now follows directly. If X lies in P and b is a word, then $b\,X$ lies in P and $R\,b$ is a one-instruction word. Hence $b\,X\,(R\,b)$ is a word. The seed belongs to P, and the induction builds one first-order routine per level. Finally M is a word. We do not have to predict the exact shape of a single intermediate numeral.

## A concrete ceiling for 39.281

The general lemma hides the finite exponent j. We can do better for this example. Its full normal form, even measured in unshared bits, is eventually smaller than

$$F_{\omega\cdot 2+1}(n).$$

Here is the accounting. Use explicit word trees and count each node, each instruction and its natural parameters in unary. Allow a size parameter x to bound each operand separately. Fixed tuple manipulations, copying, concatenating a sequence a given number of times, multiplying all the exponents in one word and shifting de Bruijn indices are elementary. Each fits within $F_5(x)$ for sufficiently large x, uniformly in the level. For instance a product of the exponents is at most $x^x$. We bound data sizes, including the expanded output. We do not need a bound on the number of β contractions.

If the available subroutines are bounded by p at least $F_5$, one scan with at most a fixed number of operations per original instruction fits in $D_0^{[2]}p$. Indeed two *calls* of $D_0p$ supply $x+p^{[x]}(x)$ calls of p, more than any fixed multiple of x. The function $D_0(D_0p)$ allows at least those two calls. Track the maximum of the old sizes and all results so that retained operands remain covered.

At depth d use three such scans, in order.

1. For a lower input, scan the operator, using the previous depth for appends.
2. On unrestricted inputs, scan up to the first non-numeral instruction, using the first scan at the same depth there if needed. Finish on lower inputs.
3. For readout, locate the last reset if present and run the lower-input scan on the remaining suffix, followed by lower readout. Without a reset, each append uses one lower readout and each numeral uses explicit copying of a neutral chain. The scan visits the original instructions, even if an intermediate result has become huge.

At depth zero the same budget more than covers repetition and readout. Induction therefore gives the common bound $D_0^{[6(d+1)]}F_5=F_{6d+11}$. At an input size x, depth is at most x. For $z=F_\omega(x)>6x+11$, we have $F_{6d+11}(x)<F_z(z)$. Thus all word operations above fit in $F_\omega^{[2]}(x)$, hence in $p_0=F_{\omega+1}$.

Now bound $X_i$ on word inputs of size at most x, with $x\ge n$ sufficiently large. The constant $X_0$ fits in $p_0$. Suppose $p_i$ suffices for $X_i$. To perform $b\,X_i\,(R\,b)$, the initial numeral instructions of b specify a product m of at most $x^x$ in value. Up to the first reset or append we need only this count. A reset discards the pending calls. An append asks for m successive calls of $X_i$ on its payload. If there is neither, use those m calls on $R\,b$. After the first append or reset the remaining work is a scan by ordinary word operations and the final application. In total at most $c(x^x+x+1)$ calls of $p_i$ suffice for a fixed c, including elementary preparation. Again two calls of $D_0p_i$ suffice since $p_i\ge F_5$. Take $p_{i+1}=D_0^{[2]}p_i$.

Finally put $y=F_\omega(n)$, large enough for the initial word M and for $2n+2$. One more transformation pays for readout after $X_n M$ since $p_n$ already bounds readout. The bit size is bounded by

$$
(D_0^{[2n+2]}F_\omega)(y)
\le (D_1 F_\omega)(y)
\le F_{\omega\cdot 2}^{[2]}(n)
< F_{\omega\cdot 2+1}(n).
$$

This is an upper bound only. The proof never needs an exact prediction of the changing word depths.

## The automatic test

[The interpreter](../word_bound.py) tracks positive numerals of index at least two, I, constants, lambda closures, powers, words, and two sorts of first-order map, on words or on numerals. It recognizes a word by following one occurrence of the argument through an application tree. An occurrence on the right composes with the left word. One on the left appends the right word. Other branches must already be words. At an iterator it checks a class containing the seed and preserved by a symbolic step. It may peel up to two steps because each power has at least two copies. Nested positive powers multiply the hidden counts. Treating a power of an endomorphism as an endomorphism retains the counted-loop implementation. Identity, constants and known abstractions justify the β simplifications in the code.

The optional `eta-word` route in [the dispatcher](../blocks_bound.py) has a narrower conclusion. If the original output is a literal $C_k$, βη confluence identifies its βη normal form with the one from the contracted program. For $k\ne1$, $C_k$ is already η-normal. At one the contracted form is I. Contraction of a β-normal form leaves it β-normal and cannot increase its unshared size. So the word bound suffices for the **conditional** numeral index. We never infer literal Church shape from η.

Run `python3 -m unittest test_ordinal40.Words`. For a direct example run `python3 -c 'import blc,word_bound; print(word_bound.prove(blc.parse("000101011000000101101100001101100011010"))) '`. The algorithms recognize sufficient conditions. The growth proof is mathematical and the tests check the implementation.
