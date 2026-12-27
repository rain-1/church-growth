# A block can take a whole evaluator as its argument

The [instruction words](169-words.md) could act on their own maps but had only one occurrence of the argument. The [marked blocks](170-blocks.md) allowed duplication. We can combine the two rules.

For $M=C_n=\lambda f x.f^{[n]}x$, $n\ge2$, a successful [`word_bound.conditional`](../word_bound.py) bounds every literal numerical answer $P M=C_k$ eventually by some fixed $F_{\omega^j}(n)$. Use full β-normalization without η and [these fundamental sequences](167-landmarks.md). This is an upper bound on k, with no assertion that a numerical answer exists. For example, 42-bit row 96 is

```text
000101011010000101101100000011011000001110
λm. m m (λa. a m (λb c. c b)) (λa b. m)
```

The repeated action uses both a static numeral and a block that reverses application. The new checker succeeds even though literal numericality is still open.

## Data

Let B consist of nonempty finite compositions of letters. Composition is in execution order. Each letter exposes an abstraction, so a singleton and its unary expansion are β-equivalent. Height is the maximum letter height. At height zero allow I and numerals with index at least two. At positive height i allow constants $K v$ with v a lower word and the following letters $\lambda b.E$.

Mark every maximal b-independent part of E with 0, after proving it denotes a word below i. Give b mark 2. At a dependent application with right mark 2 require left mark 0 and return 2. Every other dependent application returns 1. Require root 1 for a positive-height letter. A root 2 is already a composition of static words acting on b, possibly just I. It needs no new letter. Heights are computed on the actual finite representations after inserting the static parameters. A previously computed static word can have arbitrary height.

## Acting on data

Application stays in B. For inputs up to height d, applying to an operand below d stays below d. A word with a positive-height letter also sends a top operand below d.

At zero the result follows from repeating words or doing nothing. Induct on d. First scan on a lower operand. A constant resets to a lower word. A positive-height letter has only lower ingredients once its argument is lower, so its body uses the preceding height evaluator. Composition powers repeat by concatenation and preserve the bound.

For an operand at d, construct the actions in increasing operator height i. At zero just repeat or retain the operand. At positive i, marks 0, 1, 2 in a letter body respectively imply height below i, below d, at most d. With right mark 2 the operator is static and its smaller i has already been handled. With right mark 0 or 1 use the lower-operand scan. The result at root 1 is lower, and all later letters keep it lower. This proves the claims and constructs the evaluator by two nested height loops, finite body evaluation and sequence scans.

## Acting on a map

Let $P=B\to B$ mean maps realized by first-order routines on these data and respecting application up to β equivalence. Then
$$
B\subseteq P,\qquad B\subseteq P\to P.
$$

Fix an arbitrary such g. While scanning a word on g keep either B data or a suspended positive composition power $g^{[r]}$, represented by its count and access to the fixed g. I preserves that state. A numeral repeats a word or multiplies a suspension count. A constant resets to data.

For a marked letter on a suspension, use induction on the operator height. Marks 0 and 1 return data. Mark 2 can give either state. Indeed a right mark 2 has a lower static left operator, already handled on suspensions by induction and on data by ordinary application. Any other right mark yields data, so either apply a word or call g a counted number of times. This proves the claim at root 1. A composition uses a finite scan. At exit a word acts by the data evaluator, and a remaining suspension acts by repeating g.

The construction uses g as a captured routine. Building this action on g is a fixed recipe, and the result takes ordinary data. This detail matters when the argument itself is produced by iteration. The proof does not authorize an iteration whose state is a transformer on arbitrary maps.

## The finite derivation and readout

In [the implementation](../word_bound.py) `N` is a numeral of index at least two, `W` denotes B, and `AN` and `AW` are maps on N and B. An abstraction with known body and captures can be specialized by application. A constant ignores its operand. A numeral on a map composes it by a counted loop. On a power it multiplies the actual count, retaining just the same abstract tag. On another operand it creates a power. A power can peel up to two applications, guaranteed by its lower bound. If a resulting state fits a proposed invariant and the repeated operator carries the whole invariant into itself, the remaining count uses that fixed step. The only possible loop states here are data or first-order routines. Tests of map membership apply to a generic argument, so they too supply a uniform step. Resource failure yields no proof.

Try the answer directly and with one or two further M operands. Once a word is reached, append M at most its height many additional times to reach height zero by the lower-operand result. A height-zero word is I or a numeral with computable index, obtained by multiplying the numeral indices in the composition. If the original index was at least two, every probe replaces it by $n^k\ge k$. The result bounds the original k. All these operations fit [the fixed recipe lemma](169-words.md). For zero and one the constant one suffices.

The external `eta-marked-map` route contracts η on the source first. All probe calls remain βη-equivalent. A numeral of index at least two is βη-normal, so at height zero confluence still forces its exact index. This route cannot establish literal numericality of the source. The direct evaluator's local contraction $\lambda x.v x=v$ uses β alone when the represented v already exposes a lambda.

```sh
python3 record_race.py --bound 000101011010000101101100000011011000001110
python3 -m unittest test_record_race.Rules test_ordinal40.Words
```

The older `word_bound.prove` continues to use the one-hole test and whole-normal-form readout from note 169. The new proof does not supply that stronger readout.
