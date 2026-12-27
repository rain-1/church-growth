# A growing history with only three application routines per level

These three 42-bit programs have open strict status. Nevertheless we can prove that none can win the [eventual race](267-record-race.md). Take full β-normalization without η on $M=C_n=\lambda f x.f^{[n]}x$. For $n\ge2$ every answer that is a literal $C_k$ has k eventually below a fixed $F_{\omega^j}(n)$ in [our convention](167-landmarks.md).

```text
319   000101010110000001110000111001101110101010
322   000101010110000001110000101110101110101010
331   000101010110000001010111000110110110101010
```

Write $u[v]_r$ for r successive trailing v operands, and $u^{[r]}$ for composition. In all three rows start at $X_0=M$ and return $X_n M M$. Their updates are

$$
\begin{aligned}
319\quad X_{i+1}b &= X_i(\lambda c.b(c X_i)),\\
322\quad X_{i+1}b &= X_i(\lambda c.b c X_i),\\
331\quad X_{i+1}b &= X_i(K b) X_i X_i,\qquad K b c=b.
\end{aligned}
$$

The [recognizer](../record_bound.py) allows clocks made by nesting numerical iterators around a step. Their counts multiply. Clock leaves, seed and final operands may be arbitrary application trees of M. These are positive numerals of index at least two by $C_p C_q=C_{q^p}$. Their indices are computed by fixed arithmetic recipes.

## Putting the history on either side of an argument

Let $X_0=C_p$ and fix $r,s\ge0$. Use the common update
$$
X_{i+1}b=X_i(\lambda c.(b(c[X_i]_r))[X_i]_s).
$$

For a fixed height h, use nonempty composition words $W_h$ with letters

* arbitrary Church numerals of index at least two,
* $X_1,\ldots,X_h$,
* the operations $A_j(c)=c X_j$ for $0\le j<h$.

All letters expose a lambda. A word applied to a word can be evaluated letter by letter. For the letter $X_i$ acting on B, first surround B in execution order with r copies of $A_{i-1}$ before it and s after it. Do the same at indices $i-2,\ldots,0$. Finally repeat this sequence p times. This is just the displayed equation unrolled down to $X_0$. An ordinary numeral also repeats a sequence. The only challenging instruction is $A_j$ on B. It asks for **B as an operator** acting on $X_j$.

**Application lemma.** $W_h$ is closed under application. At zero this is composition of numeral actions. At height h positive, build three routines in this order.

1. An operator with no letter $X_h$ acting on a lower word in $W_{h-1}$ stays lower. The $X_i$ letters insert only appends at indices at most $h-2$. Even $A_{h-1}$ calls the preceding height evaluator on two lower words.
2. An arbitrary operator acting on a lower word never creates a letter $X_h$. The $X_h$ instruction itself inserts only append letters around the current word. Whenever an append calls the current word on $X_j$, routine 1 applies. It returns a lower word.
3. For an arbitrary operand, use routine 2 at every append. Its result has no $X_h$ and in particular belongs to $W_h$. All other letter actions preserve $W_h$ directly.

This mutual dependence has a fixed order even when h is enormous. Execute the three scans with earlier routines captured, repeating the construction h times. Sequences, heights and powers are data. The [first-order budget lemma](169-words.md) applies.

Two extra M operands lower h by at least one, first by routine 2, then by routine 1. Thus $2h$ probes suffice to reach a numerical word, where the composition index is the product of its letter indices. If the original result was $C_k$ with $k\ge2$, each probe increases or preserves the index by $k\mapsto n^k$. This bounds k without deciding the original shape. Zero and one need only a constant.

## Throwing away a moving prefix

For $1\le r\le l$ take $X_{i+1}b=X_i(K^{[r]}b)[X_i]_l$. Unrolling gives
$$
X_i b=(C_p(K^{[ri]}b))[X_0]_l\cdots[X_{i-1}]_l.
$$
For $i>0$ the operand of $C_p$ is a constant function. A positive composition power of a constant function is itself up to β. The first ri trailing arguments are discarded. What remains is b followed by exactly $(l-r)i$ entries from the end of the history. In particular row 331 retains the last half, cutting through a group of copies at odd i.

Each new $X_i$ is now a sequence of instructions to append earlier words, with the empty sequence giving I. This is precisely [the hereditary word evaluator](169-words.md). Construct the history by a counted loop and apply the final operands by that evaluator. Its normal-form bound implies the stated index bound.

```sh
python3 record_race.py --bound 000101010110000001110000111001101110101010
python3 -m unittest test_record_race.Rules.test_histories
```

The order of application is essential. For example, rows 321 and 323 put c at the head and pass b **to** it. Their step does not insert a fixed sequence of append instructions around b, so neither conclusion follows from this argument.
