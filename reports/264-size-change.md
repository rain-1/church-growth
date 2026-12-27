# How two unbounded heights give a fixed growth bound

The [return-table prover](223-return-tables.md) follows recursive calls. A call may increase the height of its operator or its operand. Its proof of termination does not give a maximum height in advance. Can we still rule out a record?

**Yes, for these tables.** On Church inputs $M=C_n=\lambda f x.f^{[n]}x$, $n\ge2$, take a fixed closed program P. Suppose [`sct`](../record_bound.py) succeeds with k additional M operands. Whenever $P M$ has a literal Church numeral $C_u$ as its full β-normal form, u is eventually bounded by $F_{\omega^j}(n)$ for some fixed finite j depending on the proof. Use [the convention of note 167](167-landmarks.md), without η. No strictness assumption is needed on inputs where the answer is not a numeral.

The proof translates a size-change derivation into a calculation by counted loops. It does not estimate the number of normal-order steps.

## A property of every finite path

Use the concrete evaluator, finite call cells and sound edge matrices of [note 223](223-return-tables.md). An application cell with a closure or power operator has two actual heights a and b. Its size vector is $(a,b,\max(a,b))$. A matrix gives weak or strict upper bounds on child coordinates by parent coordinates. An unknown entry gives no constraint. Composition propagates these inequalities. Every nonempty path from a cell back to itself whose matrix is idempotent has a strict diagonal entry, by the test in [`terminating`](../positive42.py).

**Claim.** Along a nested chain of concrete calls, two visits to the same cell cannot have $(a',b')\ge(a,b)$ coordinatewise, with the primed visit later.

Suppose they did. Let A be the composed matrix of that segment. The later maximum is at least the earlier maximum too. Replace the child vector by the smaller original vector. All upper bounds, including the strict ones, still hold. Thus A relates the original vector to itself. So does every positive power of A, by composing that very relation. The finite sequence of distinct powers eventually repeats. Take an exponent past the start of periodicity divisible by the period. Its power agrees with its square. This idempotent has a strict diagonal, impossible on equal vectors.

This is stronger information about a finite path than the bare assertion that the evaluator terminates.

## The remaining possible calls fit in boxes

Maintain a finite list for each cell. Each box in its list has two axes, each either fixed to a particular natural number or free to take any value. Initially give each cell one completely free box. On entering a cell at $(a,b)$ choose any box containing it.

* Delete that box.
* If the first axis was free, add a copy for each fixed first coordinate $0,\ldots,a-1$ with the second axis unchanged.
* Do the same for the second axis using $0,\ldots,b-1$ and the original first axis.

Overlap is harmless. By the claim, every future visit on this path that relied on the deleted box has at least one strictly smaller coordinate. That coordinate was free, so a replacement covers the visit. Other boxes are untouched. For example, entering at $(2,3)$ in an empty history leaves two vertical lines and three horizontal lines. A later point on one such line can replace that line only by finitely many points.

The triple of **total numbers of planes, lines and points**, in that order, decreases lexicographically on every call. Siblings each receive the parent's residual lists. They do not inherit one another's exclusions. All box manipulations are elementary operations on data.

## Turning the order into a budget

Use [the budget lemma of note 169](169-words.md). It allows fixed recipes that build first-order routines by counted iteration. A routine takes data and returns data. It may close over earlier routines. Here is why the decreasing triple suffices even when its smaller coordinates can be reset arbitrarily high.

Build a dispatcher through first coordinate d by d+1 replacements, starting with a dummy for the empty range. At stage i, calls with first coordinate below i use the captured earlier dispatcher. At i itself, read the second coordinate from the actual lists and build the analogous dispatcher for it on demand. At fixed first and second coordinates do the same for the third. The innermost step executes the cell body. A recursive edge goes to one of the three captured earlier dispatchers according to the first coordinate that decreased. All other branches, including unavailable boxes, may use a dummy default outside the proved invariant. This construction has three fixed layers of routine building. No routine accepts a new function as a parameter.

The data passed are the lists, the cell and the actual concrete values, including all captured environments and integer indices. Finite body syntax, tests, copying and numerical arithmetic are fixed recipes. A power executes a counted loop on its exact exponent. Each call of its base is a child. The prefix used to justify the height summary in note 223 is a proof device, so the evaluator needs no recursive edge to its own power cell for that prefix. Top-level evaluation is another finite body with fresh initial lists. This reconstructs the exact result within the budget lemma, even if tag information alone retained only residues.

## Reading an answer indirectly

The code checks every residue and accepts only numerical outputs, I, or $K I=C_0$ from the probed call. If the original index $u\ge2$, each additional operand replaces it by $n^u\ge u$. The probed output must then have the corresponding explicit numerical index by β confluence. Zero and one need only the constant bound one. For a strict program an increasing eventual majorant absorbs the finite prefix, so it bounds the running record too.

For example, row 335 has source `000101010110000110000001110011011110101010`. The available configurations fail on its direct output. One extra operand works, with 53 application cells summed over the two residues. [Note 269](269-erasure.md) separately settles the literal shape. A proof with a probe alone would not have settled it.

```sh
python3 record_race.py --bound 000101010110000110000001110011011110101010
python3 -m unittest test_record_race.Rules.test_probing test_positive42
```

This is a hand translation for this concrete machine, conditional on the soundness of the finite return and size-change rules. An arbitrary terminating interpreter could have far more expensive primitives. Changing the machine would require checking those primitives again.
