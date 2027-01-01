# 657. A word must pay for its whole normal form

[Prover](../word_budget33.py) · [Frontier driver](../race657.py) · [Outcomes](../results/size652/race32.csv) · [Tests](../test_race657.py)

For a closed P and $M=C_n=\lambda f x.f^{[n]}x$, measure the full β-normal form of $P M$ in unshared BLC bits without η. Admit programs on a cofinite domain. The [first pass](652-size.md) left 673 rows through 32 bits without a size comparison against the higher landmarks. Of these, **85** admit a new full readout using the three algebras of [285](285-word-budget.md). Their sizes are eventually strictly below $F_{\omega^2}(n)$.

The original checker could apply the answer to three more copies of M. That works for bounding a *numerical* answer. It can erase arbitrarily large arguments of a different answer. For example, on input M, the 10-bit program `0000011010` returns $\lambda x.x x$. Probing with M yields a numeral. The direct checker refuses the proof that needs that extra operand.

## Direct readout theorem

If `word_budget33.full_size(P)` returns a family, P normalizes on every input $n\ge2$ and for some fixed positive integer r its size is eventually bounded by $F_{\omega\cdot r}(n)$. This gives the stated strict bound since $F_{\omega^2}(n)=F_{\omega\cdot n}(n)$ with the [chosen fundamental sequences](167-landmarks.md).

The new entry point requires a **closed** source, excludes the two special feed rules, accepts only the word class W at the root before any probes and never uses an external η contraction. Keep the old proofs of [data and map loops](285-word-budget.md#the-boolean-that-controls-the-bound). Here are the extra obligations to justify the stronger conclusion.

* All original data are closed. Words represent abstractions. A map that passes its generic action test exposes a lambda because it takes at least one closed argument to an abstraction. Indeed that successful application forces a weak head, which on a closed term can only be a lambda. Constants, powers and explicit closures expose lambdas as well. Hence the local shortcut for $\lambda x.u\,x$ with x absent from u is justified by β whenever a meaningful tag is returned. Reduce u to a lambda and substitute. An unknown tag has no obligations. The forgotten prefix of an iteration may be arbitrary because the last two steps have been derived with that assumption.
* Shells have exact β representatives $K^{[d]}(\lambda b.K^{[j]}(A b))$ for $K x y=x$ and A identity or a positive numeral. Their product, peeling and composition formulas in 285 use only β on these abstractions. A fresh variable reads the body directly by repeating it the specified number of times.
* For the other two families we need to open a composition on a fresh variable. During readout alone, extend the zero level with **neutral letters**, variable heads with already normalized operands. Preserve the difference between a bare neutral and a composition with its own binder, even of length one. This is the [readout convention of 654](654-positive.md#words-with-exact-readout). At zero, a numeral repeats the word, identity preserves it, and a neutral appends the normalized operand. On a fresh variable the current word always remains a composition of neutrals, whose readout just nests variable heads. Thus both arbitrary zero-level application and readout are available.
* A positive right-operand letter or marked letter stores its body and lower words. A composition letter stores the list for $\lambda a b.u_1(\cdots(u_k b))$ with entries a or lower words. The representations perform substitutions and concatenations by β. When a unary body consists of static operators composed on its parameter, keep the composition binder. A single static operator with a neutral head would otherwise lose its expansion. Constants likewise retain the unused binder. In the closed computation no neutral has been introduced, so the exact zero-level category test in the right-operand family is unchanged.

**Induction at height d.** For either family first evaluate any word through height d on arguments strictly lower than d. Each step stays lower. The letter body uses only the evaluator below d since all of its ingredients are lower. Repetition and composition preserve that bound. A neutral needs the lower readout to append its argument. This constructs readout at height d by taking the argument fresh, normalizing the lower result and restoring the binder.

Now allow operands of height d. For right-operand words the argument of [285](285-word-budget.md#right-operands) gives height **at most** the right height. Order the calls by the sorted pair of heights. Each application in the body has at least one child ending in a captured lower word. A neutral operator on a height-d operand can now use the readout just proved. This is the only new base operation. For marked words process operators in increasing height at fixed d. A subtree marked 2 may retain d. A call with such a right child uses a lower static left operator, already available. Right children of mark 0 or 1 are lower and use the first pass. A neutral consumes its operand by the new readout and returns height zero. The composition letter builds a list directly. This proves closure for all readout calls. Only original closed words need act on suspended maps.

Readout adds a fixed number of scans per height to the [cost induction](285-word-budget.md#charging-for-data-operations). Count all copies, unary counters and normalized operands. A scan on the original list with a bounded number of earlier calls per letter costs a fixed number of successor rows. This holds for the new neutral case too. Quadratically many stages in the height still suffice. A height at most the initial data size x therefore fits below $F_{\omega+1}(x)$ eventually. The final closed syntax costs at most a quadratic overhead in nodes for unary indices. The fixed number of map-loop constructions of 285 now gives some fixed $F_{\omega\cdot r}$ including printing. This is a handwritten upper bound, with no bound on r uniform in P.

## The next two queues

| Exact bits | Input queue | Infinite failures | Primitive recursive | Below $F_{\omega^2}$ by words | J | Still open here |
|---:|---:|---:|---:|---:|---:|---:|
| 30 | 62 | 6 | 0 | 7 | 0 | 49 |
| 31 | 168 | 6 | 0 | 25 | 0 | 137 |
| 32 | 443 | 30 | 1 | 53 | 1 | 358 |

Of the 42 exclusions, 26 diverge on the entire large even progression by [the demand test](284-small.md) with cap six, period two and mode eight, applied at the root. A single infinite progression suffices. Another 16 fail full normalization on every input from five by [tail control flow](30-six-inputs.md). One succeeds by the [passive test](656-early.md). The word successes split into 54 marked, five right and 26 shell. All tests are on the source or a verified forward β reduct.

* **For $F_{\omega^2}$**, [J](655-witnesses.md) is also below the target, since even its larger bound uses fewer than n Ackermann calls from $n+1$ on a tail. This leaves **544** to check. Of these, 11 already have archived totality proofs.
* **For a pointwise challenge to J**, retain the 85 word successes too. This leaves **629** other sources. All the upper bounds through 29, and the primitive recursive and double-diagonal ceilings of the first pass, fall below J eventually. Its odd tail alone beats the double diagonal at the same input and its even tail is larger still.

A queue records unresolved comparisons in this replay. It includes sources whose eligibility has yet to be established. The old numerical record of J does not settle the pointwise championship.

Run `python3 -B size652.py` then `python3 -B race657.py` and `python3 -B -m unittest test_race657`. The [CSV](../results/size652/race32.csv) carries source, original domain status, conclusion, proof rule and representative. A timeout or failed search supplies no conclusion.
