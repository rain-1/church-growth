# Which call must the evaluator make next?

[Rows 338 and 342](../results/demand-race.csv) look like a test of two very different clocks. At input three their clocks read 9 and 27. In both cases the calculation fails already at level three. A proof of this fact takes four finite application rules and two steps to a repeated demand.

[`power_demand.py`](../power_demand.py) discovers such proofs. It has no list of winning sources or loops. The difficult part is determining **which unfinished calls have to return**. In particular a Church numeral can hide an unfinished calculation under a lambda.

## Problem and convention

Let $C_n=\lambda f x.f^{[n]}x$, $M=C_n$, $I=\lambda x.x$. A strict program returns a literal Church numeral in full β-normal form at every input from zero, without η. A single failure suffices. Here we prove the stronger negative fact that at a specified input deterministic call-by-name evaluation never exposes the first lambda. A trailing argument list, however long, cannot rescue that call.

Read a tower
$$
X_0=S,\qquad X_{i+1}b=E(X_i,b,M)
$$
where E has b as the head of its application spine. The seed can be I or a numeral computed by an application tree over M. The height is a product of the indices of similar trees, coming from a nest of Church iterators. We look at the first operand after this tower, again I or a numerical tree. Try the source and a forward β reduct. The basic prover takes $n\ge2$.

## One table, two kinds of reasoning

Fix parity and a height bound H. Use tags N for every numeral with index at least two of that parity, I, the individual levels $X_i$ for $1\le i\le H$, and $X_i^{[p]}$ for a composition power with count at least two of that parity. Repeated occurrences of p need not agree. Use explicit abstraction representatives for the levels. Each has a strictly demanded argument since its body has that argument at the head. All its positive composition powers inherit strict demand. I has the same property. N does not.

A table cell $(i,y)$ asks for one application $X_i y$. The first pass collects **finite** reductions, each uniform in all represented operands.

* Substitute the previous level, the operand and M into the body. Variables, applications and literal I suffice. Unsupported expressions stop that derivation.
* I returns the operand. A numeral on I gives I, on another numeral gives a numeral by $C_p C_q=C_{q^p}$, and on a level or its power gives a power, multiplying counts. Parity is preserved.
* A single positive level needs an already proved cell. For a long power take two steps in the even class or three in the odd class. Then take two more steps from the resulting tag and require the same tag. The last two steps certify a uniform invariant for every further pair, even if the actual numbers change.

Add only completed cells, and repeat until no new ones can be added. Each entry has a finite derivation using earlier entries only. These rules realize forward β reductions. For instance a numeral applied to a composition power reduces to its expanded power by substitution under the fresh binder. One may pre-expand any required occurrence of the tower to its explicit levels in finitely many β steps.

## Using the unfinished rows

Unfold an unproved cell again. A missing child can give a directed edge, with three safeguards.

1. An unfinished operator is demanded. If the operator has already reduced to a value tag, its unfinished operand is demanded only for I or a positive level or power. Suppress the edge for a numerical operator. Indeed $C_2\,\Omega$ can expose a lambda.
2. While executing a power, each call in its guaranteed prefix is demanded. All remaining copies are strict. A missing call during the **two extra steps** gives no edge. The actual count might have stopped before those steps.
3. An unsupported step supplies no evidence. The checker refuses to fill a missing result with an inductive promise.

Every retained edge spends at least one actual head contraction in the parent, then reaches a child application in a demanding context. On a convergent term, a forward β reduction anywhere cannot increase the number of deterministic weak-head contractions left. This is the [residual lemma of note 250](250-escape.md). Dropping an outer strict action or trailing operands cannot increase the length either. Thus a terminating instance at the parent would yield a terminating instance at the child with strictly smaller head length.

Consequently any path to a repeated cell certifies divergence. Concrete exponents can change around the cycle. Uniformity lets us follow it again, and a strictly decreasing infinite sequence of natural head lengths is impossible. The checker slices away unused successful cells, replays the remaining facts in order, and checks every edge and the repeated endpoint from scratch. The resulting CSV records both parts.

## Why a small height suffices

For propagation the code requires the prefix $(b^{[r]}X_{i-1})\,b$ with $r\ge1$ and allows further operands. On $b=C_p$ this reduces to $X_{i-1}^{[p^r]} b$, with those further operands still pending. On I it gives $X_{i-1}I$. For $i\ge2$ either result demands $X_{i-1} b$. Thus a divergent cell with this argument at a fixed positive height excludes all higher heights. If the prefix check fails the proof must concern the exact height. Capped clock arithmetic suffices, since all counts are positive. Exhausting the height or witness budget means unknown.

## What the search found

For $G a b=b\,a\,b\,a$ take seed M and write $A=X_1$, $B=X_2$. At odd inputs at least three, with P a long odd power of A, the whole positive part of the proof is
$$
A N\in N,\qquad A A\in N,\qquad B N\in P,\qquad B P\in N.
$$
The path is $X_3 N\to A B\to A B$. The first edge uses the alternation of B on N and P. The second uses $A B=B M B M$ and $B M\in P$. No index ever has to be expanded.

| Bits and row | Witness | Height used | Finite cells | Edges including the return |
|---|---:|---:|---:|---:|
| 42.338 and 42.342, each | 3 | 3 | 4 | 2 |
| 42.332 | 6 | 5 | 12 | 4 |
| 44.747 | 2 | 3 | 4 | 2 |
| 44.1749 | 6 | 5 | 11 | 4 |

For the first two programs there is a separate **even** proof at height five, with nine finite cells and five edges. These are measurements of the proofs found, without a claim of minimality. [The family proof](271-clock.md) explains the parity difference and gives the exact domains.

```sh
python3 power_demand.py 000101010110011000000101011011010110101010
python3 -m unittest test_power_demand.Power.test_failed_certificates test_power_demand.Power.test_thresholds
```

The replay checker shares the elementary evaluator with the search. Tests include false paths, missing facts, a change of parity, and a mandatory third step that becomes speculative for even powers. The soundness argument is handwritten.
