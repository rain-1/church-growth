# 8 · Prove evaluation finite before solving its tables

[Guide](README.md) · [Tables and offset variant](../../stages41.py) · [Stage lemma](../130-stages.md) · [Shared offsets](../131-offsets.md)

**Claim.** For a restricted grammar of programs building functions from earlier functions, the prover can establish literal numericality even when a step uses its argument twice. Two logically distinct ingredients are essential. A structural induction proves that applications have finite derivations. A finite table then bounds their possible results.

## Recognize the safe use of duplication

Case 86, M = Cₙ and K a b = a, has

    X₀ = M
    Xᵢ₊₁ b = Xᵢ (b (b (K Xᵢ)))
    answer = Xₙ M M.

Factor a numerical tower into counts, step and seed. Retain the enclosing application context as the final consumer. Parse terms as applications, I, input numeral, earlier state, current operand b, constant wrappers and local definitions. A nested definition may capture older states and cannot capture an enclosing operand b. Order independent nested definitions before their users.

Track the path on which b occurs in each body. If both children of an application depend on b, require a block bʲ u with j positive and u independent of b. This includes b (b (K Xᵢ)) above. It excludes b b and two independent uses merged later.

## Termination lemma

At stage zero allow numerals of index at least two and I. At every stage allow arbitrary finite K wrappers. At higher stages add permitted definitions over earlier values and all their positive composition powers. Values may contain unevaluated abstraction bodies. We first prove closure of the **outer representation** under application.

Induct on the highest stage h. The base follows from numeral exponentiation, identity and constant application. A new unwrapped operator at h acting on a lower argument produces only lower values, by evaluation of its body using the previous induction. Repetitions stay lower. Any operator through h on a lower argument stays through h, since a wrapper might expose its stored value at h.

Now allow arguments through h and process operator stages i in increasing order. In the block bʲ u, a lower b stays below h on the lower seed. A new unwrapped b acts on lower arguments by the preceding paragraph. A wrapped b simply returns its stored value each time. Along the remaining path, an independent right operand is lower, while an independent left operator has stage below i and the inner induction applies. Constant wrapping is harmless. This proves one application, hence every finite number of applications. Numerals acting on definitions form powers. Finite derivations are now available independently of any table cycle.

## Build the smallest sets reached by the chosen rules

Separate input residues modulo m. For the ordinary table, store heights below c exactly, then h as c+((h−c) mod p) with p dividing m. A reference to the predecessor at tag c must query **both** c−1 and c+p−1. Other positive tags have one predecessor. A closure contains its height, body, and either a single-use marker or a multiplicity residue. Numerals retain an index residue and common lower bound. Identity and constant application remain exact.

Create entries on demand for state levels, operator-operand pairs and the output. Each begins empty. When an entry reads another, register a dependency. Compute all combinations of possible child results. Union new answers into the entry and schedule its readers on growth. A numerical power with multiplicity residue r and lower bound k starts with

    L = k + ((r−k) mod m)

applications. Include their results and close under m further applications from every result already included. This covers all lengths L+jm by induction on j. Reschedule the entry itself as necessary. Numerical application uses [modular exponentiation](04-dag.md).

When the queue empties, induct on the finite concrete derivations above. Every real result appears in the corresponding set because all required transfers have been made. Require a nonempty output consisting solely of numerical tags or K I. A fourth stored wrapper, more than 24 outputs in an entry or an exhausted schedule leaves the attempt inconclusive.

## Keep the difference between two heights

In case 83, Xᵢ₊₁ b = Xᵢ (b Aᵢ) with Aᵢ b = b Xᵢ. Notice Aᵢ Aⱼ = Xᵢ Xⱼ. Reducing the two heights independently modulo two can destroy adjacency. The offset variant uses a single moving parameter t ≥ 0 in a request, for example (10+2t,9+2t). Subtract a common multiple of the period until the smallest moving offset is at the cutoff or within one period above it. This broadens the represented set.

Split each request into t = 0, making every moving height exact simultaneously, and t ≥ 1, shifting every offset by one period and expanding the body with a fresh nonnegative parameter. Export only fixed-height answers. This prevents a caller from accidentally interpreting an answer under the wrong parameter. Cap the span at 24. [Note 131](../131-offsets.md) shows that the resulting proof even retains the output index modulo twelve.

```python
import blc, stages41, round6

for bits, relative in [
    ("00010101011000000111001100110001110101010", 0),
    ("00010101011000000111001100001101110101010", 1),
]:
    f = blc.parse(bits)
    k, (j, rel, mod, period) = stages41.decide(f)
    assert rel == relative and all(round6.point(f, i) for i in range(k))
    assert stages41.proof(list(stages41.shapes(f))[j], k, (rel, mod, period))
```

The discovery schedule tries ordinary and relative tables at minimum four, modulus two, period two, then relative tables at minimum eight, modulus twelve, period two. Each residue has a 2,600-expansion limit. The prefix checks complete the universal proof. They cannot rescue a missing residue.
