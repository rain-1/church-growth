# Case 9 and the constant probe

Case 9 from the [original 359](../results/round6.csv) is

    00010101010110000001011101011010100011010

Write M = Cₙ, K a b = a and

    T₀ = M
    Tᵢ₊₁ b = Tᵢ b Tᵢ
    answer = Tₙ M (K M) M.

**Theorem.** For n ≥ 2 and *every* positive height i, Tᵢ M (K M) M has a full β-normal form equal to a Church numeral. With inputs zero and one checked separately this proves numericality on the entire domain. We use no η rule.

The surprise is what the middle argument does. [The same tower without it](81-squares.md) fails at input five. Inserting K M makes the final argument sufficient at *all* heights.

## The small table inside a huge computation

Use N for any numeral with index at least two and of n's parity. Pⱼ is a composition power of a positive-level T with index in height class j. Its repetition count is at least two with the same parity. The columns 1 through 6 are exact heights. Columns 7 through 10 stand for all heights at least seven, wrapped around every four levels. The symbol C stands for K N.

| Input | Expression | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| even | Tᵢ M | N | P₁ | N | P₃ | P₂ | P₁ | N | P₇ | P₂ | P₁ |
| even | then K M | C | N | C | N | P₁ | N | C | N | P₁ | N |
| odd | Tᵢ M | N | P₁ | N | P₃ | P₂ | P₁ | N | P₇ | N | P₉ |
| odd | then K M | C | N | C | N | P₁ | N | C | N | C | N |

Only three possibilities remain before the last M. A constant returns its numeral. A numeral raises an index to a power. Finally T₁ b = b iterated n times on M, so T₁ and every positive power of it preserve numericality on numerical arguments. That proves the final column of the calculation once the table is justified.

The most revealing cell is height five. T₅ M is a power of T₂. Feeding K M gives a power of T₁. If we had fed M instead, a power of T₁ would have been the **final** result. Such a power applied to a fresh letter has that letter at its head and cannot supply the second binder. The new program gives it one more argument.

## Why the table closes

[levels41.py](../levels41.py) generalizes the [earlier table](81-squares.md) to steps which create new closures and use constant wrappers. The proof needs two parts. A finite table closed under reductions would give no termination guarantee by itself.

At height zero admit N, I, arbitrary finite stacks of constant wrappers, and for rejection tests a neutral headed by a fresh letter and its positive composition powers. At stage h add the new abstractions produced by the step, with their previous state from below h, and their powers. Allow wrappers around these too. The new abstractions have bodies built from application, earlier values, constants, and **at most one occurrence of the argument**. Multiple occurrences of the previous state are allowed. The implementation permits several new abstractions at a stage but no nesting of two new argument binders. It distinguishes a wrapper K v from the function K itself.

Prove closure under application by induction on the maximum available stage h.

1. The base follows from numeral exponentiation, iteration of I and constant functions, and the neutral head rule. At any positive stage, applying a new abstraction to a lower value uses only lower values in its body. The result is lower too, including after any positive number of iterations.
2. Now every value through h can act on a lower argument, staying at most at h. In particular removing a constant wrapper may expose a value of height h.
3. Prove that operators of stage i can act on arbitrary arguments through h, in increasing order of i from zero through h. A numeral on a new function simply forms a power. An abstraction of stage i has a single path from the incoming argument to the root of its body. All side branches evaluate below i. When the path goes through the **left** of an application, its right operand is lower, covered by step 2. When it goes through the **right**, the operator is below i and the inner induction applies. Wrapping a value is harmless. This proves closure for one application and then for every finite power.

This weaker conclusion, staying within h rather than always falling below h, is what admits wrappers. Each actual computation now has a finite derivation which the abstract rules can follow.

## From the induction to a decision procedure

The prover records the possible previous states at each height tag, which abstraction was built there, whether it is a single copy or a power, and a capped number of outer wrappers. At the cap a pop can either stay at the cap or fall one below it. A power starts with two copies for even inputs or three for odd inputs, then admits any number of additional pairs. At the first circular height tag both the exact and circular predecessors are allowed. New results and demanded application entries are added until a full pass adds nothing. Every actual finite derivation is included by induction on that derivation. Resource limits yield no verdict.

For generated clocks, nested numerical iterators multiply their counts. Above the cutoff the chosen period divides four. Every non-leaf application tree of M has index zero modulo four for even n and n modulo four for odd n. This follows by exponentiation with exponent at least two, odd for odd input. Thus the finite representatives in `decide` cover the whole tail. For the stronger theorem here we directly checked every height tag for both parities.

A positive test requires only numeral tags, including K I for zero. A rejection requires a neutral head after applying the result to a fresh letter. It proves failure of numericality without implying divergence. This is a shape proof, with no claimed growth placement for case 9.

Run `python3 -m unittest test_round11.Mathematics.test_nine test_round11.Mathematics.test_clock`. The all-height check builds 138 demanded application entries for even n and 135 for odd n. These are sizes of this proof search, not minimal proof sizes. The [round 11 ledger](../results/round11.csv) records the zero-based choice of tower, cutoff, period and wrapper cap for each levels proof.
