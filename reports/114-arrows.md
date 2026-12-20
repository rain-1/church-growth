# Case 18 and two levels of functions

[Case 18](../results/cases41.csv) is `00010101011000000001010110111011010101010`. Write M = Cₙ, where Cₙ f x = fⁿ x. The program builds

    X₀ = M
    Xᵢ₊₁ a b = b Xᵢ a b
    answer = Xₙ M M.

**Theorem.** For n ≥ 2, any height i and any two Church numerals U and V of indices at least two, Xᵢ U V has a full β-normal form equal to a Church numeral of index at least two. The original program is numerical on every input, including zero and one. No η rule is used.

## The proof fits in three lines

Let N consist of closed terms β-convertible to numerals of index at least two. Write P = N → N and T = P → P, where A → B means that every application to a member of A lies in B. No normalization on other arguments is required.

1. Every member of N belongs to P by Cₐ Cᵦ = C_(b^a). It belongs to T too, since an iteration of a function preserving N still preserves N.
2. Suppose Xᵢ belongs to T, a to P and b to N. Then b Xᵢ belongs to T, since b iterates Xᵢ. Hence b Xᵢ a belongs to P and b Xᵢ a b belongs to N.
3. This proves Xᵢ₊₁ belongs to T, starting with X₀ in T. Apply the result to U in P and V in N. The two small program inputs pass by direct reduction.

Step 2 works for **any** b in N. An induction checking only a = b = M misses the crucial intermediate function b Xᵢ a. Swapping the two argument roles breaks the proof and changes the answer dramatically in [case 19](115-spine.md).

## Automatic search

[arrows41.py](../arrows41.py) runs the term with symbolic N, closures, constant functions, I, K, self-application, an unrestricted unknown and powers. At a power it seeks a class D containing the current seed and preserved by the operator. Candidates include N, P, T, T → T, I, K N and C₀ = K I. The separate [right argument rule](116-right.md) adds one more class.

The arrow test applies a closure once to a symbolic member of its domain. For an abstract arrow used in operator position, it checks that the actual operand satisfies the required domain and returns the promised codomain. Every use is therefore justified by ordinary implication. A power of a constant function is the same constant function for any positive count. A numeral on a power multiplies its length, preserving the lower bound two and, in a parity branch, the parity of n. A numeral on an endomorphism preserves its type. These are the only properties required of iteration counts.

The search can unfold up to two iterations first. It may also check preservation by a pair of steps when the number remaining is even. Each accepted symbolic result must be N or C₀. Every attempt at universal numericality also checks inputs zero and one on the original program. Failed proofs and resource limits give no information. The proof does not estimate the index of the resulting numeral.

Run `python3 -m unittest test_round12.Mathematics.test_pair` and `python3 round12.py`. The ledger parameter for `arrow` and `right` records whether separate input parities were needed.
