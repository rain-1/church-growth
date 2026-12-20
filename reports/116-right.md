# The right argument determines the result

Twelve [41-bit cases](../results/cases41.csv) involve A x b = b x b. The diagonal A x (A x) looks potentially dangerous. In this family an application can change a repetition count by an enormous amount but must keep the **base of the right argument**.

For example, case 111 has X₀ = M = Cₙ, Xᵢ₊₁ = Xᵢ (Xᵢ (A Xᵢ)) and answer Xₙ M M. For every input the answer has a full β-normal form equal to a Church numeral. We never use η reduction.

## The family

Use β conversion throughout. At height zero put I and the numerals of index at least two. Regard all these numerals as one kind of base and I as another. At height i > 0 add functions λb.E built by application from b and values at strictly smaller heights. Also add their arbitrary positive composition powers at the same height, with the original function as base.

Mark b with 1 and the lower values with 0. An application inherits the mark of its right child. **Forbid a pair of 1 children** and require mark 1 at the root. The expression b x b passes because b x is marked 0. The expression b b fails immediately.

**Claim.** Applying one member to another gives a member with the same base as the right operand, allowing a different positive power. In particular every member sends numerical arguments to numerals. Every member also fixes C₀.

## Proof by two heights

For the first claim induct on the two heights sorted largest first, ordered lexicographically. At left height zero, I leaves its argument alone. A numeral on I gives I, on another numeral gives a numeral, and on a higher power multiplies its exponent.

At left height i > 0 and right height j, substitute the right operand for b in a single copy of the abstraction. Prove from the bottom up that the 1 subtrees keep the right operand's base and height j, while the 0 subtrees have height below i. If both children have mark 0 both heights are below i. If exactly one has mark 1, the ordered pair is obtained by keeping j and decreasing i, then sorting. In either case the pair has decreased. The induction hypothesis applies and the right child determines the result. The root has mark 1. This works for every argument of the given base, so any finite number of copies works too.

For C₀ = K I use a separate induction on the construction height. A 1 subtree now gives C₀ and a 0 subtree gives a member of lower height. A 1 operator takes any lower argument to I. A lower operator fixes C₀ by induction. Two lower values use the first claim. Again the root has mark 1.

## Using the theorem

In case 111, A Xᵢ is always an admissible new abstraction and application keeps the whole state inside the class. In case 108 the last operand is C₀, so the final result is exactly zero for n ≥ 2. In case 107 the seed is C₀. Its first update C₀ (A C₀) gives I, entering the class in one step.

[arrows41.py](../arrows41.py) calls this class R. It checks the marks on closure bodies with their actual captured environment. It can forget everything except membership in R during an iteration and still recover an exact output class on a numerical, identity or zero argument. The checker uses [the arrow rules](114-arrows.md) around these steps and verifies zero and one separately.

Run `python3 -m unittest test_round12.Mathematics.test_tables` and `python3 round12.py`. This proves numericality without having to classify the growth of the powers. Rejection by the marking test makes no claim about divergence.
