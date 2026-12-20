# 4 · Large numbers with a small memory

[Guide](README.md) · [Shared evaluator](../../dag38.py) · [Loop folding](../95-folding.md) · [Suffix proofs](../98-suffix.md) · [Comparison](../161-reach.md)

**Claim.** A finite abstract calculation can certify numeral shape or its impossibility for an entire arithmetic progression of inputs. This is the engine behind the `hybrid` and `dag` columns of the 41-bit comparison. The first requires all input classes to succeed. The second looks for one counterexample.

## Store the part of an integer that matters

Choose a cutoff c ≥ 4 and modulus m ∈ {2,6,12}. Store a nonnegative k as

    pack(k) = k                          if k < c
              c + ((k−c) mod m)          otherwise.

A stored number above or at c represents *all* large integers of that residue. Zero and one are exact. Addition of one and multiplication of positive counts commute with packing. For Cₐ Cᵦ with a positive we need bᵃ. Handle b = 0,1 directly. For b ≥ 2 a capped input guarantees a capped output. With exact small inputs compare against c before allowing a large integer to be constructed.

To compute the large residue modulo 12 it suffices to compute modulo 3 and 4. A multiple of 3 stays zero modulo 3 and every other base needs only exponent parity there. Modulo 4 an even base vanishes from exponent two onward and an odd base needs only parity. The chosen cap keeps the exceptional exponent one exact. This proof would need to be redone for a new modulus.

## A graph of abstract values

Intern nodes for identity, constants, lambda bodies with relevant captures, packed numerals and positive powers. Cache application by the pair of node IDs. Read applications recursively. A variable selects its stored argument. A lambda retains the free slots it can actually read. These nodes denote sets of terms up to β-conversion.

A zero iterator gives I. A positive iterate of a constant or I gives the same function. A power of a numeral uses the exponent calculation above. Nested composition powers multiply lengths. A single composition may be replaced by its operator only when that operator is known to admit a lambda representative. This prevents a hidden η step on a rigid variable.

For a general stored power gᵏ acting on x, record the first index at which each node is seen while applying g. Stop at an exact count or a repeat. If the orbit repeats from j with period p, route the result to

    j + ((k−j) mod p).

For a large packed count require j ≤ c and p dividing m. Every represented count is then on the cycle and selects the same phase. The loop examines at most c+m+1 states. Equal abstract nodes need not contain equal concrete values. Every member must transition into the next class, which suffices by induction.

## Three ways to avoid constructing the orbit

1. **Fold a recognizable closure.** In mode 1 or higher, a loop can apply a closure to a fresh letter, check for the second lambda and apply it to a fresh empty chain. Each letter extends the packed length by one. A finished chain gives a numeral. Returning the first letter immediately gives I. Disable nested probes so neither test symbol has escaped into a capture. Mode 2 also tries folding when creating iterators.
2. **Forget the prefix.** For k ≥ c write gᵏ x = gᶜ(gᵏ⁻ᶜ x). In mode 3 replace the inner term by an opaque node ranging over *every* term. A constant can discard it. An observation needing its shape remains unknown. Modes 4 and 5 also try orbit detection, with different treatment of lambda operators.
3. **Cancel reversal layers.** From mode 6 recognize R a b = b a. Store Rʲ x as x with a depth. For j,l positive, (Rʲ x)(Rˡ y) reduces in two steps to (Rʲ⁻¹ x)(Rˡ⁻¹ y). Subtract their minimum in one operation. An inexact long stack can retain just the guaranteed outer layers over an opaque base.

Mode 8 additionally tracks [recursive demand](../100-demands.md) and reports divergence or unknown. A special argument H represents a term that diverges when applied to any member of H. Bottom belongs to H. Test a closure for this property by supplying the marker H and demanding bottom. An active membership test cannot establish its own claim. Applying the marker to a known member gives bottom and any unsupported demand gives an opaque result. Interpret the recursive condition at finite head budgets, reducing the budget at the lambda contraction before using it again. The [budget argument](05-guard.md) explains why a successful recursive demand implies actual divergence. The ordinary shape test checks for two binders and a rigid word, accepting `+` or rejecting `-` only when the observation is determined. A budget or recursion limit returns `?`.

## Why forgetting can prove more

For M = Cₙ, Z = C₀, take F M = λf.(M M) R (f f) Z. At positive n the count is nⁿ. Only the last R matters, since R u Z reduces to Z u and then I for *any* u. At zero, M M gives I and still leaves one R. Thus λf.I = C₀ always. The following run proves numeral shape over every input using cutoff four and two residue classes.

```python
import blc, dag38

F = blc.parse("00000101010111011000000110110011010000010")
assert all(dag38.classify(F, n, 4, 2, 4200, 3) == "+" for n in range(6))
```

On the historical 359-expression panel the DAG counterexample schedule recovered 82 failures, 18 uniquely. The hybrid schedule checked exact prefixes and tried (c,m) = (4,2), (6,6), (10,12) with mode 4 on each tail class. It recovered 62 universal proofs. Different schedules share this engine, so their counts overlap with other methods.
