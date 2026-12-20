# 14 · Follow the argument through a changing function

[Guide](README.md) · [Symbolic probes](../../lift36.py) · [Map compiler](../../transport37.py) · [Mathematical examples](../73-transport.md) · [Extracted equations](../../results/records37/maps.csv)

**Goal.** Convert iteration of a function transformer to ordinary arithmetic loops. The difficult case is a function that changes the very argument at which its predecessor is observed. For 24 expressions in the 37-bit study the method recovered an index formula. Eighteen formulas matched known expressions directly.

## Why a fixed observation misses the answer

Work on a numerical tail n ≥ 8. Write h(x) for the numerical index obtained by applying an intermediate function to Cₓ. Suppose a constructor produces

    h′(x) = h(xˣ).

Knowing h(n) tells us nothing about h(nⁿ). The program has no obligation to query its predecessor at the original input. But with v(x) = xˣ, we have hₖ(x) = h₀(v^⟨k⟩(x)). One moving argument replaces a whole sequence of functions.

The general rule allows an output operation too. Let T transform h by T(h)(x) = u(h(v(x))). Here u and v may depend on the fixed n. They must be uniform across iterations, preserve the required numerical ranges, and have no other dependence on h. Then

    T^⟨k⟩(h₀)(x) = u^⟨k⟩(h₀(v^⟨k⟩(x))).

At k = 0 both sides are h₀(x). To take the next step substitute v(x) in the induction hypothesis and wrap the result in u. There is no commutativity assumption on u and v. The seed h₀ is called exactly between the two loops.

## How to discover u and v automatically

The [index interpreter](10-indices.md) is extended with constant wrappers, closures, numerical maps, powers and an unresolved iteration node. The latter records a count k, constructor g and original seed. When direct iteration stalls, wait for the consumer's argument.

1. For the first few actual states, try to strip a fixed number of K wrappers, apply the update to a fresh index under the same wrappers and recover the same wrapper depth. This gives an ordinary index recurrence. Also test a fixed point or two-cycle using the clock parity. Stop after at most six steps and respect the count's lower bound.
2. On an unresolved iteration applied to a numerical argument, make a fresh formal index x and a second fresh index y. Replace the old function by a probe. Every call to it must have a numerical operand. Log the operand's index expression and return **the same y**.
3. Symbolically compute g(probe)(x). Require at least one logged call and identical arguments at all calls. Call that common expression v. It may read x and n, never y. The numerical output u may read y and n, never x.
4. Recursively check scope. At an inner loop, check its seed and count in the old scope and extend the allowed set only for its body. A recorded argument depending on that loop's local state cannot escape the loop. A single syntactic call inside a loop could otherwise stand for many different observations.
5. Compile the input-side loop for k repetitions of v from the consumer's argument. Apply the real seed to this result. Require a numeral. Compile the output-side loop for k repetitions of u from that index.

The common y is justified *after* verifying identical calls. Every old-function use then denotes the same actual value h(v(x)). Substituting it for y in the successful calculation proves the required functional identity. A conservative lower-bound calculation capped at eight keeps the numerical carrier valid. The search limits application work to 6,000. For a fixed observation it can instead require every query to occur at exactly the consumer argument and derive a scalar update or an invariant there.

## A clock hidden inside another clock

For G314 the inner argument update is v(x) = xˣ. The seed acts by an nth power and the inner count is n. The whole block repeats n² times from n. In contrast G365 uses n² self-powers per block and n blocks. Both do n³ self-powers. Group n consecutive G314 blocks together. Both versions take the same final nth power, but G314 also takes n−1 earlier ones. Those extra increases survive all subsequent strictly increasing maps. Thus G314 wins eventually.

```python
import blc, lift36, tier35

f = tier35.simplify(blc.parse("0001011001100101100000011100110101010"))
s = lift36.extract(f, sandwich=True)
assert s == "iter((n*n), n, x0 -> (iter(n, x0, x1 -> (x1^x1))^n))"
```

An update h′(x) = h(v(x))ˣ fails the separation condition because x remains outside the query. A different [map compiler](../../transport37.py) can still record that equation by interpreting the old map and the constructor as symbols. For h₀(x) = xᵃ, unfolding gives v^⟨k⟩(x) raised to a times the product of v^⟨j⟩(x) for 0 ≤ j < k. The comparison arguments for such folds and the six new placements in [note 73](../73-transport.md) are mathematical additions to the automated extraction.
