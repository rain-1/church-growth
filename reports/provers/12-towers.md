# 12 · Compare loops by height, preserved inequalities and changes of variable

[Guide](README.md) · [Comparator](../../towers.py) · [Detailed envelope proof](../33-towers.md) · [Adjacent comparisons](../../results/order32/orbits.csv)

**Goal.** Decide the eventual sign between two positive numerical loops without evaluating either to its final height. Write a loop as

    finish(step^⟨C(n)+d⟩(seed)).

Here C is the nonconstant part of the iteration count, d is a fixed offset, and the step and finish are product and power trees in the state x and n. The [index compiler](10-indices.md) supplies these arithmetic expressions. An increasing unbounded answer on the tail eventually equals its running maximum. The application to other periodic outputs needs [additional work](15-records.md).

## First normalize the clock

Represent finite sums of integer multiples of nᵉ recursively by sorted exponent-coefficient pairs. Intern nodes. Collect like terms, distribute multiplication and use (nᵃ)ᵇ = n^(ab). Compare by subtracting and looking at the greatest noncancelled exponent. Recursion bottoms out at integers. Distinct ordered integer exponents differ by at least one eventually, so the winning term has a factor at least n over each smaller term. This pays for all fixed coefficients.

Identify one loop, combining equal updates in a nested seed by adding counts. Separate the constant offset from the clock. The driver validates a restricted syntax including positive step height, monomial states, an effectively growing clock, a bounded negative offset and the seed and cost conditions below. Its special subtractive clock is n²−n. Keep assertions enabled.

## Test 1 · compare exponential heights

Let T₀(x) = x and Tⱼ₊₁(x) = n^Tⱼ(x). Assign x height zero and an independent subtree height −∞. At a product take the maximum. At a power aᵇ take max(height(a),1+height(b)). The step has positive height h. On the supported trees and x ≥ n,

    Tₕ(x) ≤ step(x) ≤ Tₕ(x^c).

Follow a maximal path for the lower bound. For the upper cost take 1 for x and the expression itself for independent trees. Add costs at products and powers with dependent exponent. Multiply costs at powers with independent exponent. The product bound follows by induction from xᵃxᵇ = x^(a+b). At a dependent exponent take log base n. Both the exponent and the logarithm of the base then fit at the preceding height, so the same product estimate applies. Independent bases in such powers must be at least n.

Set D = T₅(n). Require c² < D for each step and finish. For y ≥ D and h ≥ 1,

    step(y)^D ≤ Tₕ(y^c)^D ≤ Tₕ(y^D).

At height one use D yᶜ ≤ yᴰ. Higher levels retain the factor D of slack. Thus the **same** initial enlargement covers arbitrarily many steps. If a smaller trajectory is already covered with its Dth power, the next step restores that cover. A height-zero finish fits directly under yᴰ.

The first update is checked between n and T₁₂(n). A fixed prefix reaches D. The remaining height is h C(n) up to a bounded additive error from the seed, offset and finish. If two speeds h C differ, their difference is unbounded in this algebra. The greater speed wins eventually.

## Test 2 · equal speeds and a persistent lead

Factor out each clock's coefficient gcd. Equal speeds yield the same primitive clock and the same height per synchronized unit. Let r = h d + height(finish). After twelve units compute exact symbolic states X,Y. Require both at least D. With a = max(r₁−r₂,0) and b = max(r₂−r₁,0), test

    Tₐ(X) > Tᵦ(Y^D)^D.

Apply the remaining common tower height to this inequality. The lower bound on the left and upper bound on the right, with the reserve above, give strict dominance. Try the reverse direction too. Ordinary X > Y could be lost to a strong final exponent.

## Test 3 · discover an identity between the trajectories

Try identity, both steps, small powers and products, and transformations inferred from nested exponents. Try shifts from −3 to 3 with the smaller prefix length six. For synchronized updates A,B and candidate φ require both

    Yⱼ = φ(Xᵢ)             B(φ(X)) = φ(A(X)).

The second check is a formal algebraic identity. Induction gives Y at j+t equal to φ of X at i+t. Reserve r = 4+max(i,j) common units and substitute a formal large state at i+C_primitive−r. Compare the remaining r−i and r−j units with actual offsets and finishes. Also check symbolic identities for smaller synchronized counts from eight through r−1 when reporting equality.

The formal state is X = n^z, with z = n^ℓ growing beyond every fixed-height expression. The lower envelope guarantees this at the chosen late point. In the nonnegative expressions used here an exponent involving ℓ dominates a raw ℓ, which dominates every fixed-height monomial. The implementation permits addition of raw logarithm terms inside exponents and forbids multiplying them. Algebraic identity is exact before the large-state hypothesis. A strict sign using that hypothesis is eventual.

For A(x) = n^(xⁿ), B(y) = n^(ny) and φ(x) = xⁿ, both compositions are n^(n xⁿ). Since φ(n) = nⁿ, for any k ≥ 1 we have A^⟨k⟩(n) = n raised to B^⟨k−1⟩(nⁿ).

```python
import integrate as i, towers as t

for clock in (t.N, t.exp(t.N), t.plus(t.N, t.tower(4))):
    a = i.loop(("^", "n", i.S), clock)
    b = t.Orbit(("^", "n", ("*", "n", "x")), i.NN, clock, -1, i.E)
    t.check(a)
    t.check(b)
    assert t.relation(a, b)[0] == 0
```

The historical sort proposed an order by speed and a fixed prefix, then required a proof for every adjacent pair. Of 712 edges, speed gave 23 strict wins, separation 353, and changes of variable 66 strict wins and 270 equalities. Transitivity supplies the rest. A proposed ordering without a justified edge remains incomplete.
