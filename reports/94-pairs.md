# Two heights instead of one

The 40-bit program

    0001010110000001010110110110100011000110

returns a Church numeral on **every** Church input. Put M=Cₙ, K a b=a and I a=a. The result is Xₙ X₀ where

    X₀ = K M
    Xᵢ₊₁ b = b Xᵢ Xᵢ b.

Use full β-normal forms without η. In particular I is not a numeral. Inputs zero and one are checked separately by the evaluator. In the arguments below n≥2 and N denotes any Church numeral of index at least two.

## A proof that closes over all pairs

The first obstacle to induction is the double use of b. If the goal is Xᵢ Xᵢ, expanding the left side sends us to a different pair. Instead prove

    Xᵢ N is numerical,
    Xᵢ Xⱼ is numerical for all i and j.

All numerical indices here stay at least two. Give a numeral height zero, X₀ height one, and increase height by one per constructor. Induct lexicographically on the maximum and sum of the two argument heights. A numeral on the left raises a numerical index to a positive power, or takes a positive composition power of a function. Write the latter as X^[p].

The base K M returns M. With Y the successor of X, evaluate Y N as N X X N. The first pair gives a power of X. Acting on X, the first copy gives a numeral and all subsequent copies preserve numericality. The final N therefore works.

For a second tower B, even one much taller than Y, we get

    Y B = B X X B
        = N′ X B
        = X^[index(N′)] B.

Both B X and X B use a smaller pair. After X B all further copies act on numerals. This proves both goals. The same proof allows any positive **even** number of copies of X between the two occurrences of b, because a pair of additional copies takes a numeral to a numeral.

## Synthesizing the induction

[pairs44.py](../pairs44.py) checks a whole class of binary constructors λx b.E. It tests E with x denoting a predecessor and b denoting either a numeral or an arbitrary right tower. The input M is available as another numerical leaf. Each subtree returns a numeral, a tower, or a positive composition power of a tower. Keep the provenance of the tower even after taking a power.

* A numeral on the left returns a numeral on a numeral, otherwise a power of the argument.
* A tower on the left can invoke the induction hypothesis. For a power on the left, use it for the first copy and then on the numerical results.
* Reject any recursive application where **both** heights came from b. With one predecessor and one right height the maximum or sum drops. With two predecessors the maximum drops. With a numerical argument on the right, a call from b also decreases the pair because the original left tower had positive height.
* The ordinary version cannot accept a power on the right of a tower. The stronger version adds Xᵢ (Xⱼ^[p]) numerical for all p≥1 as a simultaneous goal and checks the constructor on this third input too.

The checker also tries a class generated from numerical seeds. Here the first predecessor may itself be numerical, so it tests that case separately. Constructors certified with the same assumptions can be mixed. Once the simultaneous theorem is established, the outer application tree no longer needs the restriction on the two heights. Iteration of self-application works when the first self-application is numerical. These are sufficient conditions. A failed syntactic check leaves the term open.

## Two 39-bit countdowns

**Case 109**, `000101011000000110110001100110000110110`, has X₀=K M and Xᵢ₊₁ b=b Xᵢ. The final operand appends n copies of M to its argument. Thus after the first reversal we have Xₙ₋₁ followed by n numerical operands.

Assign depth zero to K M and positive numerals, and depth i to positive powers of Xᵢ. For this convention X₀ is at depth zero. A numeral acting on a block preserves its depth. K M returns M. An application with positive left depth and maximum depth d>0 falls strictly below d. To prove this, first take a single Xᵢ acting on a lower-than-d block y. It gives y Xᵢ₋₁ at lower levels, so induction on d applies. This works repeatedly, including powers on the left. If y has depth d then y Xᵢ₋₁ is precisely the case just proved. Further copies again act on lower levels. This is the [reversal descent](51-depth.md) with a constant seed added. The first n−1 operands suffice to reach depth zero. The last operand guarantees a numeral even from the constant. The same argument works with any positive numerical seed and at least as many appended numerals as the height.

**Case 211**, `000101100101100000000101110111000101010`, uses

    X₀ = M
    Xᵢ₊₁ y = K (y Xᵢ I).

It returns Xₙ^[n] M. Write Kʲ a for j unused binders and Z=K I=C₀. We have Xᵢ I=Kⁱ I by induction. At every positive level an application to Kʲ I, j≥2, removes two wrappers and puts one back. The last wrapper is absorbing because Xᵢ Z=Z. Thus for any numeral Cₐ with a≥n,

    Xₙ Cₐ = K (Xₙ₋₁^[a] I) = K Z.

The next application gives Xₙ (K Z)=Z. All subsequent ones preserve Z. Hence the output is **exactly zero** for every n≥2. The checker allows any numerical seed of index at least two and any outer count at least two, using trees on M to supply the bounds.

## An entire computation that can be discarded

The 40-bit `0000000101011110000001100011100011000110` builds a tower under the two output binders f and x. At a positive height its top level is λb.b E. The final operand K x discards E and gives x, hence C₀. E may contain the entire previous computation, and there is no need to prove that E normalizes. This rule accepts arbitrary expressions E, including ones mentioning b. As with all the rules above we test n=0,1 independently.

Run `python3 -m unittest test_round5` and `python3 round5.py`. The structural search produced 180 distinct positive proofs, including 101 ordinary and 55 stronger pair proofs. The other rules supplied three descent, three wrapper and 18 discard proofs. These counts refer to the search order, not to disjoint mathematical classes.
