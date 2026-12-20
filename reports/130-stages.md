# Case 86 and a safe way to use the argument twice

For [case 86](../results/cases41.csv), `00010101011000000111001100110001110101010`, put M = Cₙ and K a b = a. Then

    X₀ = M
    Xᵢ₊₁ b = Xᵢ (b (b (K Xᵢ)))
    answer = Xₙ M M.

**Theorem.** On every Church input the answer has a full β-normal form equal to a Church numeral, with no η conversion. The [stage checker](../stages41.py) proves the tail from four by two finite application tables. Smaller inputs pass by direct reduction.

## The termination issue

The [earlier application tables](109-case-nine.md) allowed the incoming argument to occur at most once. Here the two occurrences have a special relationship. They iterate **the same operator on an independent seed**. This gives us control of the height of every intermediate application.

At stage zero take numerals of index at least two and I. At every stage allow arbitrary finite constant wrappers K. At a positive stage add functions λb.E built by application and constant wrapping from b and earlier values, together with all positive composition powers of these functions. The parser allows nested function definitions that depend on earlier values but do not capture b. Assign these an intermediate stage before the enclosing function, innermost first. An independent expression built from earlier values can be evaluated before the definition is used.

In E, apart from independent subexpressions, require a single path from b to the root, with one extension. A path can start with a block bʲ u for any fixed positive j and independent u. The parser rejects b b and two independently constructed branches both using b.

**Lemma.** Application of two values through stage h reduces by β to a value through h. Here a value can retain unevaluated code inside an abstraction. The lemma gives a finite calculation of its outer representation.

1. Induct on h. The base uses identity, constants, numeral exponentiation and the fact that positive powers of constant functions are constant. At a new stage h, an unwrapped new abstraction on a strictly lower argument gives a strictly lower result. Its body then uses only lower values. Every further copy in a power has the same property.
2. Thus any operator through h on a lower argument stays through h, including a wrapped operator that exposes its stored value.
3. For an arbitrary argument through h, handle unwrapped abstraction stages i from low to high. For the block bʲ u, a lower b acts wholly below h. A new unwrapped b at h maps lower arguments to lower arguments by step 1. A wrapped b simply gives its stored value on every application, irrespective of the intervening results. This proves the block stays through h. Along the remaining path, an application with an independent right operand uses step 2. With an independent left operator its stage is below i and the inner induction applies. Wrapping a result is harmless. This proves a single application and hence every finite iteration. Numerals acting on abstractions merely build powers.

An unrestricted loop of abstract table entries would be insufficient to prove termination. This lemma supplies finite derivations independently of any table.

## The finite check

Tag each state by its exact height below a cutoff and by its height modulo a period thereafter. The first repeated tag can have two predecessors. A closure records its body and the height where it was built. Different intermediate definitions at one height are distinguished by their bodies. Multiplicity one has its own tag. Longer powers and numerical indices have a common lower bound and a residue, using the arithmetic of [note 129](129-actions.md).

The checker starts at the answer and requests application entries as needed. Empty entries are pending. It adds the consequences of each body expansion until no entry grows. For a count at least k with known residue modulo m, first apply the least matching count at least k, then close the resulting set under groups of m further applications. Every power is covered by induction on the number of such groups. A set of more than 24 outputs or a fourth constant wrapper causes the attempt to fail.

At closure, induction on the finite derivations in the lemma puts every real answer in the output set. The test requires a nonempty set consisting entirely of numerals or K I. Case 86 uses cutoff four, period two and modulus two. With the present implementation the even and odd checks use 59 and 22 entries respectively, including state and answer entries.

Run `python3 -m unittest test_round14.Mathematics.test_stages`. This proves numericality, without bounds on index or reduction length. [Case 83](131-offsets.md) needs a more precise account of the heights.
