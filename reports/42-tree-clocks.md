# Four more bits buy a faster diagonal

The [33-bit champion](39-diagonals.md) sits inside a family with a complete automatic test for numerical totality and eventual comparison. We can beat it with a **37-bit** member. This is a lower bound at 37 bits. The exhaustive maximum theorem still ends at 34.

Take any nonempty binary application tree Q whose leaves are the variable a. Define

    B t a = Q(a) t a a
    program = (λx.x x) B.

Count the program alone in BLC. With m leaves this costs 25+4m bits. Apply the program to Cₙ and take the full β-normal form without η. Every such program normalizes on every input. Its answer is a Church numeral for all positive inputs. At zero the only possible answers are C₀ and I=λx.x, of respective sizes 6 and 4. The latter fails our strict numerical test.

## One bit decides strict numerical output

Set Z=C₀. Every application of Z gives I and I returns its operand. Evaluate the tree at Z using false for Z and true for I. Each leaf is false. The application of left to right is exactly **Boolean implication**, because it is true when left is false and otherwise returns right.

If Q(Z)=Z then B B Z = Z B Z Z = I. If Q(Z)=I then B B Z = B Z Z = I Z Z Z = Z. Thus a true root is precisely acceptance. At one every subtree returns C₁. The outer application reduces to B C₁ C₁ and hence to C₁ by β-conversion. These calculations use no η rule.

## The whole eventual comparison reduces to one expression

For x≥2 let q(x) denote the index of Q(Cₓ). A leaf denotes x and an application with left index u and right index v denotes v^u. Fix n≥2. The two readings of the body in [the compiler proof](39-diagonals.md) give

    h₀(x) = x^n
    hᵢ₊₁(x) = x raised to hᵢ iterated q(x) times on x
    answer index = h at level q(n), applied to n.

Inductively every hᵢ is increasing and exceeds its input. The finite iteration at each successor level thus constructs a numeral and proves normalization. The rows increase strictly with level since q(x)≥x≥2 and the last exponentiation also increases its exponent.

Suppose q(x)>s(x) for all x≥N. Fix n≥max(2,N). Both computations stay at arguments ≥n. Induction on the common level shows the q rows dominate the s rows there, strictly at positive levels. The q program also selects a strictly higher level at n. Equality of the two clocks on a tail gives identical rows on that tail and equal output. The converse follows because the clocks admit a trichotomy.

Indeed all clocks are powers of x. Flatten (x^u)^v to x^(uv) and use the [hereditary base algebra](33-towers.md). Comparing two exponents recursively determines their eventual sign. Distinct integer exponents differ by at least one eventually, so the larger power has a factor of at least x over the smaller. The leading noncancelling term decides every fixed finite sum. This gives a decision procedure on the whole family, including ties. Output size is 5 times the answer index plus 6 at positive inputs.

## The smallest extension within this family

| Bits | Q | q(x) | Answer at zero |
|---:|---|---|---|
| 33 | a a | x^x | C₀ |
| 37 | (a a) a | x^(x^x) | I |
| 37 | a (a a) | x^(x²) | C₀ |
| 41 | ((a a) a) a | x^(x^(x^x)) | C₀ |

The strictly numerical 37-bit program is `0100011010000001010101100110101101010`. It beats the 33-bit winner **at every input n≥2**. Its faster 37-bit sibling fails only at zero. Both are interesting if finite exceptions are admitted. They tie at two, then the left-associated one wins for every n≥3.

The 41-bit program `01000110100000010101010101101010101101010` beats both at every n≥2. Fully left-associated trees alternate at zero, so even lengths work. Fully right-associated trees work at every length m≥2. Their clocks are x raised to x^(m−1), by induction. This gives a strictly increasing sequence of always-numerical functions every four bits from 33 onward.

[diagonals.tree_clock](../diagonals.py) returns the leaf count, acceptance bit and arithmetic tree. Its compare method returns the eventual sign. On goblin run `python3 -m unittest test_finish34.Growth.test_tree_clocks` to check both associations through fourteen leaves, including concrete reductions at zero and one. The mathematical argument covers arbitrary finite trees. No claim of global optimality beyond the census follows from the family test.
