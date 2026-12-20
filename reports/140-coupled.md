# Four coupled diagonals, 512 levels apart

The difficult step in [case 101](141-loop.md) is a normalization lemma. Fix M = C₄ and A x y = y M x. Let Eᵢ = A^i M and Oₐ = E₂ₐ₊₁. Powers mean iteration. We use full β reduction without η.

**Theorem.** For every t ≥ 4, Oₜ applied to E_(2t+1024) reduces to a Church numeral. The same holds with the argument raised to *any even iteration power at least 256*. [The checker](../coupled41.py) discovers three auxiliary identities and verifies all four together. We need no assumption about termination of the rest of the infinite application table.

## Why parity alone carries so much information

Here is the arithmetic behind the table. It also works for M = C₂, used in [note 142](142-fixed.md). Write n for 4 or 2, q = nⁿ and L = n^q. Write N for any numeral of even index at least n. All numerical results in the following table have index at least L.

    Eᵢ y = y M Eᵢ₋₁              (i > 0)
    Eᵢ Eⱼ = Eⱼ₋₁^q Eᵢ₋₁          (i,j > 0)

The second line uses Eⱼ M = M M Eⱼ₋₁. We use level zero for N. A positive level b has two modes, plain E₂ᵦ or powered E₂ᵦ^p for any even p ≥ q. An answer at a positive level is always powered.

We first prove the following facts for each a by induction.

1. Oₐ on either mode of level a gives a numeral. Oₐ on N gives a powered level a for a > 0. For a = 0 it gives a numeral. Hence Oₐ iterated any positive even number of times on N gives a numeral.
2. E_(2a+2)^p M reduces to Oₐ^r. For p = 1, r = q. For p ≥ 2, r is even and at least L.

For a = 0 use O₀ N = N M M. For any a > 0, Oₐ N = N M E₂ₐ, a power of E₂ₐ with even exponent at least q. Assume the facts at a−1. By fact 2 there, Oₐ applied to level a gives

    Oₐ₋₁^r E₂ₐ

with r even. The first application of Oₐ₋₁ to E₂ₐ gives Oₐ₋₁^q E_(2a−2), by the pair identity. Starting at level a−1, an even number of these steps returns to level a−1 by the preceding diagonal. The remaining r−1 steps therefore finish at zero. This argument allows the two levels to coincide at zero. Every return to zero ultimately uses O₀ N = N M M, so the index bound L follows as well.

For fact 2 the first step is immediate. Each further application to Oₐ^r gives (Oₐ^r M) Oₐ, a large even power of Oₐ by fact 1. This closes the induction. In particular O₀ on any positive level b gives O_(b−1)^r M, a numeral.

## A partial evaluation procedure

Let F(a,b) denote the output level of Oₐ acting on level b, retaining the mode of the input when needed. The diagonal is zero, the zeroth row is zero and F(a,0) = a. For positive b compute

    Oₐ (level b) = O_(b−1)^r E₂ₐ.

Start at plain level a and iterate row b−1. After the first call all positive levels have powered mode. The required length r is exactly 256 for plain input and an unknown even number at least 65536 for powered input. An orbit repeating after one or two steps of its cycle gives an exact answer to the latter question if the cycle starts early enough. Longer periods can be used for known exponents. When these tests fail or a dependency is circular we may decline to give an answer. We never infer divergence from an unfinished calculation.

## How one question becomes four

The proof search starts at the offset pair (0,512). At a proposed base it computes the two finite entries. It proposes a common answer of zero or a fixed offset from t, then tries to derive that answer at the induction step. A new pair encountered on the way generates its own obligation using the same procedure. Here is the entire successful collection for t ≥ 4, in **both** input modes.

| Operator level | Input level | Output level |
|---|---|---|
| t | t+512 | 0 |
| t | t+513 | t+512 |
| t+511 | t | t−1 |
| t+512 | t | 0 |

For example, the first row iterates operator t+511 on plain level t. The third row gives t−1. The fourth row at parameter t−1 gives zero. The orbit then alternates t+511 and zero by the diagonal. Every positive even length gives zero.

For completeness the third row iterates operator t−1 on t+511. The first row at t−1 gives zero and the orbit alternates zero and t−1. The fourth row iterates t−1 on t+512. The second row at t−1 gives t+511, then the first at t−1 gives zero. Finally the second row iterates t+512 on t. The fourth row gives zero, so this orbit ends at t+512. This order of dependencies only needs strictly smaller parameters or previously justified claims at the same parameter.

The finite bases are part of the proof. `finite` computes them using the recurrences above, memoizing only completed entries. `induct` uses a distinct symbol for numerical zero and represents other levels by offsets. A dependency must have minimum offset −1 or 0, or be a diagonal or numerical input. A same-parameter dependency must be proved before use. The bounds on search effort control refusal only. The two starting modes are checked separately.

Run `python3 -c 'import coupled41 as c; print(c.certificate())'` and `python3 -m unittest test_round15.Mathematics.test_offsets`. The latter also evaluates the next six instances directly and exercises failed certificates. Those extra instances are controls. The symbolic step is what covers all t. This is a computer-assisted induction, with a mathematical interpretation of the table and a Python checker. It does not assert that F is total.
