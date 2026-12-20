# Self-application has an exact rank in a composition calculus

[Case 104](../results/cases41.csv) starts at X₀ = M = Cₙ. Put Sₓ a b = a (x b), so Sₓ appends x to a composition. The recurrence and answer are

    Xᵢ₊₁ = Xᵢ S_(Xᵢ)
    answer = Xₙ M M.

**Theorem.** This program has a full β-normal form at every input. It is a Church numeral exactly on inputs 0, 1 and 2. At every larger input, a higher-order composition operator survives both arguments. We never identify terms by η.

## Words of operators

At rank zero take positive Church numerals. A word is a finite nonempty composition of letters. Besides numerals, allow a letter

    λa b.u₁ (u₂ (... (uₖ b)))

where each u is either a or a previously constructed word independent of a and b. Require at least one a. With only a's this is an ordinary numeral. Otherwise the letter has rank one more than the maximum rank of the fixed words. A composition takes the maximum of its letter ranks.

For any two such words U and V the application U V is β-convertible to a word of rank

    max(rank(U) − 1, rank(V)).

A positive numeral repeats V a positive number of times. A letter containing fixed words gives a composition containing V and every one of those fixed words. Both satisfy the formula. Applying a sequence of letters takes the maximum of all their individual contributions, proving the rule for the whole word. In particular U U always has the same rank as U.

All these terms normalize. One way to see it is simple typing. For any base type B let B₀ = B and Bₖ₊₁ = Bₖ → Bₖ. A word of rank r admits type Bₖ for **every** k ≥ r+2. Numerals admit all k ≥ 2. A letter of positive rank uses a and its fixed words at Bₖ₋₁ and b at Bₖ₋₂. Composition preserves the type. This is a structural induction, so the usual normalization theorem for simply typed terms applies. Alternatively, the word operations above produce finite compositions with lower-rank fixed constituents.

## Why rank is observable

A rank-zero word is a composition of numerals and gives a numeral whose index is the product of the indices. For positive rank, apply the word to a fresh f. The result is a lambda on b, with a nonempty composition on b made of copies of f and closed words. At least one closed word occurs. This follows letter by letter because every letter retains its input at least once.

Read this composition from the outside. There are zero or more f applications, then a closed word in operator position. **Every closed word here returns a lambda on every argument.** This is immediate from the two binders of each letter and the outermost letter of a composition. A lambda therefore interrupts the chain before it can end at b. No β reduction can turn that into the chain fᵏ b. This separates every positive rank from a numeral.

For case 104 the update increases rank by exactly one. Each final M removes one unit down to zero. The result has rank max(n−2,0) for n ≥ 1. The input zero is checked separately. [wordrank41.py](../wordrank41.py) records the first positive rank at three. It computes ranks for up to twelve levels. For a clock reaching the cap, a nondecreasing last step certifies a lower bound thereafter because the rank update is monotone. The ledger records the argument count, capped height and surviving lower bound.

## A class closed under two operations

For positive proofs [compose41.py](../compose41.py) and [arrows41.py](../arrows41.py) use a related class W. Restrict fixed words in letters to numerals of index at least two, of the input parity when checking one parity at a time. Include I and the extra letter

    B a b = a (λc.b c).

Close under nonempty composition and the operation y ↦ B y. The latter is also applied when a whole word of operators acts on a word. All members reduce to abstractions. In particular B y on a word z gives y z by β reduction, because z itself reduces to a lambda.

This class is closed under application. For an ordinary letter on a word use the composition argument above. I returns its operand, B builds a B y, and B y on an operand in W acts as y does. For a composition apply each constituent in turn. This induction on the construction of the operator proves closure without assuming arbitrary self-application terminates.

Every member of W maps a numeral of index at least two to another such numeral and fixes C₀. For ordinary letters use multiplication of indices with at least one copy of the input. This also preserves the common parity. For zero recall that C₀ sends every argument to I and every positive numeral sends I to I. For B applied to a numeral, each occurrence of λc.b c receives an argument in the numeral body, so the β-normal form is the same numeral. The zero case ignores b. For B y use that the input numeral is already a lambda. This is why the extra letter is safe here although general η reduction is unavailable.

Cases 201 and 202 repeatedly take x to x x x. Cases 227 and 228 use x (x x). Cases 231 and 232 use x x and finish with zero. Their seeds append or prepend M, so the class W suffices. Cases 209 through 211 enter W after one step from K M. Cases 191 and 192 first use [the precomposition rewrite](119-precompose.md). The related case 190 uses that rewrite and the separate constant test. Its update maps a to λb.a (K b), which fixes C₀. The checker can prove an abstraction equals C₀ by showing its body reduces to I even with a fresh unrestricted operand.

Run `python3 -m unittest test_round13.Mathematics.test_words` and `python3 round13.py`. The ledger parameters for `words` select the original term or a precomposition rewrite and indicate whether separate parity branches were needed. The rank test is a shape proof. It makes no claim of divergence or of placement in the growth atlas.
