# Repetition changes length, not nesting depth

Consider `0001100000011100111100110110`, written λn.n (λx y.x (n (y x))). The input Cₙ = λf x.fⁿ x repeats an operation that itself contains the input. Even the previous iterate x appears as both operator and operand. We want a full β-normal form without η reduction.

The key is to describe functions as finite words of operations. Repeating a word can make it extremely long while leaving its nesting depth unchanged. This gives a termination argument independent of any bound on the number of repetitions.

## The word theorem

A word denotes a composition in execution order. The empty word is I. A singleton can be the operation itself or its one-argument expansion. Composition is ordinary lambda abstraction over a fresh argument. Use four kinds of letter.

| Letter | Action on X | Depth |
|---|---|---|
| Cₘ for positive m | repeat X as a function m times | 0 |
| Neutral normal form Q with variable head | form Q X | 0 |
| K A | return the stored word A | 1 + depth(A) |
| R A = λz.z A | run X on the stored word A | 1 + depth(A) |

The depth of a word is the maximum of its letters' depths, or zero for I. The words can be open. Variables at neutral heads are rigid during evaluation. Take all constructions up to β-convertibility, with capture avoided.

**Claim.** Every word normalizes. Applying any word to another produces a word. The result has depth at most the maximum input depth.

At depth zero the C letters repeat the current word, and neutral letters append a normalized argument to a variable head. To see normalization without presupposing it, first run any depth-zero word on a fresh variable. Every intermediate result is a composition of neutral letters only. Such a composition normalizes by nesting the variable heads around a fresh variable. Thus the original word normalizes. Here and below we use the elementary fact that if M z normalizes for fresh z, then M normalizes. Normal order either exposes a neutral head of M or exposes λx.B and then normalizes B with x renamed to z. Both give a full normal form for M. Now arbitrary depth-zero application follows letter by letter. Repeating a composition flattens to word concatenation by β.

For d positive assume the theorem below d. There are three steps, in this order.

1. Run any word of depth at most d on a word of depth **strictly below d**. The current value stays below d. A power repeats it, a neutral letter accepts its normal form, and a constant returns a lower word. For R A the recursive call is current-value applied to A. Both operands are below d, so the induction hypothesis applies.
2. Take a fresh variable as input in step 1. This proves normalization of every word at depth d.
3. Run a word of depth at most d on any word of depth at most d. Repetition preserves the bound. Neutral letters can now use step 2. Constants return lower words. For R A, the current word may still have depth d, but A has depth below d, exactly the asymmetric situation proved in step 1.

This asymmetric induction is the important part. A call can keep a maximal-depth operator, provided its argument has already dropped a level.

## Turning syntax into a proof

[words.py](../words.py) recognizes abstractions by following the unique path to a parameter. A missing parameter gives a constant. The parameter alone gives I. At a junction V E, compose the operation for E with V. At E V, compose it with R V. In both cases V must be independent of the parameter and certified as a word. For example λy.x (n (y x)) first applies its operand to x, then takes a power, then applies x. The old x can be used repeatedly. For any word x this constructs another word.

There are three additional inferences.

* A function known to take words to words can be applied to any word or iterated a positive number of times on one. To normalize an iteration with no explicit seed, use a fresh variable.
* One level higher, a step λx y.E can preserve maps from words to words. Check E with y a word and x allowed only as a map on words. The seed may be a word since the theorem makes every word such a map. A fresh variable is also a valid seed. This handles λn.n (λx y.y (x (λz.z y))) even though y occurs twice.
* Contraction of a redex whose operand is a variable can expose either test. Indices are adjusted under binders. This transports results by β-conversion.

## A separate projection algebra

Six cases use another closed class. Let Pⱼ = λx.Kʲ x, where K x y = x. Take positive numerals, Pⱼ for j ≥ 0, and any of these under unused binders. A wrapped operator drops one layer. Pⱼ adds j layers. Positive numerals exponentiate one another, fix constant functions and take Pⱼ to Pₘⱼ under Cₘ. Thus application stays inside the class. So does λy.X (K y) for independent X. For a wrapped X this returns X up to β, for a numeral it gives K, and for Pⱼ it gives Pⱼ₊₁. This class has no arbitrary neutral heads. The checker keeps it separate from words.

## Evidence and limits

Run `python3 replay27.py results/initial28.csv` and `python3 -m unittest test_words` on goblin. The [ledger](../results/proofs28.csv) contains 27 direct word proofs, 20 word-map proofs, four map lifts, one seeded map and six projection proofs. Every total row also passed evaluation at zero. These sufficient rules establish normalization. They do not give a practical bound on the size of an expanded word or its normal form.
