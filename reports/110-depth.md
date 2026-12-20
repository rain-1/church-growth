# Two iterators, one depth budget

Case 291 of the [41-bit list](../results/cases41.csv) starts at X₀ = M = Cₙ. First take n steps of Xᵢ₊₁ b = b M Xᵢ. Then apply D x = x x to the result n times. Self-application can be dangerous, but here **each self-application at positive depth decreases depth**. The second loop finishes the job the first loop set up.

Throughout, the result must have a full β-normal form literally equal to a Church numeral. No η reductions are used. The following claims concern n ≥ 2. [Round 11](../round11.py) also checks 0 and 1 separately. N denotes an arbitrary numeral of index at least two, K a b = a and I x = x. The prover is [drain41.py](../drain41.py).

## Proving a decrease for an entire expression

Give a numeral depth zero. Give a new function λb.E(b,X,M) depth i if its predecessor X has depth i−1. Allow any positive composition power at the same depth. Different numerical seeds are allowed. The constructor must pass [the descent check](../levels38.py) from [note 81](81-squares.md).

For clarity, mark a body subtree if its rightmost leaf is b. A marked right operand must have a left operator independent of b, and the final body must be unmarked. These conditions imply that application with a positive-depth left side strictly lowers the maximum depth. A numerical left side preserves right depth.

Induct on maximum h. First a new operator at h acting on a lower argument uses only lower values, and so do its repetitions. With an argument of depth h, handle positive operators from depth 1 through h in increasing order. In each body, an unmarked subtree is below h. Indeed, if the right is lower then either the left is lower as well or the just-proved top-on-lower case applies. A marked right can only be used by a b-independent operator, of depth at most i−1 for the current operator depth i. A numeral there can preserve h. A positive operator there has already been handled. Thus the whole body drops below h and further repetitions stay below h. This argument also allows constructing each new level as a numerical power of the displayed abstraction.

The outer loop can be **any application tree of its state and M** that passes the following small calculation. At incoming positive depth h the state is exactly h. A tree of M's alone is numerical. At an application, a left side known to have depth h or a right side below h guarantees a strict decrease. A numerical left side preserves right depth. Otherwise keep just the upper bound h. Starting at depth zero every such tree remains numerical. Hence n or more decreasing steps suffice. Case 291 takes the shortest possible argument for self-application, where the left side has depth h.

A related rule handles a seed which is the n-fold constructor still waiting for its initial numeral. In the first outer step every such occurrence must receive a numerical seed. The resulting tree has depth at most n. The remaining n−1 steps and one trailing numeral suffice. This proves case 204, where the constructor is R a b = b a and the outer step appends two copies of M.

## A different measure for constants

Write Sⱼ for Kʲ N. This is a stack of j unused binders above a numeral. Case 38 uses

    X₀ = M
    Xᵢ₊₁ b = Xᵢ (K b) Xᵢ b
    answer = Xₙ M M.

We prove simultaneously for **every** j that Xᵢ sends Sⱼ to some S_d with d ≤ j. At height zero a positive numeral preserves any nonempty constant stack under composition and takes numerals to numerals. For the step, Xᵢ (K b) gives depth at most j+1. If at least two binders remain, the next two arguments remove two. With one binder, the intermediate numeral acts on b. With zero, the numeral iterates Xᵢ on b, arbitrarily many times. The induction hypothesis applies at every intermediate depth. Each path gives the same bound j.

The checker propagates an excess c meaning depth at most j+c, with a separate flag permitting I. Wrapping a stack adds one. Applying a stack of excess c to one of excess d gives excess at most max(c−1,d), since zero depth uses the right value or gives another numeral. Allowing I on the left preserves this bound. I is possible as the answer only when allowed on the right. Applying Xᵢ to a stack preserves its bound. The two-operand calculation above handles a stack applied to Xᵢ and then to a stack. The checker accepts only final excess zero without I. Seeds N, I and K M satisfy the starting invariant.

## Case 64 and a moving boundary

Change the step to Xᵢ₊₁ b = Xᵢ b (Xᵢ (K b)), starting at N. Let dᵢ(j) be the output depth on Sⱼ. Then d₀(j) = j. If dᵢ(j) is positive, the next value is one less. Otherwise it is dᵢ(j+1). The solution is

    dᵢ(j) = j−i                 when j ≥ i
             (i−j) modulo 2     when j < i.

Substitution verifies both branches, including j = i. At j = 0 the result therefore has depth zero or one forever. One more numeral guarantees depth zero. This program needed the extra argument, whereas case 38 did not.

## The other finite checks

* **Inverse.** If the open term G X I β-reduces to X with X and M free, n applications of the map x ↦ x I undo exactly n iterations of G. Cases 286 and 287 use this proof.
* **Delay.** In case 285 the constructor is G X b = K (X b). The first I after n levels yields Kⁿ I. The remaining n−1 copies leave K I, exactly C₀.
* **Append.** In case 233 the seed H is the q-fold iteration of G x y = x y M. Thus H x y appends q copies of M to x y. The first D gives H H, a function appending 2q copies of M to its argument. Its self-application gives a tree of M's, and further D steps preserve numerals.
* **Strip.** Case 294 builds a stack by iterating x ↦ x K x on M. The first step gives Kⁿ M. A subsequent step removes two wrappers at depth at least two, fixes depth one, and restarts the stack at depth zero. Depth never exceeds n. At least n copies of D remove all wrappers and preserve numerals thereafter.
* **Compose.** In cases 280 and 281 the map G takes a and b to either composition a ∘ b or b ∘ a. Starting at I, i applications of G give a function mapping b to its i-fold composition. After the first application this is an actual two-binder numeral by β reduction. Iterating the update x ↦ P(x) G I, with P a nonempty application tree of x's, therefore preserves positive numerals.

The claims require the syntactic hypotheses of the individual rules. They give no relative order of the resulting growth functions. Run `python3 -m unittest test_round11.Mathematics.test_consumers` and `python3 round11.py`.
