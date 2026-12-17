# A substitution calculus for terms that cannot normalize

Consider a closed program on Cₙ = λf z.fⁿ z. We require a full β-normal form without η. A head loop suffices for failure, but many of the 29-bit examples immediately expose a lambda. The [checker](../persistent.py) gives finite derivations that a redex will persist even under those binders.

## Four judgments

Write ? for no restriction. D is the goal. Its terms cannot have a full normal form. P is an auxiliary class containing D. The optional class B allows unused binders. N includes all positive numerals. All rules within a proof use the same mode, either with B or without B.

| Operator | Operand | Result |
|---|---|---|
| D | ? | D |
| P | P | D |
| P | B | P |
| B | ? | P |
| N | N | N |
| N | P | P |
| N | D | D |

For a lambda check its body with the newly bound variable given each prescribed assumption.

| Desired class | Required input → body judgments |
|---|---|
| D | ? → D |
| P | P → D and, in wrapped mode, B → P |
| B | ? → P |
| N | N → N, P → P and D → D |

We may weaken D to P, or any class to ?. The checker uses a sufficient subset of these rules. For instance it recognizes N abstractions by the syntax of positive numerals. This is sound. If f has N, iterating it any positive number of times preserves N, P and D. If f has P, iteration on a P gives D, and iteration on a B gives at least P. If f has D then any nonempty iteration has D. These are exactly the obligations for λf z.fᵐ z. Zero would fail the last test.

There is a shortcut for an explicit redex (λx.M) V. If V checks at a class and M checks at the desired class assuming that class for x, the redex may receive the desired class directly. This allows a proof to use information about the actual operand.

## Soundness

Substitution preserves derivations. Replace a variable by a term certified at its assumed class and substitute its derivation at the variable leaves, renaming binders to avoid capture. The ? assumption permits any replacement.

Now take a term of class D with only unrestricted free variables. Follow normal order at the head, including under leading lambdas.

* An application with a head redex retains its judgment after contraction. For the shortcut this is substitution. For a table rule invert the operator's lambda judgment and use the matching body obligation. Weakening from D to P is sound here because ? → D also meets every P obligation. If the operator must first take a head step, its judgment is preserved by the same argument on its smaller derivation.
* A variable head is impossible. An unrestricted variable supplies none of the operator judgments in the table. A variable by itself cannot have D either.
* At a leading lambda with judgment D the body still has D under an unrestricted variable. Descend under that binder.

Thus after finitely many binder descents there must be another head contraction, and the argument repeats. The resulting infinite leftmost outermost reduction excludes a full normal form by standardization. The argument permits erasing terms and does not assert failure of weak head evaluation in every case.

## An automatic trajectory

Suppose the step λx.E is iterated n times on a positive numeral expression, and its body can refer to the positive input. Check these three judgments.

    x : N  gives  E : P
    x : P  gives  E : D
    x : D  gives  E : D

The first step enters P. The second enters D permanently. After direct normalization at zero and one the domain is exactly {0,1}.

For example let E = x (λy.y (x y)). Assuming x has N, the inner lambda has P because y:P gives x y:P and then y (x y):D. Thus E has P. With x:P the inner lambda still has P, so E now has D. With x:D the operator alone suffices. This check works in the mode without B. It also settles three siblings in [the six arrangements](19-ranks.md) and three more programs at 29 bits.

As another example λx.x (x (K x)) has P in wrapped mode. For x:P, K x has B and x (K x) has P, giving D. For x:B, both calls headed by x have P. Self-application therefore has D. This subsumes a hand proof used at an earlier size.

## Limits and replay

The rules are deliberately incomplete. The checker chooses a single result at each syntax node. A failed derivation gives no verdict. A proof about positive inputs is paired with a separate proof at zero. Whole closed programs of class D remain in D on any input.

Run `python3 -m unittest test_rank` and `python3 replay27.py results/exploratory/scan29.csv` on goblin. The [29-bit ledger](../results/proofs29.csv) records the chosen rules. The [transfer ledger](../results/transfer30.csv) includes 100 direct persistence proofs with or without a preliminary root contraction, 17 trajectories and five earlier proofs transported under an unused binder.
