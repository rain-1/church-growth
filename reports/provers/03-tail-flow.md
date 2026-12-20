# 3 · One graph for an entire divergent tail

[Guide](README.md) · [Flow checker](../../tail_flow.py) · [Census application](../30-six-inputs.md) · [Lambweh flow](https://github.com/rain-1/lambweh/blob/master/reports/provers/04-flow.md)

**Claim.** Given a closed program F and h ≥ 0, success on F applied to the following grammar proves F Cₙ has **no full β-normal form for any n ≥ h**.

    λf x.fʰ B          B → x | f B

Taking the second arm j times before taking the first generates C indexed by h+j. The variable references stay within the same pair of binders. This simple description of the input is why an infinite universal statement fits inside a finite graph.

## An example where head divergence would be the wrong goal

Let D = λu.u u and take F = λn b c.D (λd.b (d d)). The input is ignored. Every result exposes two lambdas. Put E = λd.b (d d). Under the binders D E reduces to E E, which reduces to b (E E). The rigid b can never erase its operand. A finite normal form would have to contain itself as a proper subtree. Full normalization fails for every n although weak head succeeds.

## Represent unknown calls and unknown inputs together

Number syntax occurrences in preorder. Compile the grammar variable to a choice site whose second branch contains a back edge to that site. A site is (occurrence, environment, history). An environment is a tuple of addresses. An ordinary address records the receiving lambda and a list of the last k calling occurrences. A value is a lambda occurrence with its captures or a neutral marker N meaning a rigid head with normalizable operands. Seed the fresh variable address with N.

Maintain possible values V at sites and addresses, active sites, sites required for full readback, and sites that might have normal forms. Start with the root active and demanded. Use four worklist events, for activation, demand, value arrival and possible normality.

* A variable receives V from its address. A lambda contributes its closure. A choice receives the values of **both** arms in the same environment and history.
* At an application activate the operator. For each arriving lambda, prepend the caller to the history and retain at most k calls. Link operand values into the formal address. Activate the body under that address followed by the captures. Link body values back to the application.
* If the operator may be neutral, demand full readback of its operand. Only possible normality of that operand permits the neutral marker to reach the application.
* To read back a neutral, allow a normal form immediately. For a lambda, demand its body with the fresh rigid address prepended and history reset to the distinguished readback call, truncated to k. Possible normality of that body implies possible normality of the lambda site.

An edge propagates earlier facts when created and future facts when they arrive. The same applies to a call waiting for operator values or a readback waiting for a body. This distinction keeps erased operands from becoming obligations for a positive answer.

Ordinary allocation can conflate unrelated thunks. Forwarding a variable operand to its current address can prevent some of these mergers. `find` tries both policies at depths zero through six by default, with 3,000 worklist iterations per attempt. Other modes can derive an address history from the receiving closure's captures or from both environments.

## What makes the negative result sound?

At saturation the checker revisits every active site. It checks every inclusion, both arms of each choice, every operator transfer, and all demanded readback conditions. It requires the root to be demanded and absent from the possible-normality set. An unfinished worklist gives no proof.

Fix any one finite expansion and suppose its normal-order derivation succeeds. Project the derivation onto this graph. By induction on its subderivations, forcing a variable receives the concrete result through its binding edge, a call follows an included operator closure, and reading back a rigid spine includes all required arguments. At a grammar choice take the inclusion belonging to the selected arm, descending the finite expansion. Hence the root must have a normality fact. The contradiction excludes the entire tail. Allowing different lengths on different visits only enlarges the possible result set.

```python
import blc, tail_flow

F = blc.parse("000000010001101000011110011010")
p = tail_flow.find((F, tail_flow.tail_input(0)))
assert p and p["rule"] == "nf_flow"
assert tail_flow.find(((0,), tail_flow.tail_input(0))) is None
print(p)
```

This transfer of a Lambweh technique proved 559 entire divergent tails in the [32-bit ledger](../30-six-inputs.md). To assert a domain exactly equal to [0,h), prove every earlier input normalizes separately. A possible abstract return proves neither a real success nor the existence of even one good input.
