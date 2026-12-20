# 6 · When one iterator undoes another

[Guide](README.md) · [Depth prover](../../drain41.py) · [Descent predicate](../../levels38.py) · [Countdown](../../stacks41.py) · [Case studies](../110-depth.md)

**Claim.** Several syntactically recognized families return literal Church numerals for n ≥ 2. Check 0 and 1 separately. On the [359-expression comparison](../161-reach.md) depth rules had 30 wins, 29 unique. All 16 countdown wins were unique. Both exploit the fact that *two* enormous counts can be compared without evaluating either loop.

## A depth that self-application consumes

In case 291 set M = Cₙ and X₀ = M. Apply the first update n times, then the second n times.

    Xᵢ₊₁ b = b M Xᵢ                 D x = x x

Assign depth zero to numerals of index at least two. A constructor built from a predecessor at depth i−1 gets depth i, and any positive composition power keeps that depth. The goal is to prove that a positive-depth operator applied to any member brings the maximum of the two depths strictly down. A numerical operator preserves right depth by forming a power or another numeral.

The syntactic test walks the body tree over b, the preceding level and M. Mark b. An application inherits the mark of its right child. If the right child is marked, its left sibling must be independent of b. Require an unmarked root. For b M Xᵢ both applications have unmarked right children.

**Descent lemma.** Induct on the maximum depth h. First, a new operator at h acting on a lower argument evaluates an expression entirely of lower values. Every further copy in a composition stays lower. Now consider an argument at h and handle operator depths i = 1,…,h in increasing order. Unmarked leaves are lower. At an unmarked application, the right value is lower, so the first case or the outer induction applies. A marked right side can only meet an independent operator built at depth at most i−1. If positive, that operator has already been handled by the inner induction. If numerical it can preserve h. Thus every subtree stays within h and the unmarked root strictly drops. Repetition preserves the drop.

## Infer what the consumer can do

For the outer expression `drop` propagates three facts at incoming h > 0. The state variable has exact depth h, trees made solely of M are below h, and the weakest fact is depth ≤ h. A left child known equal to h or a right child below h guarantees a strict drop. A purely numerical left child preserves the right fact. Otherwise retain just ≤ h. At zero every permitted tree stays numerical. In D x the left x already suffices. Hence n steps consume at most n levels, including the case of reaching zero early.

The driver factors numerical iteration chains, checks the producer and consumer, and peels trailing numerical arguments when possible. A related rule consumes a producer still missing its numerical seed on the first step, then uses n−1 more steps and a final argument. Another tries up to twelve simplification passes on G X I with X free. If it gets X, induction cancels two loops of equal length exactly.

A second measure in the same driver handles stacks Kʲ N with N numerical and K x y = x. Propagate an upper bound j+c with a flag permitting I. A new constant binder adds one. Application of two stack bounds c,d gives max(c−1,d), since a nonempty stack loses one wrapper and a numeral acting on a stack preserves its bound. An inductive predecessor known to preserve every depth can be applied directly. A successful body must finish with excess zero and exclude I. [Note 110](../110-depth.md) gives the specialized boundary and composition rules as well.

## A countdown with a finite boundary

Now change the bottom of the stack to **I**. Put S₀ = I, Sⱼ₊₁ = K Sⱼ. Then S₁ = C₀. In [case 151](../102-countdown.md) the map x ↦ x x K I starts on M and runs H = n^(nⁿ) times. The first step builds S_d for d = nⁿ. When the current depth exceeds three the head discards three operands, removing exactly three wrappers.

The parser recognizes four patterns. Put t = I or x I. The steps x x K t, x (x K) t and x (x (x K) I) on M give (d,r) equal to (nⁿ,3), (n²,2) and (n²,1). The step x ((x K) t) uses the seed index as d and r = 1, allowing M or M M. These calculations use repetition of K to add wrappers and the fact that a numeral acting on I gives I.

Check H ≥ d and H ≥ n² using the nested iterator factors. Every nontrivial application tree of M has index at least nⁿ and every factor has n's parity. After the first move and J = floor((d−1)/r) ordinary countdown moves, the state is S_b with b = d−rJ in [1,r]. There are H−1−J moves left.

Reduce the step on all S₀ through Sᵣ to a closed transition table. Require two moves from S₁ to return to S₁. Checking d modulo 2r fixes b and the remaining parity. For square d and r = 2 keep only 0 and 1 modulo four. At r ≥ 2 at least two moves remain, so try two or three according to parity. At r = 1 try zero or one. Requiring S₁ for every allowed case proves the claim for arbitrarily many extra pairs of steps.

```python
import blc, drain41, round6, stacks41

a = blc.parse("00010110000110100101100000010110111011010")
b = blc.parse("00010101011010100001010110100000110001010")
assert drain41.decide(a) == "rank" and stacks41.decide(b)
assert all(round6.point(f, i) for f in (a, b) for i in (0, 1))
```

The countdown determines an exact tail answer. Depth descent alone can prove shape while leaving the numerical index entirely unspecified.
