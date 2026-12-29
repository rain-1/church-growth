# 435. Five ranks for wrapper 47

**Wrapper 47 has a full β-normal form smaller than Melo's.** We count unshared BLC bits, without η. A normal form also implies weak-head termination for this closed input. The original ledger already recorded weak-head termination.

~~~text
0100011010000110011000000111000011100111100111010
(λu.u u) (λx.x (x B))
B = λa b.a (λc.b (a (b c)))
~~~

[Source roster](../results/segments-open49.tsv) · [Certificate archive](../results/semantic-deep.jsonl.gz) · [Rank calculation](../semantic_price.py) · [68 remaining programs](../results/semantic-open49.tsv)

The [new prover](432-semantic.md) spends four compatible β passes and finds a join certificate with 227 slots. There are 264 syntax nodes, **63 lambdas and just five ranks** in the reduct. The size of the type graph alone would be a poor estimate of the number of rounds required by the proof below.

## A quantitative rule for join certificates

Take any closed β-reduct with an acyclic join proof and exactly one branch per lambda. Use the labels, binder slots and body slots of 432. For each lambda l draw edges to all labels in the rows of its binder and its body result. The branch at l contributes both dependencies to its own type, since l occurs in its own row. For an edge from l to k choose the binder or body row of l containing k. In the type graph that row depends on both the binder and body rows of k. Thus for a cycle of labels the chosen rows themselves would form a cycle, contradicting acyclicity. Equivalently, one can compute the ranks directly and require this smaller graph to be acyclic.

Assign a sink rank one and every other label one plus the maximum rank of its successors. The degree of a redex is the rank of the lambda at its head. We claim that contracting a redex of degree d can only create new redexes of **strictly lower** degree, apart from copies of redexes already inside it.

Here are the details that let a flow proof give a size bound. Retain the original label on every copy of a lambda. At each position allow its actual row to be widened by inclusion. The invariant is that a lambda's label is in its row, the body fits the recorded body row, and every possible head of a call admits the argument row in its recorded binder row and has body row contained in the call result row. A variable uses its binder row. Initially this is exactly the single-branch join check. At a contraction the operand fits the eliminated binder's row, so substitution at every occurrence is legal by widening. The substituted body fits the old result row. Renaming to avoid capture changes none of these claims. The annotations of surrounding applications can therefore be retained.

There are only two new boundaries. An operand lambda installed at a variable in operator position has a label in the binder row. A lambda returned to an outside waiting argument has a label in the body row. Both are successors of the eliminated label, as required. Existing redexes wholly inside the operand or body keep their labels.

Process all redexes of current maximum degree, inside before outside. No redex of this degree remains after the round. The local argument above also handles several nested contractions in the same round. The size estimate of [413](413-bridge.md) applies directly. A round on s nodes gives at most $2^s$ nodes by structural induction. A contracted node costs at most the product of its developed body and operand sizes, while an untouched constructor costs one plus the sum of its developed children. Thus a rank bound gives a bound on the number of exponentiations, even when the proof uses **sets** of possible operators.

## Price

Let $A_1=2$ and $A_{i+1}=2^{A_i}$. Start below $A_4$ nodes and apply at most five rounds. The final tree has fewer than $A_9$ nodes and hence fewer than $A_{10}$ bits since a closed tree with s nodes costs at most $s(s+1)$ bits. This is below the lower bound for Melo in 413. The result is a loose upper bound. We have no exact size for this program.

With [13](429-separator.md) and 47 counted since [426](426-wrapper.md), the 455,033-program census now contains 230,046 below Melo, 224,918 full divergences, Melo itself and 68 open. This comparison concerns that wrapper family only.

## Replay

~~~sh
python3 -BO semantic_deep.py
python3 -BO semantic_price.py > /tmp/semantic-open49.tsv
cmp /tmp/semantic-open49.tsv results/semantic-open49.tsv
~~~

The [rank script](../semantic_price.py) takes the witness in the wrapper panel, checks the literal row identity, replays its β passes and join derivation, requires a single branch throughout and computes all ranks. It prints the row number, source and the triple (264, 63, 5). The size lemma above is a handwritten argument. Cyclic proofs, multiple branches and meet proofs are outside this quantitative rule.
