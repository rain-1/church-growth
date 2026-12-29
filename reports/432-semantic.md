# 432. A recursive type that can be checked without trusting its inventor

One checker answers two questions. Does a closed BLC program have a full β-normal form? Can a function be iterated arbitrarily many times on a fresh variable and still have a full β-normal form? The second question gives a totality theorem on Church inputs. Both answers are sufficient conditions. A failed search leaves the question open.

[Search](../semantic_types.py) · [Checker](../semantic_check.py) · [Benchmark](../results/semantic-bench.csv) · [Larger search](../results/semantic-deep.csv) · [Lambweh overlap](../results/semantic-overlap.csv)

## An equation worth keeping

Consider $B_r=\lambda a b c.a(b^{[r]}c)$ for $r\ge1$. The brackets denote iteration. We want a carrier for B itself, so that one calculation proves a statement about every Church numeral. Work with open terms modulo β-conversion, without η. Write R for terms with a full normal form headed by a free variable, with no initial lambda. Let H be all terms with a full normal form. All sets below contain R and are contained in H.

Let $P$ solve $P=R\to P$, let $U=R\to R$ and put $S=U\to P$. Here an arrow is the set of terms taking every member of its domain into its codomain by application. If $a\in S$, $b\in U$ and $c\in R$, then $b^{[r]}c\in R\subseteq U$, hence $a(b^{[r]}c)\in P$. Therefore $B_r a b\in R\to P=P$, and $B_r$ preserves S. The recursive occurrence of P sits to the **right** of the arrow. There is a monotone fixed point.

This is a hand-sized example of what the [synthesizer](../semantic_types.py) looks for. Its actual equations can have auxiliary nodes and intersections. In particular it finds recursive witnesses for the operator of [wrapper 14](434-shifts.md). A proof about B does not establish that its self-applicative launcher uses only allowed arguments.

## Why signed cycles suffice

The interval $[R,H]$ is a complete lattice. Interpret the empty join as R and the empty meet as H. Every arrow between two members is a member. For the lower bound append a normalizable operand to a rigid head. For the upper bound test the function on a fresh variable. If that application has a full normal form, normal order must reach a rigid head or a lambda in the function position. In the first case its old operands must normalize. In the second the fresh operand simply opens the binder with a new name. The function itself has a normal form.

Consider finitely many equations built out of joins, meets and arrows. Draw an edge from each left-hand side to each dependency. A domain occurrence reverses sign, a result preserves sign. Keep both edges if a dependency occurs both ways. Require an even number of reversals around **every** cycle.

Solve strongly connected components in dependency order. In one component color a vertex arbitrarily and propagate, changing color precisely on reversing edges. This is consistent because two disagreeing paths could be followed by the same return path, giving a negative cycle. Reverse the lattice order at vertices of the second color. Now every coordinate function is monotone in the product order, since an arrow reverses its input and preserves its output. External dependencies have already been fixed. The product is complete. Taking the meet of the pre-fixed points gives a fixed point by monotonicity. Proceed to the next component. This only proves existence, which suffices for typing.

A self-reference under an odd number of domains fails this test. In particular an arbitrary equation $X=X\to X$ cannot justify self-application by this rule. The tests reject both $\Omega$ and $\lambda x.\Omega$. The latter already halts at weak head.

## How to check a proof

Each slot i denotes a type $V_i$. The certificate includes a finite syntax derivation. Variables point back through lexical scope. An application gives both subderivations and a result slot. A lambda label l has a **nonempty** list of branches, each specifying a binder slot x and a full derivation of the body with result slot y. A branch claims $V_x\to V_y$. Let $I_l$ be the intersection of its branch arrows.

There are two formats.

* **Join.** Row i is a set of lambda labels and $V_i=\bigcup_{l\in i} I_l$, with the empty-row convention above. Row inclusion proves type inclusion. A lambda's own row must contain its label. For a call with slots $(f,a,b)$, every label in row f needs a branch $(x,y)$ with $V_a\subseteq V_x$ and $V_y\subseteq V_b$ by row inclusion. If f has empty row, the call is rigid because its operand normalizes.
* **Meet.** Row i is a set of demanded pairs and $V_i=\bigcap_{(a,b)\in i}(V_a\to V_b)$. Reverse row inclusion proves type inclusion. Every demanded arrow of a lambda needs a supporting branch with the same two inclusion tests. Each call requires its exact pair in the function row.

Expand the equations to check signs. At any fixed point, prove the derivation by ordinary induction on its **finite tree** under arbitrary simultaneous substitutions meeting the binder slots. For a lambda, extend the substitution by any argument in each branch domain and use the body induction. Even a lambda with no demands in meet mode has a real branch, so it normalizes by testing that branch on a fresh variable. For an application use its checked row rule. Every slot is inside H. There is no induction on the possibly cyclic semantic graph.

The optional iteration goal adds a call $(root,h,h)$ for an inferred carrier h. Then $t^{[k]}z$ normalizes for every $k\ge0$ and every $z\in V_h$, in particular a fresh rigid. Consequently $\lambda n.n\,t$ has a full normal form on every Church input, since its output reduces to $\lambda z.t^{[k]}z$. This gives neither strict numericality nor permission to start with an arbitrary closed seed. For open blocks one free variable may stand for any rigid, which belongs to every slot.

## How to find a proof

Label each lambda, seed a lower set with its own label, and seed a demand at every application. Propagate labels forward and demands backward along inclusions. When a label and demand meet, instantiate the body, include the actual operand in its binder and its result in the call result. Instances are shared by the last c syntactic call sites. Captured binders retain their slots. Instantiate every still unused lambda on an empty history and repeat to saturation. Try both equation formats from the same propagation. The independent replay reconstructs the obligations and checks the signs.

The baseline tries $c=0,1$ at the source and after each of at most six compatible inside-out β passes. Each pass visits children first, then contracts once at an application if the left child has become a lambda. A pass can do many contractions. The search caps slots and queue removals at 5,000 each per attempt. The pass limits its child-size sum and substitution result to 300 nodes. A β pass preserves existence by confluence, even if it erases a diverging operand. There is no claim of strong normalization.

The [ledger](../results/semantic-bench.csv) stores the first witness, the first acyclic witness if found, and the first recursive witness encountered **before stopping at an acyclic one**. Recipes give pass count, history depth, format, slot count and number of vertices in cyclic components. Slot counts measure one proof, without a minimality assertion. Only the first witness is archived per successful row. The [larger run](../semantic_deep.py) tries $c=2,1,0$ and 20,000 at the two limits, stopping at first success. It targets baseline misses in the composition and open panels, plus all 69 remaining wrappers from 429.

## Results

Use [Lambweh 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7). The open panels select precisely `full == unknown` in `results/halting/remaining*.csv`. Search always uses the original input. The first two control panels are `results/ranks/types.csv` and `results/halting/normal.csv`. Entries can overlap between panels.

| Panel | Inputs | Acyclic at baseline | Extra with cycles at baseline | Further at larger limits |
|---|---:|---:|---:|---:|
| Rank controls | 464 | 406 | 20 | — |
| Normal controls | 177 | 3 | 2 | — |
| [Church composition pilot](427-composition.md) | 331 | 158 | 5 | 10 |
| 45 bits | 23 | 0 | 0 | 0 |
| 46 bits | 101 | 0 | 0 | 0 |
| 47 bits | 557 | 9 | 2 | 0 |
| 48 bits | 1,169 | 15 | 3 | 2 |
| 49 bits | 2,341 | 32 | 5 | 3 |
| 50 bits | 5,013 | 50 | 8 | 11 |

Of the 9,204 archived full questions, **140** now have checked witnesses here. The first run found 124, of which 18 had no acyclic proof in that schedule. The ablation only measures this bounded search. The 69-wrapper run finds [row 47](435-five-ranks.md), already counted among the 49-bit hits. Neither [136](433-mixed.md) nor [14](434-shifts.md) closes. Across all panels 718 first proofs and 27 larger-run proofs cover 743 distinct inputs.

For a separate overlap check, the local Lambweh `results/rankings` files after its note 173 still list **80 of the 140** as full questions with weak head settled, across 59 distinct stored goals. They split 5, 16, 19, 40 by size from 47 through 50. Of the 80, 53 have baseline acyclic proofs, 15 were added by allowing cycles and 12 by the larger search. The other 60 are absent from this later list. The [crosswalk](../results/semantic-overlap.csv) records the intersection, without inferring any verdict from absence. These numbers measure coverage of two named snapshots. Global priority is unknown. The Lambweh files are unchanged.

In the 331-case pilot the two runs together prove 173 cases. [Finite calls](../results/semantic-calls.csv) at 20,000 operations proves 170. The intersection has 165, leaving **eight type-only and five calls-only** relative to those runs. Of the eight, [segments](429-separator.md) already cover $(2,aaab)$ and $(2,aaaab)$. The six remaining additions to that pair of methods are $(2,abaa),(2,baaa),(2,bbaa),(4,bbab),(5,bbab),(2,baaaa)$. Adding the three methods gives 179 distinct proofs including the segment-only case $(2,bbba)$. Different methods count different operations.

## Replay

Run from the repository root with Python 3.11 or later. These experiments used Python 3.15.3. The first run checks the [saved proofs](../results/semantic-proofs.jsonl.gz) and redoes the finite-call comparison. The second checks the [additional proofs](../results/semantic-deep.jsonl.gz). The CLI takes literal BLC.

~~~sh
python3 -BO test_semantic.py
python3 -BO semantic_audit.py ../lambweh | cmp - results/semantic-calls.csv
python3 -BO semantic_deep.py
python3 -BO semantic_types.py 0100011000011100110100010 > /tmp/sem.json
python3 -BO semantic_types.py 0100011000011100110100010 --replay /tmp/sem.json
~~~

To repeat the search in a scratch checkout with the pinned sibling, run the following. The pack and larger search commands regenerate their archives. For the optional last command supply the later local ranking snapshot separately.

~~~sh
python3 -BO semantic_bench.py ../lambweh 4 > /tmp/sem.csv
cmp /tmp/sem.csv results/semantic-bench.csv
python3 -BO semantic_audit.py ../lambweh --pack > /tmp/calls.csv
python3 -BO semantic_deep.py 6
python3 -BO semantic_overlap.py ../lambweh/results/rankings > /tmp/overlap.csv
~~~

The [tests](../test_semantic.py) compare the signed graph check against reachability on all 262,144 signed graphs on three vertices and the β pass against named substitution on the 10,474 closed sources through 23 bits. They include malformed evidence and an iterator goal substituted for an ordinary proof. The mathematical soundness argument is handwritten. These are replayable Python certificates, without a Lean formalization.
