# 413. From a termination proof to a bound on the answer

An old 39-bit divergence proof settles **ten** new 49-bit comparisons. A 43-bit simple-type proof handles **fourteen** more, once we add a quantitative lemma. The traffic goes both ways. Our first combined set of ledgers gives **89 answers** on the 2,341 inputs for which the published Lambweh halting experiment still lacked a full-normalization verdict. [414](414-roots.md) adds another 32.

We compare full β-normal forms, without η, counted in unshared BLC bits. All references to Lambweh here use [revision 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7). These comparisons measure coverage against that archive. They do not establish priority. They do not update Lambweh itself.

## Two useful ancestors

The [346 open sources](411-wrapper.md) have 217 distinct targets after selected β-reductions. A shorter target may already have a verdict.

~~~text
010001101000011001100000010111101000110
0100011010000110011000000111001110000111010
~~~

The first is the [39-bit stack replacement](https://github.com/rain-1/lambweh/blob/02892ad/reports/04-replacing-a-stack.md). It diverges even at weak head. All ten sources reducing to it lack a full normal form by confluence. For the second, [Lambweh note 32](https://github.com/rain-1/lambweh/blob/02892ad/reports/32-beta-types.md) identifies an iteration of simply typable terms. That gives termination, while the competition also needs an upper bound.

### A bound from the type graph

**Lemma.** If the [monomorphic inference check](https://github.com/rain-1/lambweh/blob/02892ad/beta_types.py) succeeds on a closed β-reduct with fewer than 1,000 syntax nodes, the original program normalizes below Melo.

Here is a deliberately loose bound. Give each atom height zero and an arrow height one plus the greater height of its children. The inference equations introduce one arrow per abstraction or application. Unification with occurs check represents the result as an acyclic graph of these arrows. Assign one atom to all remaining unknowns. Thus all type heights are at most 1,000, even when expanding the graph into a tree would duplicate many arrows.

Give a β-redex the height of its operator type. In one round contract all redexes of greatest height d, processing the ones in the body and argument before substituting. A new redex where the argument replaces a head occurrence has operator type the domain of the contracted arrow. A lambda returned into a waiting application has operator type its codomain. Both are proper subtypes. Copied redexes already had height below d. Unchanged subterms retain their types by the substitution lemma. Thus no redex of height d or greater remains. At most 1,000 rounds suffice.

One round maps s syntax nodes to at most $2^s$ nodes. Induct on the syntax. At a contraction the reduced body's size times the reduced argument's size bounds substitution, including the case of no occurrences. At other nodes add the children's bounds and one, which also fits. With $A_1=2$ and $A_{j+1}=2^{A_j}$, the initial size is below $A_4$, hence the final tree has fewer than $A_{1004}$ nodes. A closed tree of size s costs at most $s(s+1)$ bits, below $A_{1010}$ here.

For comparison use $d_0(x)=x^2$ and $d_{i+1}(x)=d_i^{[x]}(2)$ from [386](386-melo.md). Then $d_1(x)=2^{2^x}$ and $d_2(x)=A_{2x+1}$. In particular $d_3(2)=d_2(A_5)>A_{1010}$. Melo's numeral index already exceeds this at the second iteration of $F(n)=2^{d_n(2)}$, since $F(2)=A_6$ and the rows increase. Confluence transfers the size bound back to the original source.

All 23 successful sources in this pass need just **two** bottom-up simplification passes and no initial head steps. They represent ten distinct targets. Fourteen share the second literal above. This test can reject a candidate without constructing a single node of its final normal form.

## Two further bounds from factoring out closed operands

Three more sources had positive normalization evidence. For two of them the exact mode of [Lambweh's factored evaluator](https://github.com/rain-1/lambweh/blob/02892ad/return_bounds.py) succeeds in 2,508 and 2,741 distinct calls. It moves binder-independent subexpressions into a closure's stored arguments. Saturating the resulting rule substitutes those arguments and its new input back into the original body. This implements the same β-step. A partial application stands for a lambda. A neutral stands for a rigid spine with normalizable arguments. To read a closure, apply it to a fresh rigid variable and read the answer. To append an argument to a neutral, first read that argument. Finishing all of these requests suffices for full normalization.

The only conflation is of rigid spines, whose internal syntax is never inspected. As in [396](396-residual.md), a completed request can be replayed for any concrete representatives of its input values. This follows by induction in completion order. There is no assumption of success for an active call. With at most 3,000 distinct calls, the inlined replay has depth at most 3,001 including the root. Each local body has fewer than 100 nodes here. Factoring replaces subtrees by parameters and adds at most one application per captured piece at its creation site. Even allowing 1,000 children and 1,000 allocated graph nodes per request gives fewer than $2^{40000}$ graph nodes. The binary tree readout and its quadratic bit bound again fit below $A_{1010}$. For the third source a larger shared readout directly gives **255,002,909,804,448,037,778,411,224,125,034 bits**.

## Reconciliation

The [ledger](../results/bridge49.tsv) retains all 346 wrapper questions and the 46 feedback questions from [412](412-clock.md). A source may appear in both. The witness column gives the key actually used. Short keys consult the through-44 database. Sweep keys refer to the reconstructed 49-bit archive. Five further divergences transfer by [finite η contraction](https://github.com/rain-1/lambweh/blob/02892ad/reports/139-eta.md). That test only transfers nonexistence of a full β-normal form. We never measure a contracted answer.

| Additional method for the wrapper | Sources |
|---|---:|
| Shorter β-equivalent divergent target | 127 |
| Published divergence on a member of the group | 38 |
| Shorter η-contracted divergent target | 5 |
| Simply typed reduct | 23 |
| Exact factored calls | 2 |
| Larger shared tree budget | 1 |
| Still open | 150 |

The 455,033-program census now has **230,042 below Melo, 224,840 full divergences, Melo, and 150 open**. The latter are 150 distinct targets in this grouping, 20 from closed B and 130 with x captured. Among the feedback probes another 21 published divergences bring the tally to 268 full divergences, 33 smaller answers and 25 open at this stage.

## In the other direction

Start from [27,085 original inputs](https://github.com/rain-1/lambweh/blob/02892ad/results/sweep/remaining49.csv.gz). Reconstruct the join of the published thin, development, lazy, intensive and deep proof lists. Check the η evidence, the residual list after pairs, the swarm list of open full questions and finally the full unknowns in [the halting archive](https://github.com/rain-1/lambweh/blob/02892ad/results/halting/remaining49.csv) after all eight decision files. The archive has 2,709 rows. Of those, 368 already have full divergence and still need a head answer. Our denominator is the other **2,341**. We use saved verdicts in this comparison. It is not a fresh verification of every historical certificate.

Of the 1,467 proofs outside the wrapper in [410](410-tables.md), 1,403 coincide with published divergences and 64 answer full questions in this denominator. Combining the explicitly listed proofs from 404–413, checking for disagreements and deduplicating by original bit string gives [85 divergences and four normalizers](../results/transfer49.tsv). The four include Melo himself. The archived search lacked a verdict there even though its normal form was known mathematically. This illustrates why a difference between two ledgers measures coverage of those ledgers.

~~~sh
python3 -BO bridge49.py ../lambweh /tmp/transfer49.tsv > /tmp/bridge49.tsv
diff -u results/bridge49.tsv /tmp/bridge49.tsv
diff -u results/transfer49.tsv /tmp/transfer49.tsv
~~~

Use a clean checkout of the revision linked above. The numerical bounds are handwritten. Membership in an open list alone is never used to conclude divergence or termination.
