# 414. Four labels suffice, and three cannot work

In [the runtime probe](406-feedback.md), row 31 can construct a Church clock **and pass that same clock on as the seed**. The real program has no full normal form. A four-label proof captures the reason. There are exactly six admissible four-label tables proving it on the exposed body, and none with fewer labels. Row 279 needs more than four and admits a proof with eight.

These are results for full β-normalization without η. The table rules and soundness proof are in [410](410-tables.md). The minimum concerns that calculus on one fixed term, before further β-reductions. A change to the proof language or preprocessing may change it.

## A closure with two uses for a numeral

~~~text
0001000101101010000001011011000010111000100111010
λ_.(λu.u u u) F
F = λa b.b a (λz.b I (b z))
I = λx.x
~~~

For $C_n=\lambda f x.f^{[n]}x$, $C_n I$ reduces to I. Thus the operand $\lambda z.C_n I (C_n z)$ reduces to the literal $C_n$ by reducing under the binders, including at zero. Consequently $F\,g\,C_n$ gives $g^{[n]}C_n$. This is an exact law on all inputs. It does not describe the actual launch, which feeds F to itself.

Strip the unused outer binder for full normalization. The body is relevant, meaning every remaining binder is used. Use the flat order with bottom 0, top 3 and incomparable 1 and 2. Here is the whole application table.

~~~text
    0 1 2 3
0   0 0 0 0
1   0 2 2 2
2   0 0 2 3
3   0 3 2 3
~~~

Zero absorbs either input and each column is monotone. To give a lambda label f, check every positive argument label x. Its body must admit some label at most the entry in row f, column x.

The identity admits label 3. Whatever the positive label of a, take $R_b=\lambda z.b\,I\,(b\,z)$. The following three lines prove that $\lambda b.b\,a\,R_b$ admits label 2.

| Label of b | Body of $R_b$ on labels 1, 2, 3 | Chosen label of $R_b$ | $b\,a\,R_b$ as a ranges over 1, 2, 3 |
|---:|:---:|---:|:---:|
| 1 | 2, 2, 2 | 1 | 0, 0, 0 |
| 2 | 0, 2, 3 | 2 | 0, 2, 2 |
| 3 | 3, 2, 3 | 3 | 3, 3, 3 |

Hence F admits label 1, whose row returns 2 on every positive argument. With u assigned 1, the body $u\,u\,u$ gets $A(A(1,1),1)=A(2,1)=0$. With u assigned 2 it gets 2, and with u assigned 3 it gets 3. Thus $\lambda u.u\,u\,u$ admits label 2. Applying it to F gives zero **even before the first β-contraction**. This excludes a full normal form. Weak head evaluation returns the outer lambda immediately.

## Why the first solver missed it

The original discovery problem used a sufficient condition for $X X$. It asked for a label 1 for X with $A(1,1)=0$. Here the useful judgment is $A(1,1)=2$. The **third** copy is what forces zero. The [generalized solver](../synth49.py) constrains the result of the entire exposed expression to zero, leaving the intermediate labels free. For row 279 the relevant expression is the original source itself.

~~~text
0100011010000110000101011100010110000101110100010
(λu.u u) (λx.x (λy.x I x (λz.y z I)))
~~~

An eight-label table found this way proves full divergence. The two tables are stored as row-major digits in [the checker](../roots49.py). Discovery can miss valid tables because it shares choices and has a timeout. We instead establish the small lower bound by enumeration.

## Counting the whole search space

At n labels, the zero column is fixed. Each other column can be chosen independently. Fix the entry in its top row. A zero there forces the entire column to zero. An intermediate value t permits either 0 or t in each of the $n-2$ intermediate rows. Top permits all n values. This accounts for every column satisfying exactly the order condition of 410.

$$
\#\text{tables}=\left(1+(n-2)2^{n-2}+n^{n-2}\right)^{n-1}.
$$

We keep distinct names for the intermediate labels. The checker enumerates all these tables and calculates the sets of derivable labels in the original syntax. If zero is available it suffices to retain zero, since it is least and absorbing. Every lambda still needs a derivation on every positive input.

| Labels | Tables | Prove body of 31 | Prove 279 |
|---:|---:|---:|---:|
| 2 | 2 | 0 | 0 |
| 3 | 36 | 0 | 0 |
| 4 | 15,625 | 6 | 0 |

## A matched test of the two libraries

Use the 2,252 full questions left after [413](413-bridge.md). For each source find the first closed relevant core as in 410. Try it and up to eight further forced head steps, stopping above 1,000 bits. Give **both** libraries the same opportunities. A head contraction preserves existence of a full normal form by confluence. An unused outer binder can be removed for this test.

The original seventeen tables prove thirteen more cases with the extended prefixes. The two new ones give nineteen successes, fifteen with the four-label table and four more with the eight-label one. These sets of thirteen and nineteen are disjoint. Two of the nineteen were the discovery examples. The [32 witnesses](../results/roots49.tsv) have a prefix, a report number and a one-based table number. In the prefix p strips an unused binder, h contracts one head redex and a dash is empty.

In total, [the first list](../results/transfer49.tsv) and [these additional proofs](../results/roots49.tsv) give **117 full divergences and four normalizers** among the 2,341 archived full unknowns. This leaves 2,220 in that comparison. For the 326 feedback probes the totals are **270 full divergences, 33 smaller normal forms and 23 open**. The [remaining probes](../results/open49.tsv) are rows 4, 16, 18, 48, 60, 73, 87, 92, 109, 110, 114, 125, 126, 148, 150, 177, 196, 197, 234, 261, 272, 274 and 290. Neither library closes another of the 150 wrapper questions with these settings. The two searches overlap in general, so we keep the denominators separate.

## Replay

With [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside this project, run

~~~sh
python3 -BO roots49.py ../lambweh > /tmp/roots49.tsv
diff -u results/roots49.tsv /tmp/roots49.tsv
python3 -BO open49.py > /tmp/open49.tsv
diff -u results/open49.tsv /tmp/open49.tsv
~~~

For optional discovery install the Python package `z3-solver`. The first successful table may differ between runs. The replay above uses neither Z3 nor its claims about unsuccessful searches.

~~~sh
python3 -BO synth49.py --root --max-states 4 0001000101101010000001011011000010111000100111010
python3 -BO synth49.py --root --max-states 8 0100011010000110000101011100010110000101110100010
~~~

**Follow-up.** [Report 419](419-portfolio.md) gives the final classifications for [all 326 feedback programs](../results/feedback-final49.tsv) and the results of a wider test.
