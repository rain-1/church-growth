# 403. A unique 49-bit winner among 21,600,213 programs

**Computer-assisted result.** Among all closed BLC terms of **exactly 49 bits** having a subtree $C_j=\lambda f x.f^{[j]}x$ for any $j\ge2$, the unique source with largest full β-normal form is

~~~text
0100011010000110011000000101101100000011100111010
(λu.u u) (λx.x (x (λg y.y g (λf z.f (f z)))))
~~~

This is [Gustavo Melo's program](385-melo.md). We count unshared BLC syntax bits without η. The domain includes unused numerals, numerals under binders, and multiple literal occurrences. It contains **21,600,213** sources.

| Source class | Sources | No full normal form | Smaller than Melo | Melo |
|---|---:|---:|---:|---:|
| Contains two | 20,628,158 | 37,346 | 20,590,811 | 1 |
| Contains three or larger | 972,543 | 1,740 | 970,803 | 0 |
| Counted twice | 488 | 0 | 488 | 0 |
| **Union** | **21,600,213** | **39,086** | **21,561,126** | **1** |

This gives a necessary condition on **every** equal-size rival, including a tie. Its source must avoid all these subtrees. It might still manufacture the same numerals at run time, or encode the whole computation differently. The [runtime probe](397-runtime.md) gives examples of the former phenomenon. No unrestricted maximum follows. The class contains fewer than 0.06% of the 36,140,122,614 closed sources of exactly this length.

## How the last 58 questions ended

The [initial census](393-literal.md) left 119 sources containing a two. It had already proved 37,219 full divergences by checked lazy flow and 73 by strict application. The [second pass](396-residual.md) settled 56 more, including the reference, three full divergences and 52 smaller answers. The remaining 63 sources fell into 58 groups by explicit β-conversion. We keep both ledgers unchanged for replay.

| Proof | Representatives | No full normal form | Smaller |
|---|---:|---:|---:|
| [Hidden indices and exact readouts](398-lower.md) | 18 | 13 | 5 |
| [Self-application under one binder](399-middle.md) | 20 | 19 | 1 |
| [Orbits with period three](400-orbits.md) | 4 | 0 | 4 |
| [Joint action of powers](401-powers.md) | 5 | 5 | 0 |
| [Recursive parents and strict spines](402-parents.md) | 11 | 11 | 0 |
| **Representatives** | **58** | **48** | **10** |
| Additional equivalent sources | 5 | 3 | 2 |
| **All remaining sources** | **63** | **51** | **12** |

The [final ledger](../results/finish49.tsv) includes the 49-bit source, original data row, representative row, verdict and proof number. Rows 22, 83, 115, 116 and 117 inherit the verdicts of 20, 80, 71, 72 and 73 respectively. Full divergence includes terms whose outer lambda appears immediately. A normalizer can be certified smaller without computing its exact output.

Two of the most informative answers are 11 and 86. For $A_1=2$ and $A_{i+1}=2^{A_i}$, row 11 yields exactly $6+4A_{2A_9+1}$ bits. Even this enormous tower is overtaken early in Melo's computation. Row 86 asks for different information. The evaluator needs to know which of three kinds of functions comes next. A single bit of the logarithm of the iteration count determines that phase. The reductions giving these answers and the upper bounds are in 398 and 400.

## An independent count and the intersection

The [reconciliation script](../finish49.py) counts by avoidance, independently of both marked-hole enumerators. Let $a(n,d)$ count terms of cost n at binder depth d avoiding a specified set of numerals with bit lengths L. Use zero for $n<2$. Otherwise

$$
 a(n,d)=[n\le d+1]+a(n-2,d+1)
 +\sum_{i=2}^{n-4}a(i,d)a(n-2-i,d)-[n\in L].
$$

For a fixed allowed variable cost there is exactly one index. The other constructors are a lambda and an application. Every forbidden numeral is closed, is the unique forbidden term of its length and contains no proper forbidden subtree. Thus the last subtraction removes precisely the one remaining way a forbidden occurrence can be created at the root.

Subtract from the unrestricted count using $L=\{16\}$, $\{21,26,31,36,41,46\}$ and their union. Inclusion-exclusion gives 488 shared sources. In the [larger-numeral census](397-runtime.md) only eight of those reached the [first cutoff ledger](../results/runtime49_enum.tsv), all bounded by abstract actions. The other 480 normalized directly. Hence the divergence counts can be added without correction.

## Replay and evidence

Use Python 3.11 or later, a C++17 compiler and [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside this project. The following rebuilds the two censuses and every grouping. To recheck the separate runtime event file, use [397](397-runtime.md).

~~~sh
set -e
python3 -BO literal49.py ../lambweh > /tmp/literal49.tsv
diff -u results/literal49.tsv /tmp/literal49.tsv
python3 -BO residual49.py ../lambweh > /tmp/residual49.tsv
diff -u results/residual49.tsv /tmp/residual49.tsv
python3 -BO runtime49.py ../lambweh > /tmp/runtime49_enum.tsv
diff -u results/runtime49_enum.tsv /tmp/runtime49_enum.tsv
python3 -BO orbit49.py
python3 -BO power49.py
python3 -BO finish49.py > /tmp/finish49.tsv
diff -u results/finish49.tsv /tmp/finish49.tsv
~~~

The last command sequence also runs the finite checks of 398, 399 and 402 and reconstructs the equivalence groups. The [Lean development](385-melo.md) verifies the reference computation and selected comparisons. This broader result relies on the enumerators, the checked finite calculations and **handwritten** induction and size arguments. The ledger records those arguments' conclusions. It is not a Lean certificate.
