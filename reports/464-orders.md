# 464. All 120 orders and bracketings of the four feedback operands

The exact operation from the [61-bit reference](383-triple.md) cannot be hidden cheaply enough by [463](463-shell.md). Suppose we keep its three parameters and Church two but allow **every permutation and bracketing**. Searching the corresponding class through 60 bits leaves **352 candidates**, starting at 57 bits. [Download the residual terms](../results/orders60.tsv).

The target is the unshared BLC bit length after full β-normalization without η. The [wiki entry w218](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions) and [our stronger comparison term](383-triple.md) both exceed all the upper bounds used here. Failure to close a case leaves its behavior open.

[Update in 477](477-sweep.md) resolves all 30 cases at 57 bits and 112 more at larger sizes. The original search and table below are preserved.

## A syntactic test before reduction

Write $M=\lambda f z.f(f z)$. Consider terms $\lambda g f y.A$ with body A built by three applications from the leaves g, f, y, M in any order. There are $4!\cdot5=120$ choices. Reserve one occurrence of the corresponding shell, with an arbitrary expression b independent of g, f, y in place of M. Reserve a literal M somewhere in the source, possibly inside b. Both marks are required.

As in 463 this includes any source that could expose one of the 120 terms by closed β-contractions. Every fixed proper piece of the shell outside b uses a shell variable, including each application involving b. A closed substitution cannot manufacture such a piece across its boundary. No proper subterm of M is closed either. Both marks therefore persist backwards through any finite number of closed contractions.

The shell excluding b always costs 21 bits. [compress49.py](../compress49.py) reserves the scope for b once. [permuted60.cpp](../permuted60.cpp) then substitutes the 120 shapes at the distinguished position. There are 478,461 templates after deduplicating the marked sources, giving **57,415,320 marked tests**. Distinguishing a position can count the same program more than once. We deduplicate by complete source before the expensive tests. The 25,206 cutoffs in this run already have distinct bit strings.

| Bits | Marked tests | First cutoffs | Still open |
|---:|---:|---:|---:|
| 50 | 28,800 | 0 | 0 |
| 51 | 137,280 | 0 | 0 |
| 52 | 127,680 | 0 | 0 |
| 53 | 442,920 | 8 | 0 |
| 54 | 469,200 | 7 | 0 |
| 55 | 1,473,000 | 366 | 0 |
| 56 | 1,778,160 | 10 | 0 |
| 57 | 4,910,520 | 4,652 | 30 |
| 58 | 6,644,640 | 361 | 44 |
| 59 | 16,733,040 | 14,179 | 107 |
| 60 | 24,594,960 | 5,623 | 171 |

The total also includes the smaller sources from 37 through 49 bits. All of these completed in the first pass. The closure machine uses 8,192 transitions and a recursion limit of 1,500. The largest completed score is 38,275 bits.

## Spending the remaining effort

| Check | Removed | Remaining |
|---|---:|---:|
| Initial lazy-flow certificates | 17,930 | 7,276 |
| Abstract actions and orbit bounds | 6,421 | 855 |
| Further lazy-flow certificates | 80 | 775 |
| Exact shared computation of unshared length | 397 | 378 |
| Decorated numeral bounds | 26 | 352 |

For lazy flow we use [Lambweh](https://github.com/rain-1/lambweh/blob/20036bd7491aabfeeab2b4d537c286e12cbc2601/lazy_flow.cc) in full mode. The script raises the input guard from 60 to 62 in a temporary copy to accommodate the extra binder of the full-normalization probe. Even at 62 bits there are at most 31 syntax nodes. Every successful certificate goes through the independent Python checker `validate_flow` in [literal49.py](../literal49.py).

The [393 action bound](393-literal.md#why-an-abstract-success-loses-to-melo) depends only on the operation budget, term-size cap and forced-subgoal cap, all unchanged. There are 5,971 immediate successes, 392 from forced subgoals, 54 after parallel development and four after shrinking. The shared readback uses [normal_size.py](../normal_size.py) with a 6,000-node limit. The largest score it returns needs 266 binary digits.

## Recognizing a number through extra binders

The last filter adapts [Lambweh's 43-bit argument](https://github.com/rain-1/lambweh/blob/c14ede91e3620163afc5ed3e2789ea8fa829404a/reports/score43.md#bounding-the-other-eleven-special-goals). A decorated positive numeral is $\lambda f x.w$, where w starts at x and undergoes n positive applications of $u\mapsto f u$ interleaved with any number of $u\mapsto\lambda y.u\,y$ for fresh y.

A decorated a applied to a decorated b gives a decorated $b^a$ by β alone. Open the remaining binder on a fresh variable. The first call of b uses that variable b times, as wrappers on it disappear when applied. Each further call concatenates b copies of the previous word by substitution. Wrapping a lambda yields a β-redex under the new binder, reducing to the same lambda up to renaming. Adjacent wrappers also coalesce by β. This leaves at most $n+1$ wrappers in the final word, one per gap. The resulting normal form has at most $2n+3+3(n+1)$ nodes of at most $n+4$ bits, so $16(n+2)^2$ is a safe upper bound. Wrappers surviving in the output still contribute to the score.

The checker `small_spine` permits closed head steps and strips unused outer binders only when their bodies are closed. It looks for an application tree of height at most 12 whose leaves reduce to decorated indices at most 256. Put $a_0=1$, $a_{i+1}=2^{a_i}$. Start at $a_5\ge256$ and add two levels per application using $x^x\le2^{2^x}$ for integers $x\ge4$. Thus $n\le a_{29}$. Any stripped outer binders together add less than $2^{24}$ bits, since the initial source has at most 30 nodes and every outer head step starts at most at 1,800 nodes and at worst squares that bound by substitution. This is far below the [49-bit Melo score](386-melo.md) and hence both 61-bit targets.

## Replay

From the repository root, with Python 3 and a C++17 g++ compiler, use the Lambweh checkout linked above. The saved table contains source size, literal BLC, zero-based rule and one-based de Bruijn display with M abbreviated. Rule order is Python permutations of `(1,2,3,-1)` with the last symbol standing for b, then the five trees from [verify_61.py](../verify_61.py) in increasing left-subtree size.

~~~sh
python3 -BO -m unittest test_short60
python3 -BO short60.py orders ../lambweh > /tmp/orders60.tsv
diff -u results/orders60.tsv /tmp/orders60.tsv
~~~

The [driver](../short60.py) keeps all misses. The [replay log](464-replay.txt) also includes the checks from 463 and 465–469. This search does not cover arbitrary shorter programs or open contractions that assemble the operation.
