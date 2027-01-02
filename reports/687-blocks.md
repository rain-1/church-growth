# 687. Keeping the intermediate function for one more call

[Incoming queues](683-search.md) · [The new fast grower](686-reverse.md) · [Arrow checker](../contracts667.py) · [All six ledgers](../results/size687) · [Replay](686-replay.txt)

For a free Church input $C_n=\lambda fz.f^{[n]}z$ score a closed program by the BLC length of the entire unshared normal-order β-normal form, without η. Allow finitely many failures. The new positive rule proves existence and a primitive recursive bound on this size for every sufficiently large n.

## An example where retyping every step loses information

The first open 35-bit program was

~~~text
35.5027312    00010110000000000101111101101111010
λm.m (λa b c d.a c a) m
~~~

Write $X_0=C_n$, $X_{i+1}=\lambda b c d.X_i\,c\,X_i$. Opening two successive levels yields
$$
 X_{i+2}=\lambda b c d e.X_i\,X_{i+1}\,X_i.
$$
Indeed $X_{i+1}$ discards c and receives itself in its second slot. This means we can know the exact function passed into $X_i$ from the previous call even if we could say little about it in isolation. [The test](../test_reverse686.py) checks that the original shallow search abstains and that retaining just two steps succeeds at the same type depth.

## The algorithm

Use the [finite arrow calculus of 667](667-contracts.md). Its abstract value is a set of certified types. An exact lambda closure stores the environment instead, so application can substitute an actual operand. Projecting it to a set of types discards those details.

For an iterator $f^{[n]}v$ with $n\ge m$ (here $m=5$), choose a prefix w between zero and m, and a block length $b\ge1$.

1. Execute w calls on the given value before projecting it to types.
2. Starting at the resulting type set, run b successive calls of f. Record the type set **before each call**, retaining the exact value for the next call wherever available. Only at the end of the block replace the value with its type set.
3. Detect repeats of type sets at block boundaries. Suppose block j starts with the same set as block k, $k<j$. Index the recorded sets from zero after the prefix. Intersect every recorded set from $\min(kb,m-w)$ through $jb-1$. Abort if the resources run out before seeing a repeat.

The last step is essential. A proof for even stopping points alone would give a false guarantee on the odd inputs. When typing the input numeral itself as an arrow, the checker starts from the given abstract domain and uses the unshortened threshold m. The defaults $w=0,b=1$ preserve the old algorithm.

**Why it works.** The same set of types at k and j gives exactly the same assumptions for the next block. Induction therefore repeats the checked block recipes with actual values that may be different on every visit. The intersection includes every possible terminal phase after the threshold, including all of the cycle even if the threshold falls several cycles later. This deliberately forgets correlations between the lengths of nested loops. Each block contains a fixed finite number of exact substitutions and the same bounded-depth hereditary substitutions as 667. A fixed sequence of those operations has a primitive recursive cost bound, including the sizes of copied terms. Primitive recursion over at most n blocks and the fixed finite prefix gives the claimed bound. Nested successful loop recipes are finite subderivations as in 667. There is no assumption that the actual terms repeat.

## Measured transfer

| Bits | Incoming | Existing methods | New block or prefix | Higher | Remaining |
|---|---:|---:|---:|---:|---:|
| [35](../results/size687/ledger35.csv) | 191 | 13 | 7 | 0 | 171 |
| [36](../results/size687/ledger36.csv) | 440 | 29 | 7 | 0 | 404 |
| [37](../results/size687/ledger37.csv) | 831 | 30 | 36 | 0 | 765 |
| [38](../results/size687/ledger38.csv) | 1,924 | — | 11 | 0 | 1,913 |
| [39](../results/size687/ledger39.csv) | 4,098 | — | 26 | 0 | 4,072 |
| [40](../results/size687/ledger40.csv) | 8,884 | — | 68 | 1 | 8,815 |
| **Total** | **16,368** | **72** | **155** | **1** | **16,140** |

Among the 228 newly classified sources, 182 have primitive recursive ceilings, 45 have infinitely many failures and one is [MX](686-reverse.md). All 155 prefix or block successes are positive. These are first successes in this run. They do not measure unique mathematical power relative to every older algorithm.

For 35–37 the [first pass](../pass687.py) retries the [earlier portfolio](../filter678.py) and additional [flow](30-six-inputs.md) settings. Its successes come from the deeper [arrow pool](667-contracts.md), [seeded rules](663-seed.md), [fixed orbits](674-words.md) and flow. The [next pass](../block687.py) tries $(w,b)=(1,1),(0,2),(2,2),(1,3),(3,1)$ at depth two then four. The [38–40 transfer](../transfer687.py) tests only MX and the two most frequent shallow settings with a smaller budget. A dash means the extra portfolio was skipped. The ledgers use `arrow-depth-w-b` and give the tested representative. Filter `result=open` for the new queues, then join on program to obtain the [readable sources](../results/size683).

~~~sh
python3 -B pass687.py 35 36 37
python3 -B block687.py 35 36 37
python3 -B transfer687.py
python3 -B reverse686.py
python3 -B -m unittest test_reverse686 test_square670 test_size678 test_size683 test_witnesses655
~~~

The first two commands use transient `pass*.csv` files. The tests need only the committed tables. They check every input spelling and rank and replay all new successes. The 35–40-bit data cover the family `λm.m STEP m` only. These are exploratory proofs with regression tests, without a Lean verification.
