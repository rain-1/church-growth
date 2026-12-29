# 411. Can the clock reach back into the self-application?

**Melo wins uniquely among 5,107 programs.** We allow the operators supplied to the clock to use the self-application variable itself. This adds 1,831 programs to [395](395-linear.md), including three difficult cases that one six-state table settles together. We also enumerated the entire 455,033-program family without the linearity condition. [413](413-bridge.md) takes its frontier down to 150 sources.

## The family

Use full β-normalization without η and measure the unshared BLC syntax tree in bits. All sources here have **exactly 49 bits**. Write

~~~text
Δ   = λu.u u
X   = λx.x (x B)
W   = Δ X
~~~

Take B to be any 29-bit expression in the scope of x. Equivalently take every closed 49-bit source beginning with the following 20 bits.

~~~text
01000110100001100110
~~~

In the **linear** family impose the further syntax condition $B=\lambda g y.y\,A_1\cdots A_k$ with $k\ge1$ and y absent from every operand. We place no use restrictions on g or x. Operands can have redexes. Four operands are possible, five are impossible since each costs at least three bits plus two for application, and the binders and head cost six.

Here is why allowing x could change the answer. In $X\,X$ the first substitution installs $B[X/x]$. The resulting term is $X\,(X\,B[X/x])$. Contracting the inner $X\,B[X/x]$ installs $B[B[X/x]/x]$. A program can manufacture **different** operators on consecutive calls without writing both. For Melo the operator is constant, $\lambda g y.y\,g\,C_2$, where $C_2=\lambda f z.f(f z)$.

| Operands | Smaller normal form | No full normal form | Melo |
|---:|---:|---:|---:|
| 1 | 2,369 | 995 | 0 |
| 2 | 894 | 463 | 1 |
| 3 | 182 | 163 | 0 |
| 4 | 11 | 29 | 0 |
| **All** | **3,456** | **1,650** | **1** |

The x-using part contributes 894 smaller normal forms and 937 divergences. With $I=\lambda z.z$, the three particularly troublesome bodies are

~~~text
λg y.y ((x I) (x g))
λg y.y (x I) (x g)
λg y.y I x (x g)
~~~

The first two even have the same leaves in the same order. Their application trees differ. In all three, contract $\Delta X$ to $X X$. Each binder is used, so an infinite reduction anywhere rules out a full normal form. The [first table of 410](410-tables.md) allows label 1 for X, and applying label 1 to itself gives zero. This supplies one proof method across all three placements. The table argument alone makes no claim about reaching a lambda at weak head.

## The larger census

The [C++ generator](../wrapper49.cpp) reuses the decomposition by the number of literal Church twos from [393](393-literal.md). Two such 16-bit subtrees cannot fit in B. The [driver](../wrapper49.py) checks for duplicates and consumes the resulting dictionary once using an independently generated list from [the direct syntax grammar](../tick_census.py). At a variable leaf allow exactly the indices in scope. At a binder spend two bits and increase depth. At an application spend two and partition the rest. The two sets agree exactly.

1. The closure machine attempts full normal-order readback for 2,048 transitions. It finishes 223,281 programs. The largest completed bit lengths are 2,953 for closed B and 2,443 for B using x. There are 43,788 and 187,964 cutoffs respectively.
2. On these 231,752 cutoffs, lazy flow with policies 2, 3 and 4 and budget 3,000 proves 221,659 full divergences. All flow successes throughout the experiment pass the separate certificate validator of [393](393-literal.md).
3. The [10,093 remaining sources](../results/wrapper49.tsv) have a column giving a β-equivalent expression. Normalize the operand X within a budget of 2,000 or keep it unchanged. Confluence gives identical full-normalization answers and identical sizes on success. This gives 4,414 distinct expressions. We never infer equality from a shared timeout.
4. Try shared readback, checked finite and cyclic call tables, then further flow policies. There are 624 questions left. Try the [action calculus](393-literal.md), [runtime rules](397-runtime.md), [finite orbits](400-orbits.md), pumps, weights and full-normalization flow along short reductions, then larger shared readback. For numerical readouts check the actual length against $2^{30020}$. Finite call tables use the [replay bound of 396](396-residual.md).
5. Of 371 expressions remaining, 182 satisfy the relevance check. The [seventeen tables](410-tables.md) prove 87 of these, covering 144 sources. Then use up to 20,000 call operations and flow batches of 14,000 and 30,000. The final explicit comparisons are [Melo](385-melo.md), [the flip](391-flip.md), [case E](392-latent.md) and [the duplicator](395-linear.md).

This gives 2,650 smaller results, 1,546 divergences, Melo and 217 open questions. Reinstating all multiplicities gives the following counts **before** the [Lambweh comparison](413-bridge.md).

| Scope of B | Sources | Smaller | Diverge | Melo | Open |
|---|---:|---:|---:|---:|---:|
| Closed | 156,360 | 113,514 | 42,786 | 1 | 59 |
| Uses x | 298,673 | 116,502 | 181,884 | 0 | 287 |
| Total | 455,033 | 230,016 | 224,670 | 1 | 346 |

Every source in the linear subfamily has a verdict at this stage. In the rest, the counts allow larger normal forms among the unresolved programs. The unrestricted 49-bit competition remains open here.

## Replay

Place [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside this project. Use Python and g++ with C++17 support. Run from this repository's root.

~~~sh
python3 -BO wrapper49.py ../lambweh > /tmp/wrapper49.tsv
diff -u results/wrapper49.tsv /tmp/wrapper49.tsv
python3 -BO check_feedback49.py
~~~

The last command checks the stored table proofs, correspondence between the ledgers, a deliberately invalid table, an erasing counterexample and 1,539 small normalizing controls. The full driver above it also enumerates the easy cases. These are computer-assisted comparisons relying on handwritten correctness arguments.

**Follow-up.** [The next wrapper round](426-wrapper.md) brings the [open list](../results/wrapper-open49.tsv) down to 70.
