# 561. A Church-input enumerator needs at least 40 bits

[C++ sieve](../enumerate561.cpp) · [Python pass](../sieve561.py) · [Counts](../results/choice561/count.csv) · [Intermediate frontier](../results/choice561/frontier.csv) · [Remaining sources](../results/choice561/remaining.csv) · [Tests](../test_choice561.py)

**Update.** [Report 565](565-observe.md) clears the 131 at 40 and [report 574](574-choices.md) resolves the final seven at 41. The original counts and proofs below are preserved.

**Computer-assisted theorem.** No closed BLC source of at most 39 bits can enumerate all closed lambda terms up to β-conversion from a single Church numeral. A complete run through 41 bits leaves 131 candidates at 40 and 370 at 41 for a *shortest* enumerator. Together with [the 90-bit construction](552-fold.md) this puts the minimum in **[40,90]**.

The [76-bit basis producer](560-supply.md) illustrates why the distinction matters. It returns enough combinators to build any closed term, but can never select more than three answers on its own.

## Three different thresholds

Let $C_n=\lambda f x.f^{[n]}x$, including zero. We charge the BLC length of the closed source U, with the input supplied for free. We use untyped β reduction, no η, and full normal order when scoring a numeral. Weak-head evaluation stops at the first exposed lambda, even when the body has no normal form.

| Question about the shortest source | Bounds in bits |
|---|---:|
| Does its largest successful numeral so far eventually beat every total computable function? | [35](302-census.md)–[90](551-wire.md) |
| For every closed P, including divergers, is there an n with $U C_n=_\beta P$? | **40–90** |
| Does the specific binary fold have words that push every closed P on a fresh variable? | [80–90](559-budget.md) |

Here we address the middle question for **all** closed sources. No normality, linearity or architecture restriction is placed on U. We do not even assume an effective address compiler. The first question may have a shorter witness, since it is about numbers alone. The third is a constraint on one way of building a compiler.

## A finite exception cannot rescue a missing infinite family

All the tests may ignore a finite initial segment of the inputs. Each input can hit only one β-equivalence class. Here are the infinite families used to justify the tests.

1. An abstraction cannot be convertible to $\Omega\,I\cdots I$, with any number of trailing identities, where $\Omega=(\lambda x.x\,x)(\lambda x.x\,x)$. These terms have no reduct other than themselves. They are pairwise inequivalent by confluence.
2. A term with every binder used cannot reduce to K or K under j extra unused lambdas. In a contraction the argument is retained at least once, so no free occurrence needed by a surrounding binder disappears. This proves closure under reduction.
3. An affine term, with each binder used at most once, cannot give S or S under j extra unused lambdas. Contraction of an affine redex never copies an argument.
4. Call a term **restricted** if no used binder captures two other free variables in its body. The [two-capture lemma](558-basis.md) excludes $\mathrm{Pair}=\lambda a b k.k\,a\,b$ even up to conversion. It also excludes Pair under j extra unused lambdas. Otherwise applying the restricted source to j closed identities would give a restricted application convertible to Pair. We use closure of the syntax under application of closed terms here. We never assume the restriction is preserved by arbitrary β steps.

The targets in 2–4 are normal and pairwise distinct within each family. Confluence makes each omission a statement about conversion. These tests are sufficient, with no inference from a timeout.

## The first pass

[The scanner](../scan44.cpp) enumerates terms at each size s and binder depth d by disjoint cases. There is one variable if $2\le s\le d+1$, an abstraction from size $s-2$ at depth $d+1$, and an application for each split $i+(s-2-i)$ at depth d. The application count is the product of the child counts. Use zero-based ranks in this order with smaller left sizes first. The released rows contain ranks and the actual bit strings.

The [C++ pass](../enumerate561.cpp) tries the following tests on the source, then on successive β reducts. A pass contracts disjoint outermost redexes, including under lambdas, using [capture-avoiding substitution](../refine44.h). Any successful test on a reduct suffices by congruence. A shorter closed reduct of the source also excludes minimality. The latter rule fires only above 39 bits in this run.

**Static checks.** If the source starts with two lambdas the result has a leading lambda on every input. For a source $\lambda m.b$, inspect b with m counted as a closed placeholder. Inserting a closed numeral introduces no free variables. For positive inputs every numeral uses all its binders, and every numeral is restricted. Thus absence of either erasure or an active two-variable capture in b excludes enumeration. For a source without an outer lambda, test the entire source, since its application to the input also preserves these syntactic properties.

**Unrolling.** We can discard more binders before testing for captures. Write $T:e$ if supplying e arbitrary closed restricted arguments to T always yields something β-convertible to a closed restricted term. Free placeholders stand for closed restricted values, and m specifically denotes a positive numeral. The code uses the following sufficient rules.

* A placeholder works for any e. A literal abstraction at zero works if its local syntax is restricted. At positive e consume one argument, check the body with one more placeholder and reduce e by one.
* An application $A\,P$ works at e if $A:e+1$ and $P:0$.
* Any nonempty application tree Q on m alone gives a positive numeral, since $C_i C_j=_\beta C_{j^i}$ for positive i and j. Hence $Q\,F\,P$ works for any e if $F:1$ and $P:0$. By induction on the iteration count, every intermediate result has a closed restricted representative. Likewise $Q\,F$ works at positive e if $F:1$, using the first supplied argument as seed.

The intermediate representatives can be substituted by congruence. No bound on their lengths is needed.

**Powers and orbits.** Read the left spine of b when it starts with m. Absorb adjacent pure numeral trees into the head Q. Zero or one further argument guarantees a lambda at positive inputs. With $k\ge2$ remaining arguments, if the first F starts with at least k lambdas then the last application of F receives its iterate and only $k-2$ further arguments. At least one binder survives.

When exactly two arguments F and X remain and neither uses m, all outputs belong to the orbit $X,F X,F(F X),\ldots$. This includes input zero since every pure tree of zeroes reduces to $C_0$ or I. The orbit cannot cover all closed terms. Take the closed fixed point $Y F$ with $Y=\lambda f.(\lambda x.f(x x))(\lambda x.f(x x))$. If the orbit ever hits that class it is constant thereafter, so its range is finite. Otherwise it misses the fixed point.

**Weak heads.** We also reuse the [abstract evaluator](489-wild.md#the-abstract-evaluator), stopping before it introduces numerical probes. On a closed source applied to the abstract input representing every $C_n$ for $n\ge6$, any answer other than `Any` here guarantees a leading lambda.

For clarity, the possible informative answers at this stage denote I, zero, a numeral at least six, a lambda with an environment, or a power $\lambda x.F^{[k]}x$ with $k\ge6$. Each denotes terms up to β-conversion. `Any` permits any term, including a diverger. No rigid atom enters this call. Application of a closure evaluates the body in the extended environment. Iteration of I, zero or another large numeral specializes by the ordinary Church identities. For other powers the evaluator can try up to five updates. If one update maps the current abstract shape into the same shape, induction covers every further update. Matching compares identical tags and corresponding closure environments recursively, without equating unknown concrete values. If that test fails, the evaluator can forget the whole prefix and compute the final two steps from `Any`. Those steps exist because the exponent is at least six. Fuel loss yields an unknown which a later eraser may safely discard. These rules follow by induction on the finite evaluator calls and the indicated iteration induction.

## The final 106 sources through 39 bits

Two inexpensive arguments suffice after the first pass. The [Python pass](../sieve561.py) reconstructs the original rank and every β step to the recorded reduct. It tries both arguments at each intermediate term.

### Can the computation ever ask for its input?

Run U on a fresh rigid atom α. A weak-head run on this open term has three possible outcomes. It can expose a lambda, expose α with some stack, or continue forever. Only the second permits enumeration. Before α is demanded at the head every transition commutes with replacing α by any numeral. The other outcomes therefore force a lambda on every input or divergence on every input.

To rule out a demand we use context-insensitive control-flow analysis (0-CFA). Label each lambda occurrence by its path in the syntax tree. Maintain a set of possible argument heads and a set of possible body heads for each site. A head is a lambda site or α. Start empty and repeatedly add the following consequences until no set grows.

* A variable reads its binder's argument set. A lambda returns its site and adds the possible results of its body to that site's body set.
* For an application, transfer all possible operand heads into the argument set of every possible operator site and collect that site's body heads. Applying α returns α, regardless of the operand.
* Include the outer application to α. If α is absent from its result at the fixed point we can exclude the source.

To see soundness for lazy evaluation, represent unevaluated arguments by closures. An environment is compatible if each saved closure's syntactic head set in the analysis is included in the argument set of its binder and its own environment is compatible. Treat α as a distinguished closure. Captured environments are finite and built from earlier closures. By induction on a finite weak-head derivation, a returned head lies in the expression's set and a returned lambda has a compatible environment. In the application case the induction first gives the operator site. The transfer rule makes extending its environment by the suspended operand compatible, whether or not that operand ever terminates. The body induction then gives the stated result. A stuck α propagates through all pending applications. Thus missing α is a proof, while its presence alone says little.

### What survives a repeated append?

The second argument recognizes $\lambda m.m\,(\lambda a.a\,B)\,X$, with a absent from B. Both B and X may use m. At input n the result is X applied on the left to n copies of B, with m instantiated throughout.

* If B is closed affine and X is m or $\lambda u.m$, after at most two copies we have $C_n B=_\beta\lambda x.B^{[n]}x$. This is affine since B is closed and each copy has its own binders. Appending the rest preserves affinity.
* If the instantiated B is restricted, feed some of the first six copies to the explicit leading binders of X. A restricted result stays restricted upon appending the remaining copies. The syntax check can use I in place of m since both are closed and restricted. It consumes only binders present in X before this replacement. Hence it never inspects the dummy value or relies on I and the numeral acting alike.

Both tests may assume $n\ge6$ by the infinite omissions above.

## Results and replay

| Bits | All closed sources | After C++ | Excluded by flow | Affine append | Restricted append | Still open |
|---:|---:|---:|---:|---:|---:|---:|
| 4–35 | 13,177,198 | 0 | 0 | 0 | 0 | **0** |
| 36 | 11,148,652 | 4 | 4 | 0 | 0 | **0** |
| 37 | 20,414,058 | 14 | 2 | 12 | 0 | **0** |
| 38 | 38,071,898 | 42 | 0 | 42 | 0 | **0** |
| 39 | 70,125,402 | 46 | 4 | 30 | 12 | **0** |
| 40 | 130,880,047 | 481 | 284 | 54 | 12 | **131** |
| 41 | 242,222,714 | 976 | 453 | 114 | 39 | **370** |

The sums are **152,937,208** through 39 and **526,039,969** through 41. Counts are by first successful rule. An open row need not be an enumerator or even a source of fast numerical growth. Conversely this table decides no general halting question about an excluded source.

Rebuild from the repository root with a C++17 compiler and Python 3.10 or later.

~~~sh
mkdir -p results/choice561
g++ -std=c++17 -O3 enumerate561.cpp -o /tmp/enumerate561
/tmp/enumerate561 41 > results/choice561/frontier.csv 2> results/choice561/count.csv
python3 -B sieve561.py
python3 -B -m unittest -v test_choice561
~~~

For a shorter replay, start with the checked-in CSVs and run just the Python commands. The tests include both known enumerators as controls. The C++ pass tries at most twelve rounds, keeps reducts of at most 100 syntax nodes and gives the weak-head evaluator 900 units of fuel per round. Search cutoffs can only leave more rows for later analysis. The Python pass checks the size totals against [a separate counter](../blc.py) and the entries reaching it against the source ranks.

A second build with `-O2 -fsanitize=undefined -fsanitize-undefined-trap-on-error` reproduced the counts and intermediate frontier byte for byte through 39. This is a reproducible computational argument with hand proofs of the exclusion rules. The two builds share the algorithm. We have no independent formal verification of this census.
