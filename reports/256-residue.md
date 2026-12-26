# Two fresh variables and a clock with 12 ticks

The [residue evaluator](../residue42.py) found **65 decisions, 61 unique to this method** among the 1,844 programs entering [round four](258-round4.md). Six are universal positives and 59 are counterexamples. A single input can take far too long to normalize even when all we want to know is whether the answer is a Church numeral. We can often discard its size entirely.

A strict program P has $P C_n$ β-convertible to some $C_k=\lambda f x.f^{[k]}x$ for every natural n. Brackets mean composition powers. Use literal full β-normal forms up to α-renaming. In particular identity and $C_1$ differ.

## Forget the number, preserve the clock

Choose $B=12$ or $60$. Keep positive k exactly below B, otherwise store $B+(k\bmod B)$. This commutes with positive multiplication and exponentiation after repacking. For the threshold test, a large factor already makes a product large. A large base or a large exponent on a base greater than one makes a power large. Base one stays one.

For the residue, split B into coprime factors 4 and 3, also 5 when needed. A unit has period dividing 2, 2 or 4 respectively, all divisors of B. A nonunit vanishes modulo its prime power from exponent two onward. The code distinguishes one and all small exponents, so it suffices in every case. The restriction to these moduli matters.

## A finite derivation for many concrete runs

An interned state represents a class of β-convertible shapes. A positive numeral carries a clock. Identity and a constant with a payload have separate tags. A closure retains its body and the states of the environment entries it actually uses. A power $(g,k)$ denotes $\lambda z.g^{[k]}z$ for any concrete exponent in the clock class, with z fresh. The evaluator also has four neutral tags described below.

Variables select their environment entries. Applications evaluate both children and then apply their tags. An unused binder evaluates its payload eagerly. This can lose a proof if the payload would have been erased. The special spelling $\lambda z.g^{[k]}z$ is recognized only if g is independent of z, and evaluated as $C_k g$.

* Identity returns its argument. A constant returns its payload. A closure evaluates its body in the extended environment.
* $C_p C_q=C_{q^p}$. A positive numeral fixes identity and constants. On a power it multiplies the count. Otherwise it constructs a power. At count one the wrapper can be removed for a known abstraction by β-conversion under the binder. For a neutral g the wrapper **must remain**.
* To apply a power, follow the trajectory of the argument under g. For an exact clock perform the steps or use a detected cycle. For a large clock require repetition with transient $a\le B$ and period $d\mid B$. The answer is at position $a+((k-a)\bmod d)$ for **every** represented count k. Searching through step $2B$ suffices for such a cycle.

Repetition here concerns abstract states. Concrete terms in a repeated state may have different sizes. Each completed transition works for every representative of the input state, so induction gives a valid state for every step along the path and every extra lap. This is also why independently forgetting correlations is sound. Cache only completed calls. Missing cycles, recursion limits and budget exhaustion give no verdict.

## Recover literal shape

Use two distinct fresh variables f and x. Before each application require a known abstraction. A neutral head at that point proves the answer has too few binders, even if some argument diverges. Applying the abstraction to its fresh variable exposes exactly its body up to renaming. After both steps the required body is x or a nonempty word $f^{[r]}x$.

The neutral tags are f, x, a nonempty word and a malformed neutral. Only f applied to x or a word makes a word. Every other neutral application is malformed. For example, a word applied again has too many operands at its head, and f applied to an abstraction cannot have the required argument. Further operands cannot repair the spine. A remaining abstraction also fails the body test. This reasoning proves failure of numericality even when a full normal form has not been constructed. It makes no inference of divergence. Known positive numerals and $K I=C_0$ can be accepted immediately.

The universal search covers representatives 2 through 23 at B = 12 with a budget of 4,000 new calls per run. It separately verifies zero and one on the original terms. A missed class gets a second try with B = 60 and 8,000 calls. Success there covers an entire coarse class only below 12. A single failure always suffices for rejection. Once coverage is lost the checker still looks for counterexamples through input 12.

## Seven gaps followed immediately by recovery

| First nonnumerical input | 43-bit rows | 44-bit rows | Next numerical input |
|---:|---|---|---:|
| 7 | 367 | 1059, 1459, 1777 | 8 |
| 8 | 581 | 1572, 1617 | 9 |

The [test](../test_round4_42.py) checks zero and one with the graph reader and every input from two through the recovery with B = 60 and budget 30,000. These are gaps in the set of inputs returning literal numerals. No eventual pattern follows from the table.

A saved witness need not be minimal. At 44-bit row 1949 the [ledger](../results/strict42-round4.csv) gives seven. The larger budget detects too few binders at five. Input three remains unresolved by this check.

Run `python3 -m unittest test_round4_42.RoundFour.test_packed test_round4_42.RoundFour.test_domain_gaps` for the arithmetic, shape checks and gaps. Run `python3 census42_round4.py --transfer` for the coverage figures.
