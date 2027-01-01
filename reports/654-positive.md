# 654. When does a normalization proof also bound the whole tree?

[Checker](../positive654.py) · [Tests](../test_positive654.py) · [Original normalization prover](../positive.py) · [Earlier budget](276-budget.md) · [Sharper bounds on six diagonals](653-exchange.md)

Give a fixed closed program P the Church input $C_n=λf x.f^{[n]}x$ for free. Use full normal-order β reduction including under binders, without η. Write $s(n)$ for the **unshared BLC bit size** of the answer. Count every normal form, including answers that never denote numbers.

**Theorem.** A successful replay of any of the 17 policies in `positive.ALL` establishes a normal form at every $n≥1$. It also supplies one of these two bounds.

* `primitive` gives a primitive recursive majorant of $s(n)$. This covers **all twelve** core policies, the three specialists `families`, `orbits` and `closure`, and parts of `words` and `rank`.
* `omega-twice` gives $s(n)<F_ω(F_ω(n))$ eventually. This covers the remaining rules. Use $F_0(x)=x+1$, $F_{i+1}(x)=F_i^{[x]}(x)$ and $F_ω(x)=F_x(x)$, as in [167](167-landmarks.md).

The same upper bounds hold for the running size record through n. Take a prefix maximum of a primitive recursive bound, or use eventual monotonicity of the displayed diagonal, absorbing any finite prefix. In particular a hole at zero is harmless. There is no uniform primitive recursive evaluator asserted as the **source or proof** varies.

The main surprise is the strong bound on higher-order invariants. [276](276-budget.md) admitted nine core policies. What prevented the other three was the possibility of calling an unknown function inside the next iteration. Look at these first cases escaping all nine.

| New policy | BLC | Program | Key invariant | Bits at 1, 2, 3 |
|---|---|---|---|---|
| numeric | `00011000000110011101110` | $λm.m(λa b.b(a m))$ | $N→j$ | 24, 60, 273 |
| arrows | `00011000000111001111010` | $λm.m(λa b.a(m b))$ | $j→j$ | 18, 33, 148 |
| wide | `0001100000011100100111010` | $λm.m(λa b.a((λc.a)b))$ | SAFE | 12, 12, 12 |

Here $j$ sends neutral forms to neutral forms. The second program makes the distinction vivid. Each step transforms the argument by m before the old operator receives it. An enormous answer can therefore fit a very small control structure. The key question is **can the size of that answer set a new iteration count?**

## The twelve core policies

The claim covers the successful `iterate_classes` derivations of `lazy, constant, early, affine, safe, orbit, neutral, wrapped, linear, numeric, arrows, wide`. We refine each abstract class by a quantitative interpretation. All representations may be taken up to β conversion, with fresh rigid names and capture avoidance. A term with a β normal form has that answer under normal order. We never replace an arbitrary function by its η expansion.

Count tree nodes, paying one per variable, abstraction and application. For a normalizable u put $|u|=1+\#\operatorname{nodes}(\operatorname{NF}(u))$. This ignores the length of variable names during the proof. In a closed tree each de Bruijn index is at most the tree size, so $(|u|+2)^2$ bounds the unshared BLC cost.

### What gets stored

Use controls $c≥2$, a scale $B≥2$ and an arbitrary nondecreasing function $d$ from natural numbers to positive integers. A larger triple relaxes the requirements, comparing d pointwise.

* A positive numeral N has its actual index at most c. An `iterate` stores its base and the actual positive multiplicity at most c, representing the abstraction $λz.g^{[p]}z$. A closure stores its fixed body and the representations for its environment. A constant stores its payload. The same bounds apply recursively to these exposed slots. Such a closure or power need not itself have a normal form yet.
* The remaining tags all require a normal form with norm at most $B^{d(0)}$. R is neutral, a rigid variable with normal operands. W is a neutral under zero or more unused binders. AFFINE has a closed affine normal form. NORMAL admits any normal form. Arrows carry their indicated action on the entire domain, including fresh open arguments. We require $j=R→R$ and $W→W$ to have their advertised mapping property.
* For SAFE, the action is NORMAL to NORMAL. For $j→j$ the action takes any normalizing neutral-preserving operator to another such operator. In both cases require also, on **every** domain argument X of norm D,

$$ |f X| ≤ (B D)^{d(0)}. $$

* For $N→j$ require $|f C_t|≤ B^{d(t)}$ at every positive t, with result in j.

The action requirements on arbitrary inputs concern the underlying qualitative domains. In particular there is no restriction that a test argument in j must already have been found by the checker. The numerical profile d can be arbitrarily large. We will not assume a primitive recursive bound on a supplied callback.

### The bookkeeping lemma

Each successful judgment has monotone, inflationary primitive recursive functions F and G, fixed by its derivation. Inputs fitting $(c,B,d)$ give outputs fitting $(F(c),B,d')$, where

$$ d'(u)=G(c+u,d(F(c+u))). $$

Inflationary means at least each input. A normalization judgment pays for the answer as NORMAL. The key separation is that **F does not depend on B or d**. Qualitative membership is preserved at the same time. Several inputs, outputs and retained parameters can use a common triple.

These estimates compose and close under a control-bounded number of repetitions. Take common pointwise maxima over finitely many step estimates. Let $p(c)$ be a monotone primitive recursive bound on the number of steps. First bound the controls throughout by $C=F^{[p(c)]}(c)$. To bound the final profile at u, go **backwards** from u through $p(c)$ iterations of

$$ q↦F(C+q). $$

Call the result U. All necessary queries of the original profile are at most U. Now go forwards from $d(U)$ through $p(c)$ iterations of $v↦G(C+U,v)$. This bounds the final exponent by monotonicity, also for shorter paths. Replacing both c and u in these estimates by $c+u$ yields a primitive recursive argument bound and a primitive recursive update on the resulting single profile value. Enlarge the new F to cover the control bound too. This proves the claimed format, including fixed compositions.

### Induction over the actual proof

Order completed application and normal-form judgments by completion time. An unfinished entry cannot be used as a premise. A completed entry from an unsuccessful alternative still has its own earlier proof. The successful derivation therefore needs only induction over a finite directed acyclic graph. Within one judgment, each fixed traversal of syntax and each conversion check uses earlier completed entries. Here are the estimates needed in that induction.

**Ordinary data.** Constants project a payload. Literal input-independent indices are paid for by a fixed enlargement of c. Numeral application gives $C_a C_b=C_{b^a}$, a new composition count, or multiplication of existing composition counts. A positive iterate of a constant function gives that constant function, and of identity gives identity. Powers of a lambda may use count one because $λz.(λx.E)z$ reduces to that lambda up to renaming. These operations only change the numerical control by primitive recursive functions of c. Reading a numeral into NORMAL takes $O(c)$ nodes. A closure application traverses the fixed body with the argument prepended to its environment. The `early` policy lifts independent subterms, evaluating them with earlier judgments and storing the results. No branch reads a numerical count from opaque normal syntax.

**Direct syntax.** A rigid head appends a normalized operand. W either loses a wrapper or appends. Conversion into W adds the fixed number of explicit constant layers above an R or W slot. Applying a normal form to a rigid requires only a substitution or append. More generally substitution of W into a normal body can only expose redexes which discard operands as unused binders peel away. Every occurrence then either retains a wrapper or has neutral head. The resulting size is at most a constant times the product of the two norms. This pays for j and $W→W$ on arbitrary arguments of their domains. Closed affine application decreases tree size per β step and preserves affinity. Applying a positive numeral to an affine function expands at most c disjoint copies under a fresh binder, giving another affine term. These estimates only require polynomial increases of the exponent in c and $d(0)$.

**Readout.** For a constant, read its payload and add one binder. For a closure or power, use the proved application to a fresh rigid z and read that result. If $v z$ normalizes then v does and $|v|≤|v z|+1$. Indeed the normal-order head of v is either neutral, in which case the extra operand can be removed, or a lambda, in which case the fresh z just renamed its parameter. This bound works for an open v. No η contraction is involved.

**Arrow elimination and composition.** An application first checks the domain. For SAFE and $j→j$ use $D≤B^{d(0)}$ after that check. Thus the output exponent is at most $(1+d(0))d(0)$. At a numerical probe use $d(c)$. All these codomains are normal data or j. None returns an exposed index or multiplicity.

A numeral $C_p$ acting on an endomorphism or SAFE preserves its class. To see the quantitative assertion, write $s=d(0)$. On a domain argument of norm D each lap takes norm X to at most $(B X)^e$ with $e=2s+3$ also covering the direct syntax cases. Starting at D, the result after p laps is at most $(BD)^{(e+1)^p}$ by induction. A fresh variable is in R, W, NORMAL and also j. Reading the composition under that binder costs at most one extra node over the result on that variable. Hence the new exponent can be bounded by a primitive recursive function of c and s.

**Arrow introduction.** This is where the scale B matters. The check for $j→j$ first certifies normalization of f and then checks its action on an arbitrary j. For an actual such argument X of norm D, rerun the preceding estimates for the action and conversion judgments with scale $B D$ and the **same controls and profile**. X fits the j slot at this scale. The result has norm at most

$$ (B D)^{G(c,d(F(c)))}. $$

This gives the required uniform action bound on all arguments. For SAFE do the same with a NORMAL argument. Its action test also gives the readout of f itself by taking a fresh variable. The `safe` policy's constant introduction is cheaper, since its normalized payload is independent of the argument. For j and $W→W$ only the qualitative closure test and the stored normal form are needed.

For $N→j$ take an arbitrary positive test index t. Rerun the proved action and conversion with control $c+t$ and unchanged scale and profile. The result fits exactly

$$ B^{G(c+t,d(F(c+t)))}. $$

The check of f itself is covered by a common enlargement. In particular repeated introduction of this arrow does **not** iterate an arbitrary numerical function on its own outputs. It iterates the estimates of the bookkeeping lemma, with all query arguments bounded independently of their answers.

**Iteration.** An `iterate` application runs the first proved transition and then the proved successor transition using the actual count. For a widening, use its first-image and generic-step conversions in the corresponding positions. In the exact-state rule the extra transition through the first composition power is justified by the lambda identity above. An orbit uses the finitely many certified phase transitions, with readout in each phase. Agreement of abstract tags never assumes repetition of actual values. At most c laps are required at entry, each using a fixed finite collection of earlier judgments. The bookkeeping lemma applies.

At the root, start with $c=n+2$, $B=2$, $d≡1$. The last readout has a primitive recursive norm bound. This completes the proof for all twelve core policies.

## The three other uniformly primitive recursive policies

For clarity these are the cost obligations of the separate dispatchers. Work with explicit unary counters and unshared finite trees. Fixed syntax, substitution, copying by an integer, and a loop on such data with a primitive recursive update are primitive recursive. Every static numerical expression here is a fixed tree of positive input, literal positive indices and exponentiation. Erasing redexes, identity contractions and the closed root contractions used in retries preserve the exact β normal form.

* [Families](06-families.md) use binder counters and numeral lists. Applying a list to a numeral is a fold of exponentiations. Repetition concatenates lists. The update $x↦x(λz.z x)$ on a list splits into one repetition and a fold along the remaining original entries. The tower updates change counters or apply numerical arithmetic. The wrapped test carries x and $x(K x)$, with $K a b=a$. The new test result is the new x, constructed by a fixed neutral append. Eta-square on a numeral is self-exponentiation by β. Reversal builds a chain of appenders, then copies a payload under a fresh variable.
* [Orbits](09-orbits.md) use finite resets and stabilizations, the same list operations, self-exponentiation, repeated appends and wrapper counters. The neutral-power rule has an explicit repetition count $m^r$. The thread rule copies a previous tree, and its diagonal reduces to the same thread. These are counted operations even with the actual multiplicities restored.
* [Closure](12-closure.md) expands the affine case by substitution before size-decreasing normalization. In the neutral-powers case expand the next map as an expression with the previous map substituted at every call, starting from a fresh rigid. This takes a counted number of substitutions. Evaluate the expanded tree bottom up using the fixed algebra of numeral indices, neutral powers, identity and wrappers. The square-neutral and append-power cases use the same algebra. The [other iterators](13-iterators.md) use arithmetic, resets, appends, reversals and peeling. For constant-tower the first payload is $H z=C_m(q z)$ with q fresh. Each further payload is a composition power of H with count multiplied by m. A single H copies a known neutral m times. For substitute the argument is repeatedly replaced by a fixed numeral or its own constant wrapping. Both are loops on data.

This also covers `reduce-*` and `erase-*` retries through the earlier policies. The cited inductions supply the qualitative identities used here.

## A common fallback bound for words and ranks

A useful intermediate form is

$$ s(n)≤F_{a(n)}(b(n)) $$

on a tail, for primitive recursive a and b. Every fixed primitive recursive function is eventually dominated by some finite row. This follows by induction from the initial functions, using a fixed number of successor rows to cover composition and a loop of length at most the initial argument maximum for primitive recursion. More explicitly, for an increasing majorant g covering current data and one update, $g^{[x]}(x)$ covers x updates on data initially at most x. A preceding computation of the count changes x to at most $g(x)$, paid for by a further successor. Thus $F_ω(n)$ eventually exceeds both a and b, giving the second bound of the theorem by monotonicity at finite indices.

We use the same estimate for a primitive recursive number of **stages**. A scan of an original list, with fixed overhead and a fixed number of calls of previous stages per element, costs a fixed number of successor rows above the previous bound. This holds uniformly above a fixed threshold by starting above the elementary copying costs. For example $F_{k+2}(x)$ affords at least $x+F_{k+1}(x)$ calls of $F_k$ for $x≥2$. Keep all data including intermediate maxima in the size bound. A primitive recursive bound on the number of stages therefore gives a primitive recursive **row index**, even when the data cease to have a primitive recursive size bound. See also [285](285-word-budget.md#charging-for-data-operations).

### Words with exact readout

In [the word algebra](15-words.md) store a composition list. Its letters are positive numerals, neutral normal forms Q (both height zero), constants $K A$, and right applications $R_A z=z A$ (both one level above their word payload). Identity is the empty composition. The height is the maximum letter height, initially zero.

Keep a distinction between a bare neutral Q and its one-letter composition $λz.Q z$. The two have the same action and different β normal forms. An explicit composition, including a numeral repeating a word once, carries its binder. A bare abstraction can be represented as a one-letter composition since the expansion contracts by β. A bare neutral resulting from appending a normal operand stays bare. This flag allows exact readout.

Applying a word of height i to one of height j gives height at most $\max(0,i-1,j)$. Here is the full cost induction.

1. At zero, reading a composition on a fresh variable produces only compositions of neutrals or bare neutrals. A numeral repeats the current word and a neutral appends the current normal result. Such neutral-only lists read out directly by nesting their heads. Arbitrary zero-height applications now scan the operator using this readout. Both procedures are primitive recursive.
2. At height d positive, first scan an operator of height at most d on an argument strictly lower than d. Repetition and neutral append stay lower, as do constant payloads. A right application runs the current value on the stored payload. Both are lower, using the previous stage.
3. Read any height-d composition by step 2 on a fresh rigid and restore the binder. Bare neutrals are already in normal form. Now scan on any argument of height at most d. For right application the current value may still have height d, but the payload is lower, justifying step 2. A neutral uses the new readout.

This proves closure and the sharper height inequality. Each height costs a fixed number of stages. All lists, integer multiplicities, stored payloads and neutral syntax are counted unshared.

**Why the height stays affordable.** In [words.py](../words.py) an expression is compiled into word operations. An abstraction with a single path to its parameter is compiled by composing the independent operators along the path. At a right operand independent of the parameter, compose a right-application letter. At a constant use K. A general beta call with a checked word body is ordinary substitution. A map variable is permitted only as an operator on a word. Every syntactic loop constructing a word or a new map has a count built by `num` from **N slots alone**. Only the original input has that tag. In particular no computed word supplies a loop count in the compiler.

Expand those loops into syntax before executing any word operations. Use a fresh rigid for each extra binder. For `word-map` start with such a rigid. For `map-lift` start with the action of a fresh rigid and for `seeded-map` with that of the checked seed. Each new map is a fixed expression using calls to the prior map on words. Construct its expression on one formal word argument by substitution into the already expanded body. To read the final map, supply a fresh rigid and restore its binder, as every positive update here is an abstraction. The same expansion covers [rank.py](../rank.py)'s `nested-map` and `map-power`. The latter begins with a numeral acting on words and repeats the final map a numerical number of times under a binder. Multiplicities of nested powers multiply. All this syntax construction is primitive recursive by induction on the static loop nesting, even if substitution duplicates a large expression.

Let T be the expanded tree size including unary number slots. Each letter introduction raises maximum height by at most one. Application and composition do not raise that maximum. The height is at most T. Compute the height table through T and evaluate T operations, charging finitely many successor rows per table stage and per operation. Include readout and final bit counting. This gives the intermediate form above with primitive recursive a and b.

**A stronger automatic test.** `_depth` tries fixed heights $h=0,\ldots,8$. At every loop require seed and body output height at most h with the loop variable bounded by h. Calls to the previous map require input at most h and return height at most h. A fresh rigid or numerical map meets this condition, as does a seed word of height at most h. Static calls pass the actual height bound into the body. Under linear abstraction take maxima for composition and add one for K and right application. Ordinary application uses the sharper inequality just proved. A successful test therefore keeps every loop boundary within h. All intermediate heights are bounded by a fixed constant too, by the finite static derivation. The application table now has fixed depth. Evaluating a primitive recursive number of fixed-depth word operations by a loop is primitive recursive. Failure of this test falls back to the general bound.

For `projection-algebra` use the separate [projection counters](15-words.md#a-separate-projection-algebra) throughout. Store positive numerals, $P_j x=K^{[j]}x$ and wrapper counts. Application peels, wraps, exponentiates or multiplies counters. A term $λy.X(K y)$ with X independent of y returns X for wrapped X, K for numerical X and $P_{j+1}$ for $X=P_j$. The same independent syntax expansion now evaluates entirely by primitive recursive arithmetic.

### The remaining rank rules

The [layer identities](21-layers.md) give primitive recursive bounds for coat-square, constant-coat, constant-swap, constant-layers, final-numeral, append-K, test-reset, fixed-reset, wrapped-power and constant-reset. Their updates use arithmetic on wrapper counts, finite resets and explicit construction under rigid heads. In particular the coat parameter j is multiplied by a fixed seed index at each reset, and reset tests require only the current normal form and its one fixed test result. Repeat-number is the list or eta-square rule with a product of static clocks.

For `numeral-action` write $X_0=C_m$, $X_{i+1}=λy.E(X_i,y)$ and return $X_r C_t$. The positive m,r,t come from independent numerical expressions. Of the [six arrangements](281-six.md), $y(y x)$ and $(y y)x$ return powers of $X_{r-1}$ of counts $t^2,t^t$ respectively. At positive levels the action on a neutral builds a neutral with the previous normal form as payload. Build those previous forms in order using fresh variables. At level zero the operator is a numeral and its repeated action gives a neutral composition with count a power of m. This costs only primitive recursion. For $y(x y),x(y y),(x y)y$ the update at a numerical argument uses just one old call, with arithmetic before or after it. Expand r such steps.

The exception $(y x)y$ gives

$$ f_0(z)=z^m,\qquad f_{i+1}(z)=f_i^{[z]}(z). $$

The `numeral-thread` rule adds a final exponentiation $z^{f_i^{[z]}(z)}$ at each update. Each step costs a fixed number of successor rows, uniformly on argument maxima including m. There are r stages. These rules need the second estimate. Indeed $m=r=t=n$ in the displayed recurrence already dominates the finite rows by [281](281-six.md#the-two-diagonals), so assigning a primitive recursive bound to all of `rank` would be false.

For the two indirect `rank` programs the step is $x↦x B_x$. When $B_x y=y(y x)$ the [two-step return](281-six.md#indirect-evaluation) from $C_s$ for $s≥2$ is a counted loop on arithmetic. An odd leftover step gives a power acting on a fresh neutral. At $s=1$ the first step gives $A=B_{C_1}$ and the next gives $A B_A=C_1$ by $A C_1=C_1$, $A A=C_1$ and $B_A C_1=A$. Thus primitive recursion suffices for arbitrary numerical seed and count.

For $B_x y=(y x)y$, use the [right-rank proof](19-ranks.md#the-rank-that-stays-on-the-right). A positive rank is a counted power of one such letter with payload one rank lower. Application preserves the right rank. For each rank sum, scan the operator repetitions, performing two applications of smaller rank sum per lap. Rank zero uses numerical exponentiation or repetition. The outer step increases rank by one, so through r updates sums through $2r+1$ suffice. Readout at a positive rank first reads the lower payload, then repeats the neutral operation from a fresh variable under a binder. This is another fixed number of stages per level. Again the overall row index is primitive recursively bounded.

## Replay and limits

~~~sh
python3 -B -m unittest test_positive654
python3 -B positive654.py --atlas
~~~

Replaying the recorded positive policies of the [29-bit atlas](../results/atlas.csv) gives the following counts. On each row recorded under a newly admitted core policy the audit retries all nine older policies first.

| Recorded family after that overlap check | Primitive | Second bound only |
|---|---:|---:|
| Nine older core policies | 352,255 | 0 |
| New core coverage | 151 | 0 |
| Families, orbits, closure | 238 | 0 |
| Words | 78 | 55 |
| Rank | 24 | 4 |
| **Positive proofs** | **352,746** | **59** |

Among the 151 additions, `arrows` accepts 128, `numeric` 28 and `wide` 75, with overlaps. The remaining 818 atlas programs have no recorded positive proof. Their status is outside this replay. The checker validates the policy and proof metadata by recomputation and the tests compare the three examples with two normalizers. The growth arguments are mathematical proofs, without formal verification. The second bound is conservative. Neither result determines the exact growth law, a practical evaluation budget, or the input at which one particular record overtakes another.
