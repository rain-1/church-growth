# 517. When does a generated operator actually demand its recursive call?

[The prover](../demand517.py) synthesizes a finite grammar of calls, including the closures manufactured by those calls. A cyclic proof must show that **every** proposed call forces another at the head. This permits arguments to be discarded. For example, $(\lambda g.K\,M\,(g\,g))(\lambda g.K\,M\,(g\,g))$ contains all the ingredients of an infinite reduction. It still returns the input M.

Use full normal-order β reduction without η. Write $M=C_n=\lambda f x.f^{[n]}x$ and $K a b=a$. Each closed program P gets M at no cost. A literal $C_k$ in normal form scores k. **Each successful judgment gives $k\le12$ at every $n\ge10$**, so the running maximum is bounded by the maximum of 12 and a finite constant for earlier hits. The solver need not compute that constant or decide the whole domain. Some examples admit sharper answers.

## A machine that diverges on every positive even input

Rank **24663932** at 38 bits is `00010001101000010101101100001100011010`. Write

$$
 T b=b(K b),\qquad A a=a\,M\,T\,a,\qquad P M=A A.
$$

At zero and on odd inputs it normalizes to a nonnumerical answer. At every even input from two it has no weak head normal form.

For positive n, $T M=K M$ because a positive power of a constant function gives the same function. And $T(K u)=u$. Now

$$
 A A \to^* M\,M\,T\,M\,T\,A
       \to^* (T^{[n^n]} M)\,T\,A.
$$

At odd n this gives $K M\,T\,A=M A$. The normal form is one lambda with the fresh variable at head in the body. Indeed each A call on a neutral term with normalizable arguments just appends three normalizable arguments. Thus the result misses.

At even n we obtain $M T A=T^{[n]} A$. Here a single innermost application already dooms the calculation. For every $n\ge2$,

$$
\begin{aligned}
 T A &\to A(K A) \to^* A\,T\,(K A)\\
     &\to T\,M\,T\,T\,(K A) \to^* M\,T\,(K A) \\
     &\to^* T^{[n]}(K A) \to^* T^{[n-1]}A.
\end{aligned}
$$

Every T outside the final $T A$ first demands its operand, since its body begins with that operand. The return starts with a head contraction, and the intervening β reductions cannot increase a finite remaining weak-head cost by [the head-step lemma](115-spine.md). The cost would have strictly decreased upon demanding the same term. At zero a separate direct reduction gives $A A\to^* T A\to^* T T (K A)\to^* A$, a normalizing miss.

## One more argument makes the loop visible

At 38 bits rank **24639935**, `00010001101000000101010111011101101010`, has $P M=G G$ where $G a b=a\,M\,a\,b\,b$. This is always a weak-head halter. Yet it lacks a head normal form for every positive n. For an arbitrary further argument z,

$$
 G G z\to^* M\,M\,G\,G\,z\,z\to^* (G^{[n^n]}G)\,z\,z .
$$

Supplying one argument to $G u$ forces u with at least one argument. Removing the outer copies therefore demands $G G$ with at least one argument again. A least finite weak-head cost among such calls is impossible. The numerical count is irrelevant beyond positivity. The prover discovers a delayed obligation with one arbitrary argument, as it does for the erasing 38-bit rank 32114990. Requiring an immediate loop loses both proofs.

## Semantic classes and the proof rule

A trial fixes parity and a delay $d\in\{0,1,2\}$. In the following definitions a term belongs to a class when some **forward β reduct** is a representative. We allow zero steps. Applications of class symbols to one another describe independent choices from the two classes, even when the same symbol appears twice.

* U is any term. N is a numeral of index at least ten with the trial parity. A power of a class V is an abstraction $\lambda z.v^{[p]}z$ with $v\in V$ and p of that same parity and lower bound.
* A closure is literal lambda code with a tuple of classes for its captured variables. Substitute representatives without capture. Ignore unused variables. These classes and powers are finite trees, although the graph of calls can be cyclic.
* A **clean** class is built from these constructors only. In particular it contains no proof hypotheses or rigid observation tags.
* A proposed grammar S is a finite set of pairs $(A,B)$ of clean classes with A a power or closure. A target is $a\,b$ with $a\in A,b\in B$, with **at least d trailing operands**, followed by any suffix.
* Write $D_j(S)$ for terms which, when given **any** j operands, have a forward β reduct to a target. This statement can be used without knowing whether the targets diverge. For $D_0$ it asserts a return at the head of the entire expression.

Thus a direct invocation of a pair in S can be assigned $D_d$ immediately. Applying a term of grade $D_j$ to another argument gives $D_{\max(0,j-1)}$. If applying a closure to d arbitrary arguments gives $D_0$, classify the closure as $D_d$. This last rule allows a power to regenerate its own demand invariant after manufacturing a new closure.

**Validation.** For every pair in S replay its application, forbidding the direct invocation rule at the root of this one call. Unfold the closure body or power. Supply d additional arbitrary operands and require $D_0$. An unknown argument can be erased, but forcing U itself gives only U. An unproved circular subcalculation also gives U.

Proof of the rule uses two inductions. First, for fixed S, finite replay derives actual class inclusions under the interpretation just given. Closure substitution and ordinary application are compositional by closure under forward reduction to representatives. The hypothesis rule follows from the definition of target. The remaining numerical cases are given below. A forced root has a lambda after reducing the operator to its representative, and its body computation consumes a genuine head contraction. Consequently every pair in a validated grammar, on d or more further arguments, reduces to another target with at least d further arguments, spending a head contraction. A pair alone belongs to $D_d$, and a $D_0$ return has already paid the d arguments needed by the next pair. Erasing or ignoring a supplied argument at the outer call is permitted if the returned target has enough arguments of its own.

Second, assume there is a least finite weak-head cost of a target. Reducing the input pair to representatives cannot increase that cost. The forced root consumes a head step. All remaining forward reductions still cannot increase the cost. The next target contradicts minimality. It follows also that a $D_j$ term has no head normal form. A head normal form supplied with j fresh variables can expose a weak head, whereas every such application here reaches a divergent target.

## Discovering the grammar

Use $C_p C_q=C_{q^p}$, and $C_p(\lambda z.v^{[q]}z)=\lambda z.v^{[pq]}z$. Both new indices preserve parity and the lower bound. Applying a numeral to any other grade builds a power. To apply a power, follow its action on the seed for up to ten transitions. A repeated class after one or two steps gives a certified orbit by repeated application of the same inclusions. The trial parity determines its endpoint. If no informative orbit was found, give the last three steps a completely unknown seed. This discards the entire prefix and uses only the known lower bound on p.

The discovery pass tentatively marks repeated active clean calls. For positive delay it also proposes clean calls encountered more than once in memoized evaluation. Replay discards failing pairs in batches, clearing derived judgments after each removal. Once all remaining pairs validate, clear the cache again and reevaluate the source. This is a sufficient search. Pruning can lose a different proof. The first optimistic run can stand alone only when no assumptions were introduced.

At readout observe $P M f x$ for fresh rigid f,x. A score k requires the result to reduce to $f^{[k]}x$. Keep exact chains through length 12, an uncertain unary f application, and a wrong rigid head. A further argument to x or to a nonempty f application gives a wrong head. Applying f to a lambda, bare f, a wrong head or a proved $D_j$ cannot give a chain. A final lambda, bare f, wrong head or $D_j$ excludes all scores. U and uncertain unary results decline. The rigid tags never occur in a candidate pair. Separate proofs are required on both parities.

## Independent measurements

Each row starts with the programs still open after [513](513-repeat.md). Counts use the first successful trial on each program, trying the original and then a β simplification. Trials run in order of increasing delay within each representation. A cycle label records a validated nonempty grammar in at least one parity. Shape labels need only the ordinary observation.

| Bits | Cycle at delay 0 | Cycle at delay 1 | Shape | Total |
|---:|---:|---:|---:|---:|
| 38 | 37 | 6 | 0 | 43 |
| 39 | 172 | 27 | 0 | 199 |
| 40 | 648 | 101 | 3 | 752 |
| 41 | 1,328 | 249 | 0 | 1,577 |

No first successes required delay two. Other methods may overlap these **2,571** proofs. Run `python3 -B demand517.py 38 39 40 41` and `python3 -B -m unittest test_demand517`. [The tests](../test_demand517.py) check finite return identities, delayed and erased calls, refusal of the universal construction, and bounded observations of accepted programs through 20 bits. Timeouts give no evidence. The cyclic soundness argument is mathematical and has no Lean certificate here.
