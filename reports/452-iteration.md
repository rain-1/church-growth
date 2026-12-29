# 452. All 10,474 closed iterators through 23 bits

A local proof obligation inside [wrapper 136](449-probes.md) gives a small exhaustive problem about functions on Church numerals. For a closed binary lambda term d consider

$$
 f_d=\lambda n.n\,d,\qquad
 f_d\,\overline j\to^*\lambda r.d^{[j]}r .
$$

Count the bits of **d**. The wrapper $\lambda n.n\,d$ adds six bits. The question is existence of a full β-normal form, without η. No Church numeral output is required. The index zero always succeeds.

| First failing Church input | Number of d of at most 23 bits |
|---|---:|
| None, proved for every input | 10,462 |
| 1 | 9 |
| 2 | 3 |
| Unknown | 0 |

These are results of the [exhaustive replay](../iteration49.py) together with the proofs below. The [Lean development](../Church/ForestStage.lean) checks the general iteration principle and the induction on pairs in an abstract term algebra. The classification of the individual programs and the enumeration are outside Lean.

**The two shortest normal operators that fail to iterate both cost 20 bits.** One fails by getting stuck computing a head, the other by endlessly creating new work beneath a rigid head. The full terms $f_d\,\overline 2$ each expose a lambda.

## The exact meaning of V

Work with open terms modulo β-conversion. R is the normalizers with free head and no leading lambda. H is all normalizers. A carrier s is any set between R and H. Write $E(s)=s\to s$ for functions preserving s by application and let $V=\bigcup_s E(s)$.

**Theorem.** A term d belongs to V exactly when $d^{[j]}r$ normalizes for every rigid r and finite j.

One implication is induction inside the witnessing carrier. For the other take the set of all those iterates. It contains R by the zero iterate, lies in H by hypothesis and is closed under d. This is the least possible carrier for d. The two directions are checked by `iteratesIff`.

For closed d, testing on a fresh variable at each j is also enough. In a normal form replace the fresh head by a rigid normal form. No new redex appears because a rigid has no leading lambda. Renaming bound variables avoids capture. Conversely fresh variables are rigid. Thus membership in V is exactly totality of $f_d$ in the stated sense. In [449](449-probes.md) it justifies choosing $k=\lambda b c.d$ for the reader. A failure of this sufficient reader test leaves the behavior of the surrounding program open.

## A small automatic prover

The first search names a carrier. Try every arrow expression with at most four explicit arrows over $R,L,A,H$, where $L=(L\to H)\to R$ is the least solution and $A=L\to H$. The argument of [441](441-arrow.md) gives $L\subseteq A$. The two letters L,A name recursive types, so even a short witness can contain unbounded behavior.

Check d against $s\to s$ by descending through the β-normal syntax. At a lambda open the requested arrow and check the body in the extended context. For goal H test on a fresh rigid. At a variable head start with its context type, open one arrow per argument and check that argument against the domain. A rigid accepts a normalizer and stays rigid. Compare the final result with the goal by identity, bottom R, top H, $L\subseteq A$, or structural arrow comparison reversing the domain. Named types unfold as needed. The replay receives a carrier tree and the source. It repeats the typing checks without searching for a tree. The same [implementation](../polar49.py) checks open reader bodies.

For the comparison we also ran the earlier [recursive-type prover](432-semantic.md) independently on each normal body, with iteration enabled, zero preliminary passes, contexts 0 and 1 and budget 5,000. Its separate checker replays every positive result.

| Closed β-normal bodies | Through 22 bits | Through 23 bits |
|---|---:|---:|
| Total tested | 1,797 | 2,932 |
| Earlier recursive-type run | 1,732 | 2,834 |
| Four-arrow search alone | 1,792 | 2,922 |
| Additional successes from induction | 3 | 5 |
| Additional successes from the earlier run | 0 | 2 |
| Certified failures | 2 | 3 |

The last three rows are incremental after the arrow search. The earlier solver is still essential in this portfolio. It covers the following two 23-bit terms left by the new rules, with $\kappa a=\lambda z.a$ for fresh z.

~~~text
00000110011100111000110   λa b. b (a (a (κ a)))
00000111001100111000110   λa b. a (b (a (κ a)))
~~~

The observed coverage depends on the panel and search limits. These examples were used to develop the methods. The numbers measure reproducible coverage on this set.

## Synthesizing observations on the whole orbit

The next five proofs require only three simple kinds of tests. Let $I=\lambda z.z$. Write $C_n$ for all iterates of length at most n starting at any rigid. We seek a proof by induction that every member normalizes, possibly accompanied by further facts. Initially $C_0=R$. Then

$$
 C_{n+1}=R\cup\{d a\mid a\in C_n\}.
$$

Try combinations of the observations **I** ($a I$ is rigid) and **P** ($a b$ is rigid for all $a,b\in C_n$). Prove $d a$ normal by a fresh test. For I, check $d a I$ is rigid. For P, it suffices to check $d a b$ and $d a(d b)$ are rigid for arbitrary old a,b. Indeed the new left operand is either rigid or $d a$. In the second case the right operand is either a rigid already present at stage n, or $d b$. This is the `stageTest` lemma. Every use of an induction hypothesis concerns the previous stage.

The search instantiates each obligation with symbolic variables, performs head β steps, and recognizes a prefix known rigid by a hypothesis. Every remaining operand of such a head must be checked for normalization. A budget miss returns unknown. Here are the three successful combinations.

~~~text
I    000001011010011100010    λa b. b b (a I)
P    000001011011001110110    λa b. b a (a a)
IP   0000010110001001110110   λa b. b I (a a)
~~~

* **I.** $d a I\to^*a I$. On a fresh r we get $r r(a I)$.
* **P.** $d a b=b a(a a)$ and $d a(d b)\to^*a b(b b)(a a)$. All the displayed old pairs are rigid. Taking b fresh also checks normalization.
* **IP.** $d a I\to^*a a$, $d a b=b I(a a)$ and $d a(d b)\to^*b b(a a)$. Removing either fact makes the corresponding search fail.

There are two other one-variable templates. A requires $a a$ rigid and K requires $a(\kappa a)r$ rigid for every rigid r. For each, the prover checks the observation after substituting $d a$ for a, with normalization checked separately. Both hold initially by rigidity.

~~~text
A    00000101100011001110110   λa b. b (κ b) (a a)
K    00000110010111000111010   λa b. b (a (κ a) b)
~~~

* **A.** With $x=d a$, $x x\to^*x(a a)(a a)\to^*(a a)(\kappa(a a))(a a)(a a)$. This is rigid if $a a$ is. Also $x r=r(\kappa r)(a a)$.
* **K.** $x r=r(a(\kappa a)r)$ is rigid by hypothesis. Now $x(\kappa x)r\to^*x r$, supplying the next hypothesis.

These are finite searches over supplied observation templates. The program chooses the test set and checks the reductions. It does not invent the template language.

## Moving a single application changes totality

Here are all three failures at input two.

~~~text
00000101101001110110      λa b. b b (a a)
00000101110110011010      λa b. a a (b b)
00000101100111000111010   λa b. b (a (κ a)) b
~~~

Each d is already normal. Let r be fresh, $x=d r$ and $s=x x$.

1. For the first term $d x\to\lambda b.b b\,s$. Now $s\to^*s(r r)$ by head reductions. Head evaluation can never expose a head. The enclosing rigid b forces s during full readback.
2. For the second $d x\to\lambda b.s(b b)$ and $s\to^*(r r)s$. A head appears immediately. Each attempt to finish its operand encounters the identical obligation. Normal order never finishes.
3. For the third put $t=x(\kappa x)$. Then $d x\to\lambda b.b\,t\,b$ and $t\to^*t$ in three head steps. Compare with K above. Moving the final b outside the parenthesis turns the inductive return into a loop.

These are forced normal-order computations. By the normal-order normalization theorem none has a full normal form at two. An arbitrary looping subterm in a possibly erased position would not justify this conclusion. The checker verifies the exact surrounding shapes and contractions.

## From normal bodies to all sources

Enumerate terms using the [BLC context generator](../tick_census.py) with zero holes. A variable of index i costs $i+1$ bits, abstraction costs two plus its body, and application costs two plus its children. The generator tries each legal variable, the smaller body at depth one higher and every ordered split of the remaining application budget. These cases are disjoint by the prefix encoding. The tests compare the normal subset with a separate grammar and check the count of distinct strings.

Run leftmost outermost β steps, preserving the original index question by β-conversion. At normal form apply the preceding methods. If a body lacks a full normal form then it already fails the first iteration, by the fresh-variable test. The complete input-one exception list is

~~~text
010001101000011010
00010001101000011010
0000010001101000011010
0100011010000001110110
0100011010000110011010
0100011010000101101010
0100000111011000011010
0100011001101000011010
0100010110101000011010
~~~

The checker recognizes two obstructions, possibly beneath leading lambdas. In the first, the term is an application tree with at least two leaves, each a lambda whose body is a binary application tree of at least two copies of its bound variable. A contraction replaces one operand by at least two copies, consumes the function leaf, and preserves this class. Every tree still contains a redex at a deepest application. In the second, $q=\lambda x y.x x$ gives $q q\to\lambda y.q q$, the only possible contraction up to renaming. These checks cover all nine cases after at most one preliminary contraction. A timeout is never a negative answer.

## Reproduction and limits

~~~sh
lake build Church.ForestStage
printf '%s\n' 'import Church.ForestStage' 'open Church.ForestReset.Algebra' \
  '#print axioms iteratesIff' '#print axioms stageTest' | lake env lean --stdin
python3 -BO iteration49.py
python3 -BO -m unittest test_iteration49 test_polar49 test_semantic
~~~

The [tests](../test_iteration49.py) exercise missing hypotheses, invalid witnesses, altered loop certificates, erased divergence, exhausted fuel and the entire small panel. Both Lean theorems report no axioms beyond their explicit algebra parameters. The Python rules share implementation between proof search and replay for several checks. The independent enumeration comparison and the direct arguments for exceptional terms guard against some mistakes. A fully checked bridge from literal BLC to the Lean statements remains open.

The next interesting threshold is the first operator that survives **two** iterations and fails later. No such operator occurs through 23 bits. A useful search would generate terms that force delayed use of a saved argument, then minimize the source and verify the lower sizes. This targets the point where a proof needs to remember a longer history. [453](453-delay.md) finds two 28-bit examples and proves a general delay law.
