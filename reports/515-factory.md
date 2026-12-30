# 515. A word can manufacture its own instructions

[The prover](../factory515.py) accepts 27 of the [422 candidates at 38 bits](../results/round507/after513-38.csv) and 670 more at 39–41 bits. It combines [constant wrappers of zero height](294-words.md) with [dynamically generated compositions](508-peel.md). A program can compute an operator, use it repeatedly when building a new operator, and feed the result back into the same calculation.

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction without η. Only a literal $C_k$ scores k. Keep the highest score so far, starting at $-1$. **Each acceptance proves that this running record has a computable upper bound.** The proof below works from $n=4$ and absorbs earlier hits into one fixed constant. An acceptance alone leaves termination and the precise scores open.

## A triangular clock made of projections

Consider 38-bit rank **32067617**.

~~~text
00010110000000010101111011101100011010
λm.m (λa b c.a a b (λd.c)) m
~~~

Write $K x y=x$ and $P_s x=K^{[s]}x$ for $s\ge1$. Thus $P_1=K$. Generalize the final operand to $P_s c$. The program returns $X_n$ where

$$
X_0=M,\qquad X_{i+1} b c = X_i X_i b (P_s c).
$$

**Exact answer.** It normalizes everywhere and scores only at zero, with score zero. For each fixed positive input the iteration visits $P_{s(j+1)}$ at step

$$
t_j=2+j+s\frac{j(j+1)}{2},\qquad j\ge0 .
$$

At $s=1$ the visits to $P_1,P_2,P_3,P_4,\ldots$ occur at $2,4,7,11,\ldots$. To recover the actual result, stop this clock at step n.

At zero the result is $C_0$. For positive n, $M M=C_{n^n}$. Put $q=n^n$. Then

$$
X_1 b c = b^{[q]}(P_s c).
$$

Every $P_s b$ is a constant function. Consequently $X_1(P_s b)=P_s b$, and

$$
X_2 b c = \big(X_1^{[q]}(P_s b)\big)(P_s c)
         =(P_s b)(P_s c)=K^{[s-1]}b.
$$

The first state computed an exponential index. The second completely erased it. From $X_2=P_s$, the update on $P_d$ for $d\ge2$ gives $K^{[d]}P_d$. On $K^{[u]}P_d$ for $u\ge3$ it strips one wrapper overall, since the two binders of the update restore two of the three consumed by self-application and the remaining operands. At two wrappers the next step is $K P_{d+s}$, since the exposed $P_d$ acts on $P_s c$. At one wrapper $K P_{d+s}$ goes to $P_{d+s}$. Thus the full segment is

$$
P_d\to K^{[d]}P_d\to\cdots\to K^{[2]}P_d\to K P_{d+s}\to P_{d+s}.
$$

At $d=1$ it goes directly to $K P_{1+s}$ and then to $P_{1+s}$. Each segment lasts $d+1$ steps, proving the formula. All these forms are projections with normal forms different from Church numerals. $X_1$ also misses, since its second parameter sits under an unused binder. The exact law is a hand refinement of the automatic result.

## What makes a factory safe?

A **proper word** P is a finite composition of letters. Write the outermost operator first, so $u\circ v$ runs v first. A **word value** W is $K^{[d]}p$ for $d\ge0$ and proper p. The height is the maximum letter height. An outside wrapper contributes zero. Use βη equivalence inside this representation, as the readout below needs only an upper bound.

At height zero admit I, K and numerals of index at least four. At positive height i admit two kinds of letter.

* An appender $R_v x=x v$, where $v\in W$ has height less than i.
* A factory $F x$ whose value is a composition assembled from copies of x and **proper** words of height less than i. There is at least one x. For example $F x=x\circ K\circ x$ is allowed.

Each new letter is finite. A factory in a template can itself contain a previously built factory. Two distinct roles for K matter here. As an instruction K puts a wrapper on the incoming value. A value $K v$ has already been wrapped and discards the next argument.

**Application lemma.** For operator height i and argument height j, application computes a word value of height at most $\max(i,j)$. For a proper operator the sharper bound is $\max(i-1,j)$.

Induct on the two heights sorted in descending order, lexicographically. A wrapped operator discards a wrapper. For a proper operator scan its letters, maintaining the sharper bound on the intermediate value y. I and K preserve height. A numeral repeats a proper composition by concatenation and fixes a constant function. An appender calls $y v$, a smaller sorted pair since v is below i and y is at most $\max(i-1,j)$.

The new step is the factory. For proper y concatenate the prescribed pieces. For $y=K u$, consider the **outermost** occurrence of y in the prescribed composition. Everything inside this occurrence is discarded. What remains is

$$
A\circ(K u)=K(A u)
$$

for a possibly empty prefix A of static proper pieces. With no prefix return $K u$. Otherwise the one recursive application has operator below i and argument of height at most $\max(i-1,j)$. Again the pair decreases. This proves the lemma, including the case of arbitrarily many copies of y.

Composition of arbitrary word values is now effective too. Concatenate proper words, keep an outer constant unchanged, or use the displayed identity for a constant on the inside. In particular a positive composition power of a word is a word.

## The compiler in action

Take 38-bit rank **32112589**.

~~~text
00010110000110000000010111101111011010
λm.m (λa.a (λb c d.b a c)) m
~~~

The step sends a to $a F_a$, where $F_a b c d=b a c$. The essential factorization is

$$
F_a b=K\circ(b a),\qquad F_a=E\circ R_a,\qquad E u=K\circ u .
$$

Given any word a, construct its appender $R_a$. E is a factory, so $F_a$ is a proper word. The application lemma now constructs the next a. There is no uniform bound required on the heights of the successive a's.

Both examples need the recursive compiler in this search. In the triangular example, for each fixed a the map $b\mapsto\lambda c.a a b(P_s c)$ compiles by first computing $(a a)b$, then using the factory $u\mapsto u\circ P_s$. The proper word $P_s$ is just a composition of s copies of K. In the second example the incoming token to the factory is $b a$.

For a proposed abstraction $\lambda x.t$, the checker recognizes a path from x through static left and right applications and introduction of unused binders. These instructions respectively compose a static word, an appender and K after the current path. A body independent of x gives a wrapped value. The search tracks when the constructed path is provably proper.

To handle $\lambda x y.u$, follow y through a similar path. Static left operators must be proper. Static right operands can be wrapped because their appenders are proper. Also allow a left operator $h(x)$ independent of y. Every such occurrence must be the same expression after adjusting for unused binders. Recursively compile $\lambda x.h(x)$, then compose it with the factory defined by the path from y. Keep the weaker W grade if the inner computation could itself be wrapped. Each recursive search uses a smaller piece of syntax.

## From data to suspended operations

Write $A=W\to W$ for effective maps on these representations, agreeing with the represented lambda terms up to βη. A suspension $S$ is $K^{[j]}g$ where $j\ge0$ and $g\in A$. Since W acts on W, $W\subseteq A\subseteq S$. A suspension on a word yields a suspension, either by removing one wrapper or by computing the map.

**A word acting on a suspension also gives a suspension.** A wrapped operator simply returns data. Scan a proper operator by induction on its height. I and K are immediate. A numeral fixes a wrapped suspension or repeats a map by composition. An appender supplies a word as before. In a factory, if the input is a map without wrappers, every piece is a map and the result is their composition. Otherwise the outermost copy discards the suffix. Apply the static prefix to the payload by induction on the strictly smaller operator height and replace the wrapper.

This distinction is useful when a plain map cannot handle another map. The additional wrapper count lets us retain a value with delayed map calls even if several operands must be thrown away first.

## Proof search, readout and limits

The [interpreter](../factory515.py) tracks N for numerals of index at least four, I, P, W, A, S, arrows, explicit closures, constant functions, powers and unknown. To check a proposed arrow run the operator on a generic input of the domain and test membership in the codomain. The finite menu `ARROWS` includes arrows returning other arrows. These stand for effective recipes on actual representations. They require no decision about equality of functions.

A numeral on a word, suspension or known endomorphism can repeat it. On a constant it returns the same function and on a power it multiplies the count. Otherwise store its operand as a new pending power. For a power acting on a seed, try zero to four steps and find a class containing the current result. The step must take an arbitrary member of this class back into it. By induction the finite construction can then run the remaining number of times. The lower bound four ensures that even the longest prefix is available. The memoized search only reuses completed judgments. Proof budgets and recursion limits can cause abstention.

Try the answer directly and with up to four M probes. For a suspension, use as many further M probes as needed to remove wrappers, then one to produce W. For a word with an outer wrapper stop, since an unused first binder precludes βη equivalence to a numeral of index at least two. For a proper word of positive height apply M to reduce height. At height zero scan I, K and numerals. Before the first K, numerals compose by multiplying indices. After the first K each numeral fixes the accumulated constant seen on a fresh variable and each K adds a wrapper. An unused second binder precludes a large numeral. Otherwise the result is I or a numeral of known index. These are all effective operations. If the original answer were a literal $C_k$ with $k\ge2$, each probe would change its index to $n^k\ge k$. Confluence for βη forces the numerical readout, since those numerals are distinct βη normal forms. Allow one separately for small hits. This yields the claimed computable upper bound even without a proof of totality.

Why require a path through y? Allowing the repeated occurrence $T y=y(K y)$ as an ordinary instruction destroys closure. Put $Z=T\circ T$. Although $T(K u)=u$, we have $T Z=Z(K Z)$. More precisely $Z(K u)$ takes head steps to $u(K(T(K u)))$. Starting with $u=Z$ the new payload is $T(K u)$, which reduces back to u at head. This generates infinitely many head steps.

## Reproduction

Run `python3 -B factory515.py` to replay all 10,304 rows and the restrictions below. Success counts are independent of the other methods. Each restriction is evaluated only on this method's successes. A smaller number means that some proofs were lost at the same search budget. Other methods or budgets may find alternatives.

| Bits | Accepted | No factory letters | Direct factories only | Basic invariant menu |
|---:|---:|---:|---:|---:|
| 38 | 27 | 8 | 25 | 25 |
| 39 | 78 | 36 | 72 | 66 |
| 40 | 240 | 108 | 219 | 211 |
| 41 | 352 | 152 | 319 | 315 |
| Total | 697 | 304 | 635 | 617 |

Direct factories require $h(x)=x$. The basic invariant menu uses N, P, W, A and S. Removing factory letters loses 393 proofs. Requiring a direct parameter loses 62. These differences measure search coverage.

Run `python3 -B -m unittest test_factory515` for [independent finite controls](../test_factory515.py), including the triangular return times for four choices of s, the emitted composition identities, the divergent counterexample and rejection of the 93-bit universal witness. The general theorems are handwritten.
