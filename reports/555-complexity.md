# 555. How hard is it to decide which record eventually wins?

[The last-loss problem](168-last-loss.md) · [Self and Feedback](553-clock.md) · [The running record](529-state.md#one-experiment-three-races)

Suppose two programs keep producing new records. Will the first eventually stay strictly ahead? A surprising amount depends on **which side** we know will always finish with a numeral. A guarantee on the prospective winner lowers the complexity. A guarantee on its opponent leaves the full difficulty intact.

| What is given or required | Complexity of eventual strict dominance |
|---|---|
| Both programs are promised strict | $\Sigma^0_2$-complete on the promise |
| Only the left program is promised strict | $\Sigma^0_2$-complete on the promise |
| The decision must also certify that both programs are strict | $D_2(\Sigma^0_2)$-complete |
| Arbitrary programs, even with one fixed strict opponent on the right | $\Sigma^0_3$-complete |

The last row holds even when the left program succeeds at **every even input**, and even when it never falls behind on running records. The remaining question can be whether ties eventually stop.

## The language and the comparison

Give a closed binary lambda calculus program $P$ the free Church numeral $C_k=\lambda f x.f^{[k]}x$. Use full normal-order β reduction without η. Only a literal $C_j$ up to renaming earns score $j$. Divergence and other normal forms earn no score. Write

$$
R_P(n)=\max\big(\{-1\}\cup\{j:\exists k\le n,\ P C_k\to_\beta^* C_j\}\big).
$$

A program is **strict** if it scores at every natural input, including zero. The question is

$$
P\succ Q \quad\Longleftrightarrow\quad
\exists N\ \forall n\ge N\quad R_P(n)>R_Q(n).
$$

A tie is a failure of strict dominance at that cutoff. All theorems below concern finite program descriptions of **unbounded** length. Validity and closedness of the input syntax are decidable.

We use computable many-one reductions. In the arithmetical hierarchy $\Sigma^0_2$ allows an existential block followed by a universal block, $\Pi^0_2$ the reverse, and $\Sigma^0_3$ an existential, universal and existential block in that order. We use primitive recursive final tests, with bounded quantifiers and tuple coding allowed. Write $D_2(\Sigma^0_2)$ for the differences $A\setminus B$ of two $\Sigma^0_2$ sets. Equivalently these are intersections of a $\Sigma^0_2$ condition and a $\Pi^0_2$ condition. For a promise problem an upper bound means a predicate of that complexity agreeing on every promised pair. A hardness reduction must satisfy the promise on **all** its outputs, including no instances.

## What we can observe after a finite time

Let $r_P(n,s)$ be the largest numeral index seen through input $n$ after at most $s$ β contractions **per input**, with the same default $-1$. Let $H_P(n,s)$ say that every one of these $n+1$ runs has already returned a numeral. Both tests are primitive recursive on codes. A bounded simulation can iterate the de Bruijn syntax operations and inspect each resulting term. The size of an intermediate term can be enormous.

For every fixed $n$, $r_P(n,s)$ increases weakly to $R_P(n)$ and eventually stabilizes. There are finitely many successful inputs through $n$, each with a finite success time. This observation gives no general algorithm for detecting the last change. In contrast, whenever $H_P(n,s)$ holds, we can tell that the left record is final.

### A promise on the left suffices

Consider the following $\Sigma^0_2$ predicate.

$$
J(P,Q)\quad\Longleftrightarrow\quad
\exists N\ \forall n\ge N\ \forall s\quad
\big(H_P(n,s)\Rightarrow r_P(n,s)>r_Q(n,s)\big).
$$

If $P\succ Q$, the test holds because a complete left record beats even the final right record. Conversely, if $P$ is strict, at each cutoff we can take $s$ sufficiently large for the left side to be complete and for the right record to have stabilized. Then $J$ gives the desired strict inequality. Nothing about the right program needs to be promised.

[Report 168](168-last-loss.md) proved completeness with both sides promised strict using increasing functions only one unit apart. Here is a second hardness proof that also puts both sides **above our 41-bit growth champion**.

Take any $\Sigma^0_2$ predicate $\exists a\,\forall b\,L(i,a,b)$. At stage $t$ let $a_t$ be the least $a\le t$ passing all tests $b\le t$, or $t+1$ if none passes. Set $D_i(t)$ to the primitive recursive test $a_t=a_{t+1}$. A least genuine witness eventually stays selected, since every smaller candidate eventually fails. If the selection stabilizes at some $a$, then for all sufficiently large $t$ it cannot be the fallback $t+1$, so $a$ passes every test. Thus

$$
\exists a\,\forall b\,L(i,a,b)
\quad\Longleftrightarrow\quad D_i(t)\text{ is eventually true}.
$$

Now use the [seed theorem of 553](553-clock.md#any-prescribed-pattern-even-above-the-41-bit-function). The two terms have the form $\lambda m.m\,T\,m\,G_i\,m$, with the same $G_i$ and these bodies for $T$.

~~~text
Self     h f y = y y h f y
Feedback h f y = f y h f y
~~~

On positive $t$, the seed computes $t^{t-1}$ if $t\ge3$ and $D_i(t)$, and $t^t$ otherwise. Both sources are strict. Their records eventually exceed the record of [R](267-record-race.md), and at all sufficiently large cutoffs $t$ the Self record beats the Feedback record exactly when $D_i(t)$ holds. In particular these pairs meet both promises. This proves hardness for the first two rows.

## Requiring both programs to be strict

The new decision problem accepts exactly those pairs for which

$$
J(P,Q)\quad\land\quad
\forall n\ \exists s\ \big(H_P(n,s)\land H_Q(n,s)\big).
$$

The second conjunct asserts both strictness conditions and makes $J$ exact. This gives membership in $D_2(\Sigma^0_2)$.

We will use a simple operation twice in the lower bounds. Given a primitive recursive test $B(i,k,s)$ and a program $P$, form a program which on input $k$ searches $s=0,1,\ldots$ for a passing test, then returns $P C_k$. One λ implementation is

~~~text
Y       = λf.(λx.f (x x)) (λx.f (x x))
Wait    = Y (λw k s.(B i k s) (P k) (w k (Succ s)))
Guard P = λk.Wait k Zero
~~~

Here $i$ is a fixed numeral, `Zero` and `Succ` are the Church zero and successor, and the test returns the Boolean that selects the first or second branch. A primitive recursive description compiles by composition and numeral iteration on index-value pairs as in [553](553-clock.md#any-prescribed-pattern-even-above-the-41-bit-function). All the constructions yield closed terms after expanding the definitions. To check the evaluation order, put two distinct free variables in the branches. Head reduction of the test with these arguments reaches the selected variable. Substituting the actual branches preserves that head computation up to the selection. Thus a failed test forces the next search at the head. If no witness exists the run never reaches a weak head, and if a witness exists it reduces to the requested program call.

For hardness take any intersection $A\cap C$ with $A\in\Sigma^0_2$ and $C(i)\equiv\forall k\,\exists s\,B(i,k,s)$. Construct the strict pair $(P_i,Q_i)$ above for $A(i)$, and guard only $P_i$ using this test for $C$. If $C(i)$ holds, every search ends and all scores are unchanged. Otherwise the left program diverges at some input, so the pair fails the strictness requirement regardless of the record order. This realizes exactly $A\cap C$.

Even one missed input can matter here. A comparison that ignores finitely many initial cutoffs still has to reject the pair if the question itself requires strictness at zero.

## Arbitrary programs

Without the promise on the left there is still an exact description.

$$
P\succ Q
\quad\Longleftrightarrow\quad
\exists N\ \forall n\ge N\ \forall s\ \exists t\quad
r_P(n,t)>r_Q(n,s).
$$

If the final left record wins, eventually it beats any observed right record. Conversely take $s$ after the right record has stabilized. The witnessing $t$ exhibits a left score higher than the final right one. This proves the $\Sigma^0_3$ upper bound.

### A record that detects membership one cutoff at a time

Let $W$ be any computably enumerable set of natural numbers. Give both programs very simple numerical targets.

$$
P_W(k)=
\begin{cases}
2k+2 & k\in W,\\
\text{diverges} & k\notin W,
\end{cases}
\qquad Q(k)=2k+1.
$$

Use the guard above to ask whether $k$ has appeared by stage $s$ of a fixed enumeration of W. Bounded simulation gives a primitive recursive test. Doubling and adding the small constants are ordinary Church routines.

At cutoff $n$, every earlier left answer is at most $2n$. The only possible winning answer is precisely the one at $n$. Therefore

$$
R_{P_W}(n)>R_Q(n)\iff n\in W,\qquad
P_W\succ Q\iff W\text{ is cofinite}.
$$

Here cofinite means that only finitely many natural numbers are missing. This is a uniform transformation from an enumeration procedure to a pair of BLC sources with the right source fixed.

### Why cofiniteness is complete

For a stage enumeration $W_s$ the condition $\exists N\,\forall n\ge N\,\exists s\ (n\in W_s)$ gives membership in $\Sigma^0_3$. For hardness start with any predicate

$$
\exists a\ \forall b\ \exists c\ L(i,a,b,c).
$$

At stage $s$ compute, for each $a\le s$,

$$
\ell_a(s)=\max\{k\le s:\forall b<k\ \exists c\le s\ L(i,a,b,c)\}.
$$

The value zero always qualifies. These lengths never decrease. For each fixed $a$, the lengths grow without bound exactly when every test $b$ has a witness. Otherwise the first failed test bounds the length forever.

Maintain a finite list of markers. Each marker reserves a distinct number outside the enumerated set. Begin with no markers and perform the following steps at stage $s=0,1,\ldots$.

1. Among the previously tracked candidates $a<s$ whose length increased since stage $s-1$, take the least one if any. Release every old marker with index $j\ge a$ by enumerating its reserved number into W and removing that reservation.
2. Fill all missing marker positions $0,\ldots,s$, in particular the new position $s$. Assign distinct fresh numbers larger than $s$ and all numbers used so far.
3. Enumerate into W every number at most $s$ that is currently unreserved.

All operations are finite and effective uniformly in $i$. Once stage $k$ has passed, a number $k$ outside W must be reserved. If its marker ever moves, $k$ enters W. Thus the complement consists precisely of the values that remain permanently reserved.

If a candidate $a$ has unbounded length, every marker $j\ge a$ moves infinitely often. At each increase of $\ell_a$ the least improving candidate is at most $a$. Only the finitely many earlier markers can leave permanent gaps. If no candidate has unbounded length, each marker $j$ is affected only by the finitely many increases of the finitely many candidates $a\le j$. It eventually reserves a permanent value. These values are distinct, leaving infinitely many gaps. The enumeration is cofinite exactly in the desired case.

This proves the lower bound without assuming a cofiniteness theorem.

### A fixed fast opponent, and at most one hole in a row

The reduction can have much more growth and much less divergence. Replace W by

$$
W'=\{2k:k\ge0\}\cup\{2k+1:k\in W\}.
$$

This preserves cofiniteness. Let $f$ be the output index of any fixed strict source with an eventually strictly increasing, unbounded tail. The [46-bit Feedback program](494-feedback.md) qualifies. Keep that source unchanged on the right. On the left wait for $k\in W'$ and then run the same source on the successor of $k$.

For all sufficiently large $n$, the right record is $f(n)$. Every earlier left score is at most $f(n)$. If $n\in W'$ the new left score is $f(n+1)>f(n)$. Otherwise $n$ is odd, so $n-1\in W'$ and the preceding left score is exactly $f(n)$. On this tail the record race has just two outcomes.

| Cutoff | Left record | Right record |
|---|---:|---:|
| $n\in W'$ | $f(n+1)$ | $f(n)$ |
| $n\notin W'$ | $f(n)$ | $f(n)$ |

For a version that never falls behind even at the initial cutoffs, take $f(n)=n$. The same table holds from zero since zero belongs to $W'$. Thus allowing isolated failures already forces the full $\Sigma^0_3$ difficulty.

## Scope

These are mathematical reductions on program descriptions. They give no fixed bit threshold for particular examples, computational cost estimate for the finite census or Lean verification. The moving markers supply the unbounded quantifier in the hardness proof. The actual extra freedom needed in the record race is small. A program can draw level with a completely understood opponent every time it fails, win every time it succeeds, and still leave a complete third-level question about whether its lead eventually becomes permanent.
