# 296. A repeating subterm in a computation that keeps changing

Two old [33-bit holdouts](292-rivals.md) can be removed from the unrestricted race. Both have **no β-normal form at any input from two onward**. The same automatic search rules out sixteen additional 34-bit challengers on an infinite tail, including an apparently difficult candidate without a previous divergence witness. The few remaining outer self-applications need three different short arguments.

Charge only for the closed program. Apply it to $M=C_n=\lambda f x.f^{[n]}x$, using square brackets for repeated composition. Score the largest index of a literal Church numeral returned in full β-normal form through the cutoff, without η. We work on tails, so the finitely many earlier successes add at most a constant to the upper bound. In [the hierarchy of note 167](167-landmarks.md) all records covered here are eventually below $F_{\omega+c}$ for some fixed finite c.

## The two old programs

Both are $(\lambda u.u(u\,u))T$. Write $D=T T$ and write $E\leadsto V$ if finitely many forward β steps from E produce a term containing V. An infinite chain of these transitions with infinitely many actual steps is an infinite β reduction. That suffices here. On positive inputs every binder is used, so in these programs existence of a normal form would imply strong normalization by [the non-erasing lemma](224-relay.md). This argument alone gives no weak-head verdict.

**`010001100110100000011001011011010`.** Put $T t a=a(a t a)$. Then

$$
T D M=M(M D M)\leadsto D(D M),\qquad
D M=M(M T M)=M X_n,\qquad X_i=T^{[i]} M .
$$

Since $D Q=Q(Q T Q)$, substituting $Q=M X_n$ exposes $Q T$ and hence $X_n T$. For every $i>0$ the two head steps on $X_i T$ give

$$
X_i T\longrightarrow^* T (T X_{i-1} T)=T(X_i T).
$$

**`010001100110100000010110110011010`.** Change the constructor to $T t a=a t(a a)$. Write $N=M M=C_q$ with $q=n^n$. Now $T D M=M D N\leadsto D(D N)$. We have

$$
D N=N T (N N)=Y_q,\qquad Y_i=T^{[i]}(N N).
$$

This time $D Q=Q T(Q Q)$ exposes $Y_q Y_q$. For every $i>0$,

$$
Y_i Y_i\longrightarrow^* Y_i Y_{i-1}(Y_i Y_i).
$$

In both arguments $n\ge2$ guarantees the initial pair of D calls. The automatic checker below works from three. The hand calculations cover two as well.

## A finite search for infinite reductions

[packet34.py](../packet34.py) starts from $(\lambda u.A)T$ with A any application tree on u and $T=\lambda t a.B$ any application tree on t and a using both. In this section N is an abstract numeral of **any index at least three**. The initial symbolic expression is $A[u:=T]\,N$. The language has just application, T, N and a wildcard U. Each occurrence of U stands independently for any closed non-erasing term. A successful proof works for all realizations of the initial expression.

Allow an additional compression in the meaning of the syntax. When N is the immediate left child of an application $N g$, this application may stand for **any nonempty chain**

$$
C_{k_1}(C_{k_2}(\cdots(C_{k_s}g)\cdots)), \qquad k_i\ge3.
$$

Otherwise N stands for one literal numeral. With an argument y, this chain reduces to $g^{[r]}y$ where $r=\prod k_i$. Thus the following transformations work inside any context.

1. Replace $T x y$ by $B[t:=x,a:=y]$ using the two β steps. Copies of the operands can be matched separately.
2. Replace $N N$ by N. All the applications of positive numerals reduce by exponentiation.
3. Replace $N(N g)$ by $N g$. This merges two chains in the representation and costs zero actual steps.
4. Replace $N(T N)N$ by N. On any numeral of index at least three, $T C_k$ returns a numeral of index at least three since B is a pure application tree. This remains true for any number of iterations.
5. Replace $N g y$ by $g(g(g\,U))$. Unfold the composition, keeping the outer three copies. The inner residue is a valid wildcard even if it is just y.

The remaining transformations only apply **at the root** because they can discard the surrounding context.

* Select an immediate application child. In particular the right child of a compressed chain still occurs literally at its bottom.
* From $N g y$ select $g y$ or $g(g y)$ by taking the innermost calls.
* If B contains $t a$, take $N T g y\leadsto T g y$. Indeed $(T z)y$ contains $z y$ after contracting, so the thread can be followed down to one T.
* If B contains $a t a$, take $N T g N\leadsto T(T(T g))N$. Here the last N is a single numeral. For $b=C_k$, $(T z)b$ exposes $b z b$, which in turn exposes $z b$. Stop when three copies of T remain.

These are uniform implications, with no equality assumptions between different wildcards or different numerals. Unfolding can introduce fresh copies and a projection can discard most of them. Every edge either takes a real β step on the way to the selected subterm or strictly decreases the abstract syntax size. Hence automatically repeating a path around a cycle gives infinitely many actual steps. There is no inference from a long search alone.

The search uses breadth first expansion, retaining terms up to 18 leaves and expanding at most 30,000 vertices by default. It first checks for a return to an ancestor. If that fails, repeatedly delete vertices with no surviving successor from the explored graph. A surviving start admits an infinite walk, which yields a finite path followed by a cycle. The checker regenerates every allowed edge along this witness, including the link back to the cycle entry. The ledger suffixes of `subterm-i-j` count the i edges before entering the cycle and the j cycle edges on that search. Neither number is asserted minimal.

## A diagonal the checker extracted

For `0100011010000001010101101101010110` the program is $T T$ with $T t a=a t a a t$. Write $X_i=T^{[i]} M$. At $n\ge3$,

$$
T T M=X_n M T,\qquad X_{i+1}b=b X_i b b X_i.
$$

Threading the argument M down the levels reaches $X_3 M$. The innermost two calls in $M X_2 M$ give $X_2(X_2 M)$, hence $(X_2 M) X_1$. Since $X_1$ maps numerals to numerals,

$$
X_2 M=X_1^{[n]}M\,M\,X_1=C_z X_1
$$

for some $z\ge3$. Consequently $(X_2 M) X_1\leadsto X_1 X_1$. But $X_1 X_1=X_1 M X_1 X_1 M$, with $X_1 M$ again numerical. The same argument produces $X_1 X_1$ again. In the actual cycle the numeral indices are forgotten. The abstract graph finds an eight-edge return after thirteen initial edges.

## Two erasing programs

Put $K x y=x$ and retain full β-normalization without η. The preceding subterm search refuses both inputs. We instead track the effect of an unused binder. In both cases the program is $T T$.

**`0100011010000001011100011100110110`.** For $T t a=t(K t)(a t)$ we have $T T M=T X_n$ with $X_i=T^{[i]}(K T)$. Since $X_1 z=T(z X_0)$,

$$
X_2 z=X_1(K X_1)(z X_1)\longrightarrow^* T X_1(z X_1)=X_2(z X_1).
$$

These are genuine head contractions. Thus $X_2$ fails to reach a weak head normal form on every operand. This persists through each further T because $T x z$ first needs $x(K x)$ on a further argument. For $n\ge2$ an answer that fails on a fresh variable cannot be a numeral.

**`0100011010000001010111010110001110`.** Change to $T t a=t a t(K t)$ and $X_i=T^{[i]} M$. Then $T T M=X_n(K M)(K T)$. Set $A_i=X_i(K M)$. Positive numerals preserve constants, so

$$
A_1=K M,\qquad A_2=K X_1,\qquad
A_{i+1}=A_i X_i(K X_i).
$$

Once $A_i=K X_1$ this gives $X_1(K X_i)=X_i(K M)=A_i$. Hence for $n\ge2$ the final result is exactly $X_1$, with $X_1 b=b^{[n]}M(K M)$. It has just one leading binder before a rigid head and cannot yield a numeral.

## A higher-order call that can be discarded only when it fails

The program `0100011001100110100000010111010110` is $(\lambda u.u(u(u u)))T$ with $T t a=t a t$. Set

$$
D=T T,\qquad P=T D,\qquad X_i=T^{[i]}M .
$$

The result is $T P M=P M P=D M D P=X_n D P$. For $n\ge3$ this is equivalent by forward reductions to

$$D^{[n]} M\, X_1\cdots X_{n-1}\, P.$$

Here T acts on data, D uses T as an argument and P feeds D to the resulting function. There is a shortcut for the extra level.

Use the [hereditary instruction words](169-words.md) W with just two kinds of instruction. A numeral of index at least two raises its input to a composition power. An append of a lower word v sends its input y to $y v$. Composition is in execution order. Such words normalize and are closed under application. We only need nonempty words. All operands and constructors here are non-erasing.

* For a word w, $T w$ appends w to the end of its instruction list, so it remains a word.
* $D w=w T w$ is a word. The initial numeral instructions of w raise T to a counted composition power. At the first append it acts on an actual word by that many T steps, leaving only word operations. If no append occurs, the final argument w supplies the data.
* $P w=D w D$ gives either a word or a positive composition power of D. The initial numeral instructions of the word $D w$ raise D to a power. A first append, if present, acts by that power on a word. No further special operation is needed.
* If $s\ge1$ then $P(D^{[s]})=D(D^{[s]})D$ contains $D^{[s]}T$ after expansion. Its innermost call is $D T=T T T=D T$, an infinite β reduction. **Stop this branch as unsuccessful** by non-erasure. This is precisely where a general closure proof that P maps all these values back to data would fail.

The prefix before P in the displayed answer is therefore a word Y. To bound any numerical answer it suffices to evaluate $Y P M$. If the original result was $C_k$ with $k\ge2$ then appending M gives $C_{n^k}$, no smaller. The initial numeral instructions of Y build a power of P, applied at the first append or at M. A counted loop on the two data types, word and power of D, now either proves failure or finishes. Later numeral instructions just multiply a D exponent or raise a word to a composition power. Every later append or the final M turns a D power back into a word. If a D power is still left at the end, supply one additional M for readout. A failed branch before the first probe precludes normalization. A failed branch after a probe precludes the original **numerical** answer, since a numeral on positive numerals would normalize.

For the budget use the quantitative word operations of [note 169](169-words.md), including readout, bounded by $F_{\omega+1}$ on sufficiently large data size. Each application of T is list construction. Each D action uses one scan and counted iteration over data using T. Each P action similarly uses D. Each exponent can be stored in unary and each pending D power represents a fixed algorithm with just one integer parameter. Thus every loop here is a loop on **data**, including the initial construction of the $X_i$ and Y. For an increasing majorant h, a scan of at most x steps at cost h per step from x costs at most $h^{[x]}(x)$. A fixed number of such calls per step costs at most two successive applications of that last bound on a tail. A computed length can be paid for by first increasing x to include the length. Induction over the fixed recipe therefore spends only a fixed finite number of successor levels beyond $\omega+1$. This gives the asserted $F_{\omega+c}$ estimate on surviving indices and hence also on the running record. It does not claim normalization on inputs for which no score is earned.

## Replay

From the repository root, this returns the two old certificates and the new diagonal.

```sh
python3 packet34.py 010001100110100000011001011011010 010001100110100000010110110011010 0100011010000001010101101101010110
```

The expected labels are `subterm-9-2`, `subterm-4-5` and `subterm-13-8`. The other three named sources use exact syntax dispatch to the mathematical arguments above. All statements are mathematical proofs with executable searches and checks, without proof-assistant verification.
