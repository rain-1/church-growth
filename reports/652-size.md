# 652. The first six programs above Ackermann by output size

[The six comparisons](653-exchange.md) · [Bounding the normalization proofs](654-positive.md) · [Higher witnesses](655-witnesses.md) · [Audit](../size652.py) · [Coverage by length](../results/size652/coverage.csv)

**The minimum is 29 bits. Exactly six programs through that length beat the Ackermann diagonal. One eventually beats every other eligible program.** Its answer has only one initial lambda on every positive input. A search scoring only Church numerals gives it nothing there.

~~~text
00010110000110000101101101010
I = λm.m (λx.x (λy.y x y)) m
~~~

Give the closed BLC program the Church numeral $C_n=\lambda f z.f^{[n]}z$ for free. Count every bit of the **unshared full β-normal form** of $P\,C_n$, reducing under binders without η. Write this score as $s_P(n)$. Admit programs with a normal form at all sufficiently large n. A beats B when $s_A(n)>s_B(n)$ at **every sufficiently large n**. Earlier peaks confer no advantage. See [651](651-holes.md) for what changes with a running maximum.

Use [the hierarchy of 167](167-landmarks.md), $F_0(x)=x+1$, $F_{i+1}(x)=F_i^{[x]}(x)$ and $A(n)=F_\omega(n)=F_n(n)$. Our champion satisfies

$$
\boxed{A(2n+1)<s_I(n)<A(2n+2)}\qquad(n\ge24).
$$

It takes the previous answer x and puts x **inside the next instruction** $B_x=\lambda y.y\,x\,y$. Then x itself runs that instruction. If the previous answer has rank a, the new answer has rank $a+1$. The crucial inner call on a rank-b operand Y is $(Y\,x)\,Y$. Both applications lower the sum of the two ranks by one. This proves termination. Keeping the number of copies made by each application shows that both ranks actually contribute to the growth. The top-level calculation uses ranks $n-1$ and n together. [Report 653](653-exchange.md) gives the recurrence and matching estimates.

## What changes at 29 bits?

Read down this table in decreasing order. Every comparison between rows holds from $n=24$ onward. Application associates left. Write $G\,x\,y=y\,x\,y$, $R\,x\,y=y\,x$ and $V\,t\,a=a\,t\,a\,a$. Each abbreviation represents the source in the [encoding table](653-exchange.md).

| Place | Program | Location of its size |
|---:|---|---|
| 1 | $I=\lambda m.m\,(\lambda x.x\,(\lambda y.y\,x\,y))\,m$ | Between $A(2n+1)$ and $A(2n+2)$ |
| 2 | $P=\lambda m.m\,(m\,R\,m)\,m$ | Above L and below $F_{n+2}(n)$ |
| 3 | $L=\lambda m.m\,(\lambda x.x\,x\,(\lambda y.y\,x))\,m$ | Above $A(n+1)$ |
| 4 | $H=(\lambda b.b\,b)\,V$ | Above D and below $A(n+1)$ |
| 5 | $D=\lambda m.m\,G\,m\,m$ | Above $F_{n+1}(n)$ |
| 6 | $Q=\lambda m.m\,R\,m\,m\,m$ | Between $A(n)$ and $F_{n+1}(n)$ |

All six normalize everywhere. All six even beat the length $5A(n)+6$ of the numeral for the diagonal, by the factor $8n$ in the lower bound for Q. Under the [old numerical record](280-exchange.md), P lost to H infinitely often. Here even a waiting list of arguments contributes its whole length. P beats H on the entire tail and **two other programs** that never again return numerals, I and L, beat H too.

## Proof of exhaustiveness

The [replay](../size652.py) parses every source in [the integrated census](34-order.md), checks closure and round-trip encoding, rejects duplicates, and checks the count at each length against [the BLC recurrence](../blc.py). This gives a finite partition. We use the archived proofs of domains and size laws, then replay new upper bounds on every remaining source. A simplification is a forward β reduction. Confluence preserves the result, including under full normalization.

| Through 29 bits | Number | Reason |
|---|---:|---|
| Finite domain | 818 | Ineligible by [23](23-census.md) |
| Exact eventual size law | 348,411 | [Size algebra](25-size-algebra.md), [fixed loop expressions](29-indices.md) and [integrated order](34-order.md) |
| Further primitive recursive bounds | 4,388 | [Positive proofs](654-positive.md), guarded words and the final short inductions below |
| Above A | 6 | [Direct lower and upper bounds](653-exchange.md) |
| **Total** | **353,623** | **No undecided row in this comparison** |

The 348,411 include 300 numerical recurrences added after the original atlas. Each law uses a fixed finite expression of arithmetic, residue cases and counted loops on integers. Such laws are primitive recursive. A primitive recursive bound is eventually below A by the [finite-row argument](281-six.md). This is sufficient to exclude a challenger even if we cannot compare it with another slow program. The global winning threshold is **not** asserted to be 24. That explicit threshold compares the six, while the other comparisons are eventual.

[Every additional program](../results/size652/exceptions.csv) has its proof method and representative recorded. Of the 4,388 primitive recursive bounds, 4,349 follow from [654](654-positive.md), 17 from the next lemma, and 22 from the remaining cases. No rule discards a program for failing the numeral test.

## A word can grow in depth without growing in recursion rank

This is the purpose of [words652.py](../words652.py). For example take

$$
\lambda m.m\,(\lambda a\,b.a\,(m\,(b\,a))).
$$

Starting at a fresh variable a, each new function first applies its argument to the **old function**, repeats the result as a composition n times, then runs the old function. The [ordinary word proof](15-words.md) increases the depth bound at every step. We can evaluate the unshared answer by primitive recursion even with those unbounded depths.

A word represents a unary composition in execution order. The empty composition is the identity. Preserve the distinction between a bare letter and its one-argument expansion. A fresh variable is a neutral letter, as is any variable with normalized operands. Store syntax using fresh names with explicit scope. All tree construction and conversion to de Bruijn indices at the end are primitive recursive.

Use the following class $W_0$.

* A letter is a positive numeral, a neutral, or $R\,v=\lambda z.z\,v$ with v a **guarded** word.
* A guarded word G contains at least one neutral or right-application letter at the top level. The definition is inductive on finite syntax. Thus following nested right applications must eventually expose a neutral somewhere.
* The other words are the identity and positive numerals. Composing positive numerals multiplies their indices. Applying a numeral to a word repeats the word, preserving the three classes.

Call a nonempty composition of neutral letters **inert**. On any already normalized argument its result is neutral. Every word of $W_0$ sends inert words to inert words. Numerals repeat, neutrals append a normalized operand, and a right application simply runs the inert composition on its stored payload. Consequently we can normalize a stored word on a fresh variable once its payloads have been normalized. Do this bottom up. For a bare letter keep its actual syntax, and for a composition put the computed body under its binder. This readout is primitive recursive even at variable nesting depth. A traversal in postorder suffices, with each node doing counted operations on data already read.

**Key lemma.** Applying G to G produces an inert word. Read the operator from the start. Any initial numeral letters only repeat the argument, preserving its maximum nesting depth. At the first other letter there are two possibilities.

1. A neutral makes the result inert immediately.
2. A right application with payload V calls the current guarded word on V. The sum of the two maximum nesting depths strictly decreases, since V lies one level inside the operator.

After that one call returns, the entire remaining suffix acts on inert data. This proves both the claim and a primitive recursive evaluation algorithm. Save the suffix and descend along **one** chain, bounded by the initial depth sum. Unwind the saved suffixes using only inert operations. Branching into multiple arbitrary recursive calls would invalidate this argument.

On an identity or numeral input the first right application instead returns its guarded payload or a repetition of it. One further right application suffices for the lemma. Thus G maps all of $W_0$ into G. In particular every step in the example constructs another guarded word. This explains how the distinction between $R$ applied to a fresh variable and $R$ applied to a numeral can separate two growth regimes. The latter is exactly the dangerous operation in P and Q.

### Allow a fixed number of other layers

For $d>0$ allow also letters $K\,v=\lambda z.v$ or $R\,v$ with $v\in W_{d-1}$. These classes are nested. The application rule is

$$
 W_a\,W_b\ \subseteq\ W_{\max(0,a-1,b)}.
$$

At maximum depth d first run a depth-d word on lower inputs. Each letter preserves the lower class, so a right application uses only a call at a lower maximum. A fresh variable gives readout at d. For a depth-d argument a right letter now makes a call with a lower operand, just proved. For each fixed d these are counted loops using previously defined operations. This is the [asymmetric word induction](15-words.md) with a stronger base.

The checker follows the unique occurrence of a bound variable when presenting a lambda as a composition. Passing the intermediate result on the left adds a right letter. An unused binder adds a constant. For a counted loop it checks the first image then searches for an invariant among that class and a finite collection of wider classes. The loop executes the same certified operation for the actual positive count. A failed search is inconclusive. To bound an unseeded operator it can use a fresh rigid argument. If $T\,z$ normalizes for fresh z, T normalizes and its normal form has at most one more node than that of $T\,z$. A neutral head loses the extra operand and a lambda head merely renames its parameter. Squaring a node bound with two extra units covers the full BLC length.

## The final 22 primitive recursive bounds

These labels in [the checker](../size652.py) match **whole** reduced programs. Use $M=C_n$, $n\ge3$, $K\,x\,y=x$, $R\,x\,y=y\,x$, and write q for a fresh variable. Each argument below gives a construction by counted operations on finite data. The [ledger](../results/size652/exceptions.csv) includes the exact lambda terms.

### Three maps

Start $X_0=q$. The three updates on y are

$$
 y\,(X_i(R\,y)),\qquad X_i(R\,y)\,y,\qquad X_i(R\,(y\,y)).
$$

On guarded y each of these is guarded by the lemma. Expand the n levels of the one-argument definition as a first-order expression using substitution, then run it on a fresh y under the binder. Expansion is primitive recursive and all operations in the resulting expression are on $W_0$.

### Four resets and three appends

* $T x=x(Kx)$ satisfies $T(Ru)=Ru$. For $Sx=R(Tx)$ start from q or M. The first T is a neutral or $K M$, respectively. Subsequently each step only puts one R around the previous term. The unused outer parameter in the q case adds one binder.
* $S x y z=x\,z\,x$ stabilizes from q after two steps at $\lambda y z.q\,(S q)\,q$ as in [9](09-orbits.md).
* $S x=K^2(M(x x))$ from q first gives $K^2 V$ with $V=M(q q)$ normalizable. On $K^j V$, $j\ge2$, self-application strips one binder. M on the surviving constant returns it by β, so each step adds one binder.
* From M the updates $X' y=X\,y\,(K y)$ and $X' y=X\,y\,(K X)$ first give a neutral body on fresh y. Later steps only append a normalized operand to that body.
* From q the update $X'=M(\lambda b.X(K b)b)$ preserves maps taking any normal form to a neutral. Expand calls to the old map and the n repetitions as first-order expressions. Evaluation uses only constant wrapping and neutral append. This remains primitive recursive with the two nested expansion loops.

### Two layer counters and seven reversals

Let $U=\lambda a b c.a$. The two layer cases use $M\,U\,M\,M=K^{[2n-1]}M$. A further argument peels a layer and an outer M fixes the constant.

For the reversals set $Z_j=R^{[j]}Z$. Then $Z_n B=B Z_{n-1}$. For Z equal to M, $K M$ or $C_0$ and $B=M$, the result is an appender of n copies of $Z_{n-2}$ under a fresh binder. One further outer M multiplies that count by n. For $Z=M$ and $B=K M$ or $C_0$ the answers are M or identity. This covers five rows. For the sixth, $S x=R(K x)$ from M followed by M returns $K(S^{[n-1]}M)$. For the seventh, $x\mapsto x(K(R x))$ from M gives $K(R M)$, then $R M$, then adds a reversal at every step.

### Three lists

Write $P x=x(R x)$. The [list arithmetic](06-families.md) computes iterates from M, and from $K M$ after its first step drops the wrapper. An extra outer M either exponentiates a numeral or concatenates a list n times.

The last step is $S x=x(x(R x))$. On $C_a$ this yields a list of $a^2$ copies of $C_a$. For such a list X of length $k\ge2$, $X(R X)$ gives $C_a\,X$ followed by $k-1$ numeral operands. The initial result repeats the list a times, the next operand supplies a numerical head, and all remaining applications are numerical. So $X(X(R X))$ again gives a numeral. This two-step cycle requires only arithmetic and counted folds. Moving the parentheses to $(x x)(R x)$ gives the super-primitive-recursive program L.

## Reproduce

~~~sh
python3 -B size652.py
python3 -B exchange653.py
python3 -B positive654.py --atlas
python3 -B witnesses655.py
python3 -B -m unittest test_size652 test_exchange653 test_positive654 test_witnesses655
~~~

The [counts](../results/size652/coverage.csv), [methods](../results/size652/methods.csv), [archived leaders](../results/size652/leaders.csv), [exception proofs](../results/size652/exceptions.csv) and [next queue](../results/size652/frontier.csv) are deterministic. This is a computer-assisted mathematical argument. It reuses the archived finite-domain and exact-law proofs. The code checks coverage, proof choices and finite side conditions. The unbounded inductions are handwritten. No claim of Lean verification is made.
