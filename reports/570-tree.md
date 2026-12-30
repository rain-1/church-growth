# 570. A 77-bit tree with a universal vertex and a divergent root

[Fold, compiler and finite checks](../tree570.py) · [A 75-bit version with the same vertex and a different root](573-vertex.md) · [The 90-bit enumerator](552-fold.md) · [What external parentheses can do](564-synthesis.md)

Consider one small change to the [90-bit fold](552-fold.md). Make it return its two recursive results **applied directly to each other**. It builds a perfect binary application tree from one Church numeral.

~~~text
I = λx.x
S = λf g z.f z (g z)
K = λa b.a
U = λn.n (λg x.g (x S K) (g (λa.a x))) I n

00010101100000010111001011000000001011110100111010000011001110000110110001010
~~~

Charge the 77 bits of U. Supply $C_n=λf x.f^{[n]}x$ for free. Use β conversion without η. Full normalization refers to normal order. Weak-head computation stops at the first exposed lambda.

**Two theorems about the same tree.**

* Number the vertices as in a binary heap, starting with 1 at the root and giving vertex j children $2j$ and $2j+1$. The value of **vertex n on input n** ranges over every closed lambda term up to β. There is an effective compiler with binary address length linear in the target's SK size. The same n fixes the height, the seed and the observed vertex. No target-dependent parentheses are needed.
* The **root** fully normalizes exactly on inputs zero through three, giving $C_0,I,C_4,I$. Inputs four through seven have no weak head. For $n≥8$ the root has no weak head when $n\equiv1,3\pmod 5$ and exposes arbitrarily many leading lambdas at the other residues.

The first theorem uses an external readout of a specified β expansion. A subtree can disappear before ordinary normal order ever visits it. The second theorem proves U itself cannot be a Church-input enumerator. Internalizing a *readout* remains a real cost.

## Where the universal programs live

Put $D x=λa.a x$, $L x=x S K$. Define

$$
T_0(x)=x,\qquad T_{h+1}(x)=T_h(L x)\,T_h(D x).
$$

By induction on h, iterating the step h times from I, then applying to x, produces this tree. Thus $U C_n=_β T_n(C_n)$. Here we specify the expansion that unrolls the step before evaluating its results. This defines vertices syntactically, with no ambiguity from alternative reductions.

Read a binary word p in time order with zero for L and one for D. Write $V_p(x)$ for the resulting term. If the binary digits of $n≥1$ are 1 followed by p, vertex n is exactly

$$
T_h(V_p(C_n)),\qquad h=n-|p|.
$$

The trick is that **each unit of height costs precisely three erasers in a simple sufficient construction**. Write $E(x)=K x$. For arbitrary P,

$$
T_h(E^{[3h]}P)=_β P.
$$

Follow the left spine. Each of the h zeroes appends S and K. The remaining h arguments are the entire right subtrees at successive ancestors. The $3h$ erasers discard them all. This works even if P or any discarded subtree has no normal form. Equivalently, one can first peel the outer $2h$ erasers and get $E^{[h]}P$ at the leftmost leaf.

As a simpler consequence, at any fixed residual height h every target occurs in **all sufficiently tall** trees. Use a word that resets any seed to I and pushes $E^{[3h]}P$. Add arbitrary digits before the reset until its total length is $n-h$. A whole family of disjoint subtrees at that height gives the same answer.

## Making the numeral equal its own vertex number

Now h itself depends on the code we choose. Here are the open identities from [552](552-fold.md#rediscovering-k). The checker reduces each on a free x.

| Digits | Operation |
|---|---|
| 111010100 | Reset to I |
| 1101100 | $x S$ |
| 1101111011001101110110000 | $x K$ |
| 1110111101100110111011000011101100 | $λa b.x(a b)$ |

Use the last three rows as the expansion W of S, K and application A in prefix SK. Induction on the tree shows $V_{W(b)}(x)=_β x b^*$ for the represented term $b^*$. In particular the application operation accepts the next two pushes and hands x their application.

Let $Q(a)$ be [the SK quotation](../paper/93/address.py) of the string a. It represents the string as a fold over three projections, with a fixed prefix per symbol followed by a fixed end marker. Set

$$
p(a,b)=\mathrm{Reset}\ \Vert\ W(\texttt{AAA}\ \Vert\ a\ \Vert\ Q(a)\ \Vert\ Q(b)\ \Vert\ b).
$$

Here $\Vert$ denotes concatenation. Construct a fixed term R whose two inputs are strings a and b supplied as data. It constructs an iterator over the digits of this expression for $p(a,b)$. Prepend the constant reset and application digits, then traverse a raw, a quoted, b quoted and b raw. The two quoted traversals replace each symbol by the digits for its fixed quotation prefix and finish with the end marker. The program performs two passes with this iterator.

1. From one, use the bit operations $v\mapsto 2v+i$ to obtain $n=[1p(a,b)]_2$.
2. From n, use predecessor for either bit to obtain $h=n-|p(a,b)|$.

R returns $C_{3h}\,K$, ready to act on a further argument. Only now let a be the SK code of R. Choose b by bracket abstraction without η for the target P. Then $V_{p(a,b)}(C_n)$ reduces up to β to R applied to its own code as data, the target code as data and P itself. This is $E^{[3h]}P$, as required. No code ever asks whether P halts.

The [explicit compiler](../tree570.py) has 20,933 fixed SK nodes. The binary length of n is

$$
32\,345\,480 + 1629\,\#A(b)+1520\,\#K(b)+1402\,\#S(b).
$$

Counting the raw and quoted expansions gives these coefficients. The identity via AASKK costs 32,353,180 binary digits.

## What happens at the root

Direct normalization handles zero through three. At four through seven apply the [lazy closure flow analysis](562-front.md#lazy-closure-flow-with-forwarded-addresses) directly to the expanded trees. Keep the syntax and five levels of captured addresses for each argument, forwarding variable operands. Demand the root and propagate all possible operator lambdas through applications until saturation. Any concrete finite return would be included in this set by induction on its derivation. The root set is empty in each case after 989, 1,590, 2,401 and 2,370 queue events respectively. The checker verifies the event counts as well as successful exclusion. A timeout gives no proof.

**The tail from eight onwards.** For this infinite part we only need application trees of height at most six. For $n≥7$, $L^2(C_n)=_β I$. Indeed $(S^{[j]} K)u v$ gives entry j of the sequence starting with $u,v$ and continuing by $a_{i+2}=a_i a_{i+1}$. With $u=S,v=K$ the entries are $S,K,Z,K Z,I,Z,Z,I,I,\ldots$, where $Z=C_0$. Further zeroes follow the cycle

$$
I, Z, K, S, M, I,\qquad M=S S K=_β λa b.a b a.
$$

Set $r=(n-2)\bmod5$. On the left spine the subtree of height d starts with the cycle entry at index $r-d\pmod5$ when $n-d≥2$. The rest of the computation applies that entire subtree to some further arguments.

| r | $n\bmod5$ | Critical subtree | Behaviour with any finite suffix |
|---:|---:|---|---|
| 0 | 2 | $T_6(M)$ | Infinite leading lambdas |
| 1 | 3 | $T_4(K)$ | Growing head computation |
| 2 | 4 | $T_3(M)$ | Infinite leading lambdas |
| 3 | 0 | $T_5(S)$ | Infinite leading lambdas |
| 4 | 1 | $T_5(M)$ | Head loop |

**Three infinite streams.** The checker verifies that each of $T_6(M),T_3(M),T_5(S)$ reduces by the saturated S, K, D rules, leaving partial calls unexpanded, to

$$
S(K M)(K(K M)).
$$

On any input this gives $M(K M)$, which reduces to $λy.M(K M)$. This is an endless source of unused lambdas. Even without any input the original S call exposes a lambda whose body is convertible to the same stream. A finite normal form would have to possess arbitrarily many leading lambdas by confluence.

**One loop.** Write $J=λx.x(K x)x$, $V=D^3J$, $F=λx.x J (K x)$. Cutting $T_5(M)$ into subtrees gives

$$
T_5(M)=_β I\,\big((D Z\,(Q\,(F V)))\,W\big),\qquad Q\,r\,Z=_β r\,Z.
$$

Here W is the right child of the right child, untouched. The checker verifies the left child I, the $D Z$ child at path 100, Q at 1010 on a free r and Z, and F,V at 10110 and 10111. Thus the computation reaches $F V\,Z\,W$. Put $X=D^2 J$. Then

$$
F V=V J(K V)=_β J X(K V),\qquad
J X=X(K X)X=_β X X=_β J J.
$$

Finally $J J$ head-reduces to $J(K J)J$, then to $K J(K(K J))(K J)J$, back to $J(K J)J$. No suffix gets a turn.

**A strictly growing family.** The most interesting trap uses

~~~text
A x = x M x             B x = x (D S) (x S)
G   = S S               H   = B S
L₀  = S (D S) B
~~~

The left two grandchildren of $T_4(K)$ give A and B, and the right child gives I, by finite normalization. Now

$$
A B I=B M B I=M (D S)(M S)B I=_β S S S(D S)B I=_β H L_0 I.
$$

Write $X_j=G^{[j]}L_0$. For every j, $H X_j I$ head-reduces to $H X_{j+1} I$ with additional arguments. The helper rules are

$$
G x y z \to^* y z (x y z),\qquad
H x \to^* x S (G x),\qquad L_0 S\to^* S S H.
$$

Fix $Y=X_{j+1}$. Thus $H X_j I$ goes to $X_j S Y I$. For $i>0$ the expression $X_i S Y I$ reduces to $Y I (X_{i-1} S Y I)$. At zero, $X_0 S Y I$ reduces to $Y I (H Y I)$. In both cases $Y I q$ puts q in control with one extra argument because $Y=G X_j$. This completes the induction. Every round executes genuine head steps and preserves the existing suffix. There is no weak-head return.

Strictly, the initial decomposition replaces some subtrees by β-convertible representatives. Head standardization and confluence transfer the failure of weak-head normalization back to the original program, since any exposed lambda would persist in a common reduct.

## Replay

~~~sh
python3 -B tree570.py
python3 -B -c 'import tree570, hashlib; print(hashlib.sha256(tree570.address("AASKK").encode()).hexdigest())'
~~~

The SHA-256 of the ASCII digits without a newline is `8c195cab2cfbcc2ee0c2153496b8a639310417e1f65c7fc1274d4d6052d015c4`. The finite checks cover the source, small expansions, local cuts, SK reductions, open instructions and eraser arithmetic. The self-reference and infinite arguments are mathematical proofs. The check never expands the enormous Church input or claims a Lean certificate.
