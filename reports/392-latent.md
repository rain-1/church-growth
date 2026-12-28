# 392. Five programs that build Church two at run time

What if the large numeral is hiding in a program **without a literal two**? We screened part of the Lambweh 49-bit frontier. On five specific leads the same small numeral appears during evaluation. Four of them have the following handwritten results.

| Case | Weak head | Full normal form | Detections |
|---|---|---|---:|
| A | open here | open here | 158 |
| B | lambda | none | 96 |
| C | diverges | none | 9 |
| D | lambda | none | 144 |
| E | lambda | **150,994,954 bits** | 120 |

The detections count events in a finite probe. The mathematical arguments below establish the verdicts independently. E has over fifty million initial binders and a variable referring back across more than sixteen million scopes. Its output is nevertheless far below the [49-bit reference](385-melo.md). A is an explicit remaining lead. We have no upper bound for all 49-bit programs.

## Sources and conventions

Use full β-normalization without η. Measure unshared BLC syntax, with two bits for application or lambda and $i+1$ for positive index i. Weak head evaluation contracts the left spine, stopping at an exposed lambda or variable head. Write $I=\lambda z.z$, $K=\lambda a b.a$, $Z=\lambda a b.b$, $C_n=\lambda f x.f^{[n]}x$, $M=C_2$ and $\Delta=\lambda u.u u$. Superscripts in brackets denote iteration. Application associates left.

~~~text
A  (λu.u u u) (λa b.a b (a (λc.a (λd.c)) b))
B  Δ (λa b.a (a I a) (λc.b (b c)))
C  Δ (λx.x Z x (λf.x (λg.f (f g))))
D  Δ (λx.x (λa.x (λb.x I (a (a b)))))
E  Δ (λx.x (x (x (λf y.f (f (x (λz.y)))))))
~~~

In each case expand abbreviations before encoding. The literals, in order, are

~~~text
0100010110101000000101110100101110000111100011010
0100011010000001011100101110001011000011100111010
0100011010000101011000001010000111000011100111010
0100011010000110000111000010111100010011100111010
0100011010000110011001100000011100111001111000110
~~~

We use the [head-length lemma](115-spine.md) repeatedly. If weak head evaluation finishes in h steps, one β-contraction anywhere cannot increase h. Prove this by induction on h. For an internal contraction, take the head step first and contract the zero or more residual copies of that internal contraction. The induction hypothesis applies to each residual since the head step lowered h. At zero the weak head form persists. A path beginning with an actual head contraction therefore strictly lowers any finite h even if it then simplifies arguments. We count open terms too. An infinite descent from the body under a binder rules out full normalization even if the outer lambda itself was immediate.

## E. A Church two turns into a stack of constant functions

Generalize the last source. Use $r\ge3$ and

$$
 U_x=\lambda f y.f(f(x(K y))),\qquad
 W x=x^{[r]}U_x,\qquad E_r=\Delta W.
$$

Here $K y$ abbreviates the source subterm $\lambda z.y$. The source costs $37+4r$ bits. Set $t=2^{r2^r}-1$. The exact normal-form bit length is

$$
 \boxed{(2r+3)t+25-2r.}
$$

The first trick is that $W(K y)\to^*y$ regardless of the initial $U_{K y}$. Thus $U_W\to^* M$ and $E_r\to^*W^{[r]}M$. Define $V=\lambda f y.f(f(K y))$. For every positive numeral N, $N(K y)$ reduces to $K y$. Hence $U_M\to^* V$ and

$$
 W M\to^* P=\lambda x.V^{[2^r]} x .
$$

Indeed each M doubles the count. Now $V(K y)\to^*K y$ as well, so $U_P\to^*V$ and $W P\to^*V^{[r2^r]}V$.

Put $B_i=\lambda x.K^{[i]}x$. Its normal form has $i+1$ binders and a reference to the outermost one. Since V fixes constant functions, $V V\to^*B_1$ up to reduction of the constant constructors. Also $V B_i\to^*B_{2i+1}$, since the argument gets one extra K and then i twice. Thus the second W returns $B_t$ up to β. There is no need to expand the t binders to use this result.

The third W gives $K^{[rt]} U_{B_t}$. Inside, $B_t(K y)$ is $K^{[t+1]}y$. Each further W peels exactly one of the external K's because its input discards its first argument. In $x^{[r]}U_x$ it is the outermost x that discards the whole inner expression. Hence with $d=rt-(r-3)>0$, the literal answer is

$$
 \lambda z_1\ldots z_d.\lambda f y.f(f(\lambda v_1\ldots v_{t+1}.y)).
$$

The two f references cost six bits together. The y index is $t+2$ and costs $t+3$ bits. Two applications cost four. The $d+2+t+1$ binders cost twice that count. This gives the formula. At $r=3$ we have $t=16,777,215$ and $d=50,331,645$. Even the first paired call in [Melo's computation](386-melo.md) already gives a numeral of index $2\uparrow\uparrow6>150,994,954$, with the subsequent calls increasing it. The smaller $r=2$ member of our family stops after $B_{255}$ and costs 769 output bits.

## B. A growing composition count prevents normalization

Let H denote the operand of $\Delta$ in B. It implements

$$
 H x y=x(x I x)(\lambda z.y(y z)).
$$

We have $H I\to^*M$, and for $n\ge1$,

$$
 H C_n\to^*C_{2 n^n}.
$$

Indeed $C_n I C_n$ reduces to $C_n$, so $C_n C_n$ iterates the supplied double application $n^n$ times. Let $a_j$ be the index of $H^{[j]}I$ for $j\ge1$. Thus $a_1=2$ and $a_{j+1}=2 a_j^{a_j}$.

Let $L_1=H$, $L_j=\lambda x.H^{[j]}x$ for $j>1$. For any argument y, starting with a head contraction gives

$$
 H L_j y\to^*H^{[j]} L_{j a_j}\ (\lambda z.y(y z)).
$$

To see this, reduce $L_j I$ to $C_{a_j}$ and then $C_{a_j} L_j$ to the indicated composition of H. The outer $L_j$ supplies j copies of H around it.

Now every $H x y$ brings x to the head with two arguments. Strip $j-1$ outer copies this way, keeping all trailing arguments. We reach another $H L_{j a_j}$ with at least one argument. This contradicts finite head length, starting with $j=1$. The source itself opens to $H H$ and stops at a lambda in weak head. Its body contains the infinite head computation just proved, with y the bound variable.

## C. A word of operators keeps one occurrence alive

Let W be the operand in C, and write $f\circ g=\lambda u.f(g u)$. Its rule is

$$
 W x\to x Z x (x\circ M).
$$

The seed steps are $W Z\to^*I$, $W I\to^*M$, $W C_n\to^* C_{2n}$ for positive n. For the last, $C_n Z C_n\to^* I$ and $C_n\circ M$ represents $2n$. Meanwhile M sends Z to Z, I to I and $C_n$ to $C_{n^2}$.

Use words of W and M as compositions, written with the outermost letter first. A word is positive here when it contains W. Consequently a positive word p sends Z to I or to a positive numeral. In either case

$$
 W p\to^* p^{[a]}(p\circ M)
$$

for some $a\ge1$, taking $a=1$ for I. Products of words below can be written as a single abstraction over the expanded composition.

**First claim.** For positive words f and p, $f p z$ diverges at weak head with arbitrary z and any suffix. Suppose there is a counterexample of least head length. For $f=W$ the displayed reduction gives another such pair, replacing f by a copies of p composed together and p by $p\circ M$. If f has a longer spelling, consider its rightmost W. Strip every letter to its left while preserving at least one waiting argument. This is possible because $M u v\to^*u(u v)$ and $W u v$ exposes u with several arguments. The rightmost W now receives $M^{[i]}p$ for some $i\ge0$, reducible to the positive word of $2^i$ copies of p. There is still an argument waiting. In both cases head length strictly decreased. When a word is an abstraction over a composition, unwrapping it on its input is itself a head step.

**Second claim.** $W p$ alone diverges whenever p begins with W. Its expansion has the form $W(v(p\circ M))$ after exposing the first letter of the repeated word. Here v denotes the remaining letters, possibly empty. If v contains W, the next head step forces $v(p\circ M)$ with Z waiting, covered by the first claim. Otherwise v contains only M's, so the argument reduces to a composition of copies of $p\circ M$, still beginning with W. Again there is a strict head-length descent. Take $p=W$ to obtain genuine weak-head divergence of C.

## D. Two operators of the same kind cannot be applied

Write W for the operand of D, with auxiliary terms

$$
 W x=x(B_x),\qquad B_x a=x(F_x a),\qquad
 F_x a=\lambda b.x I (a(a b)).
$$

Use two syntactic classes.

* Class zero consists of I and the positive Church numerals.
* Class one contains W, each $B_f$ with f in class one, and any nonempty composition of terms of either class with at least one factor of class one. A composition is written explicitly as $\lambda z.f_1(\ldots(f_j z)\ldots)$.

Every member of either class maps class zero to class zero by β-reduction. For W, $W I\to^* M$ and $W C_n\to^* C_{(2n)^n}$, since $B_{C_n}$ reduces to $C_{2n}$. For $B_f$ the term $F_f a$ at a class-zero argument is a composition of class-zero terms. Its value is in class zero by multiplication of positive iteration counts, with I acting as identity. Then apply the induction hypothesis for f. The composition case follows factor by factor.

**Forcing lemma.** Given a term p and $k\ge1$ waiting arguments after p, applying a class-zero term to p exposes p at the head with at least k arguments. A class-one term exposes it with at least $k+1$. We allow β reductions alongside the forced steps as in the head-length lemma.

For I and numerals this is immediate. W contributes the new argument $B_p$. Composition adds the guarantees of its factors. For $B_f p$ first expose $F_f p$ by applying the guarantee of f. At least $k+1$ arguments are available. Call the first one u. The result is headed by $f I$ on $p(p u)$ with at least k more arguments. Reduce $f I$ to class zero and use the first guarantee. Exposing $p(p u)$ with k arguments gives p at least $k+1$.

**Collision lemma.** For f and g of class one, $f g$ with at least one further argument cannot reach weak head. Take a counterexample of least head length.

* For $f=W$ the next pair is $g B_g$.
* For $f=B_h$ it is $h(F_h g)$. Reduce $h I$ within $F_h g$ to class zero. This argument is now the composition of that term with g twice, hence class one.
* For a composition, unwrap it. Strip the factors outside its rightmost class-one factor by the forcing lemma. The remaining factors to its right are class zero. Applied to g, each reduces to a class-one composition, since $C_n g$ gives n copies of g in composition and I leaves it unchanged.

Every branch starts with a head contraction, retains at least one trailing argument and returns a smaller counterexample. This proves the lemma. The source $\Delta W$ therefore has no full normal form. It does reach weak head, since $W W\to^*W(F_W B_{B_W})$ after passing through $B_W B_{B_W}$, and $F_W a\to^*\lambda b.M(a(a b))$. The final W exposes this abstraction on one argument, leaving an application of M to one operand and hence a lambda. Applying the collision lemma to $W W$ with a fresh variable rules out a full normal form under the binder. Substituting a fresh variable in a hypothetical normal body could create no redex.

## A. A remaining test

With $H a b=a b(a R_a b)$ and $R_a c=a(K c)$, we have $R_H\to^*M$. The equation $H(K c)y\to^*c(c y)$ accounts for this. A starts at $H H H$. There is already some structure in its opening. Write $L_j=\lambda z.H^{[j]}z$ and $J=H M$. Since $R_M$ reduces to K, $J x$ reduces to $x(x(K(K x)))$. Now $H(K(K x))$ reduces to $K x$ and $H(K x)$ reduces to the composition of x with itself. Thus $J H\to^*L_2$ and $J L_2\to^*H^{[2]}L_4$. Consequently

$$
 H H H\to^*H H L_2\to^*H L_2(J L_2)
 \to^*(H^{[4]}L_4)\,(L_2 R_{L_2}(J L_2)).
$$

This is not yet a loop. The simple word proof in C relied on keeping at least one waiting argument. Here $K c$ can consume one argument without returning it, and that hypothesis needs separate control.

## Reproduction and limits

The first screen used a local Lambweh snapshot of 2,592 rows (source/remaining49.csv, SHA-256 `968a438d6f901773ad2f9b07345c9b168eec940795a2bce4309f286a19893b02`). It selected the 1,822 application-rooted inputs without a literal M subtree. Five showed a positive detection. To make the experiment independently reproducible, we ran the same [scanner](../latent49.cpp) on **all 27,085 rows** of [the published earlier census](https://github.com/rain-1/lambweh/blob/c3cc36a/results/sweep/remaining49.csv.gz). Of 17,039 eligible sources, [32 produced a hit](../results/latent49.txt), including all five here with identical counts. The extra 27 are leads from the earlier snapshot. Some already have later classifications.

On each eligible source we run up to 4,096 steps of a closure machine that also descends under binders. At every lambda we test the closure in isolation for up to 256 transitions, looking for two binders and exactly $f(f x)$ with fresh rigid heads. A repeated encounter counts again. A missed probe establishes nothing about the program.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic latent49.cpp -o /tmp/latent49
gzip -dc ../lambweh/results/sweep/remaining49.csv.gz | /tmp/latent49 > /tmp/latent49.txt
diff -u results/latent49.txt /tmp/latent49.txt
python3 -BO latent49.py --sweep /tmp/latent49.txt
~~~

[The checker](../latent49.py) also runs without an input file. It checks all five source spellings, the emergence of M, several finite arithmetic and composition instances, and direct normalization of the two smaller members of E. The general size and divergence proofs are handwritten.
