# 593. Which copies of an operator matter?

The first seven entries of the [35-bit comparison queue](../results/round488/open.csv) never score. All seven **diverge at weak head on every positive input**. In two cases the key repeated demand is the same transformation raised to a changing power. Its exact exponent can be forgotten. At 36 and 37 bits, tracking just the parity of a different transformation yields three distinct fast-growing record laws, each shared by two programs.

Supply $M=C_n=\lambda f x.f^{[n]}x$ to a closed source, starting at zero. Brackets mean iteration. Use full normal-order β reduction without η. Only a literal $C_j$ up to renaming earns j. Keep the highest score so far, starting at $-1$. Write $I x=x$, $D x=x x$ and $K x y=x$.

## Seven calls of the form F F

All seven sources are $\lambda m.D F$ with the body of $F$ using the input m, written M below. Let A stand for $F F$ and B for $F G_k$, where $G_k=C_k F$ and $k>0$. The last column identifies the next **forced** call, possibly under other operations.

| 35-bit rank | $F a$ | At zero | Demand from A for $n>0$ |
|---:|---|---|---|
| 3873843 | $a(a M I a)$ | diverges | A |
| 3873848 | $a(a I M a)$ | I | B |
| 3875528 | $a M a D$ | diverges | A |
| 3876138 | $a(a M a)I$ | diverges | A |
| 3876242 | $a M a a I$ | diverges | A |
| 3876465 | $a(a I a)M$ | I | B |
| 3877135 | $a M D a$ | diverges | A |

At positive input write E for any positive numeral, with independent indices at each occurrence. Then $E I\to^* I$, $C_a C_b\to^* C_{b^a}$ for $a,b>0$, and $C_j G_k\to^*G_{jk}$. Applying D any positive number of times to E produces another E. Applied any positive number of times to F it **requires** the inner $F F$ since $D x=x x$ forces x.

For ranks 3873843 and 3876138 the subexpression $F M$ reduces to E and I respectively. Thus $F M I F\to^* F$ in the first case and $F M F\to^*F$ in the second. Both return to A, the second with a trailing I. For 3876242, $F M\to^*I$, giving $F F I$ again. For 3875528, $F M\to^*E D$ and $F F\to F M F D\to^* (E D) F D$. For 3877135, $F M\to^*E$, so $F F\to F M D F\to^* E D F$. These last two require A through a positive power of D.

### A perpetually renewed demand

For 3873848, $F I\to^* I$, whence $F F\to^*F(M F)$ and $G_k I\to^*I$. Consequently

$$
F G_k\to G_k(G_k I M G_k)\to^* F^{[k]}G_{nk}.
$$

For 3876465, $F I\to^*M$ and $F C_t\to^* C_{a(t)}$ with $a(t)=n^{t^t}$ for positive t. Thus $G_k I$ gives $C_{q_k}$ where $q_1=n$ and $q_{k+1}=a(q_k)$. Here $F F\to^* F(M F) M$ and

$$
F G_k\to G_k(G_k I G_k)M\to^* F^{[k]}G_{kq_k} M .
$$

Both right sides require another B because every F starts by calling its argument. At $n=2$ the first replacement index in the second example is $2q_2=32$. There is no need to evaluate the next index.

Why does this imply weak-head divergence? If a term has a finite weak-head reduction, count the deterministic head contractions until it exposes its first lambda or variable head. The [head-step lemma](115-spine.md) says any β reduction cannot increase that count and an actual head contraction strictly decreases it. Each A or B calculation starts with such a contraction. Any trailing arguments and every enclosing strict call require at least the head work of the marked call. A finite starting cost would therefore yield a strictly descending sequence of natural numbers.

At zero use $C_0 x\to I$ directly. In the two B cases $F I$ becomes I and $C_0$ respectively, giving I for both full results. In the other five cases, in table order, A reduces to $F F$, $D D$, $F F I$, $F F I$ and $F F$ respectively. Each path includes a head contraction, and $D D$ loops. The seven running records are identically $-1$.

## The automatic test

[The checker](../self593.py) accepts F with its argument at the syntactic head. It interprets its body once for each of I, the numeral class of the input, D, $H=E D$, $G=E F$ and F. It distinguishes values from required calls A, B and $D D$. Each value means reduction to a representative, each required call means that finite weak-head work bounds the work of some instance of that call.

* The usual multiplication and exponentiation rules close E applied to E, H and G. At zero the input is a separate constant function returning I.
* $H X$ iterates D positively. On E and I this preserves their class. On F, G or D it demands their self-application. $G G$ requires B since $G_i G_j$ reduces to $F^{[i]} G_j$. An obligatory call remains obligatory as an operator, or under I, F, D, G or H applied to it. An unknown argument is permitted under $C_0$.
* For $G X$ the table may also use the first computed class of $F X$. A forced call persists. A class preserved under another F works at every positive exponent by induction. Entries are used only after their one-step derivation. Calls $F F$ and $F G$ can always remain as explicit obligations.
* The final test requires a return from A to A or $D D$, or a transition to B with a return from B to one of the three obligations. The one head unfolding per edge supplies strict descent. The same divergence transfers through extra operands or a positive power of D. If a positive numeral is applied to a weak-head diverger X, the result $\lambda z.X^{[n]}z$ diverges under full normalization.

The older [capture prover](522-capture.md) also excludes all seven on a tail. This calculation obtains the exact domains down to zero. On the 36–37-bit survivors the following two tests give eight further comparisons where that prover abstains.

## One extra slot prevents every hit

Rank **36.7493375** is $\lambda m.m D (\lambda a b c.a(a c))$. In general use the seed

$$
A(s,j)=\lambda x_1\ldots x_s.x_j(x_j x_s),\qquad 1\le j\le s-2 .
$$

For $j>1$, D discards the unused first slot and gives $A(s-1,j-1)$. At $j=1$ the first slot is live. Substitution gives $\lambda x_2\ldots x_s.A(A x_s)$ where $A=A(s,1)$. Expanding the outer A introduces $y_2,\ldots,y_s$ and leaves $(A x_s)((A x_s)y_s)$. The second slot of A discards that operand, leaving another $s-2$ lambdas and the body $x_s(x_s z_s)$. In total

$$
D A(s,1)\to^* A(3s-4,s-1).
$$

The distance $d=s-j$ stays fixed during discards and changes to $2d-1$ when the first slot is live. It stays at least two. Every iterate normalizes with at least three binders, so the record stays at $-1$.

## Seven programs controlled by a swap

Write $S a b c=a c b$. Here are the other transfers, giving the body after the input M is supplied. Every row normalizes everywhere. A dash means a nonnumerical normal form.

| Rank | Body | Zero | Positive even n | Odd n |
|---|---|---|---|---|
| 36.9606351 | $M S(K M)M$ | 0 | $n$ | — |
| 37.11588780 | $M(M(M S M))$ | — | $(n^n)^n$ | — |
| 37.11882656 | $M(M S(M M))$ | — | $(n^n)^n$ | — |
| 37.12043808 | $M(M(M S) M)$ | — | $n^n$ | — |
| 37.12056422 | $M(M M S M)$ | — | $n^n$ | — |
| 37.13069204 | $M M(M S M)$ | 0 | $n^{n^n}$ | — |
| 37.17334519 | $M(M S M)M$ | 0 | $n^{n^n}$ | — |

Indeed $S(S X)\to^*\lambda b c.X b c$ reduces to X whenever X has two leading binders. This includes $K M$ and the numerals. No η is used. A positive numerical expression combining M by application always has the parity of n, since $b^a$ has the parity of b for positive a. A nested power of S multiplies iteration counts. In particular $M(M S)M$ swaps $n^2$ times. At even inputs, removing these swaps and evaluating the numerical applications gives the displayed answers.

At odd inputs swapping $C_t$ once produces $R_t=\lambda x y.y^{[t]}x$. Each positive iterate on a variable z or numeral gives a normalizing term $\lambda y.y^{[t]}(\cdots)$ with one leading binder. A positive power as a function has an extra initial binder z but the head under both binders is **y**, so this too misses. This covers the nested powers of $R_t$ in the table. The first row instead gives $S(K M)M\to^*\lambda y.M M$, a miss. Direct reduction at zero gives $C_0$ or I as indicated.

At every cutoff $N\ge2$ these records are exactly the even formula evaluated at $2\lfloor N/2\rfloor$. The last pair strictly beats the first pair of 37-bit programs from cutoff four onward, despite tying at two. All formulas have elementary bounds, well below [D's unrestricted score](283-minimum.md).

## Replay and scope

Run `python3 -m unittest test_self593` or `python3 self593.py` at the repository root. The script recognizes the syntax, rechecks ranks, prints the automatic conclusions and compares with the default capture prover. It also checks the two identities at zero and the eight total transfers by ordinary β reduction at inputs 0, 1 and 2. The proofs above cover arbitrary inputs. These are mathematical arguments and finite checks, without Lean verification. No whole-budget conclusion follows from these fifteen rows alone.
