# 377. One extra level pays for every repetition

> **Update.** [378](378-cross.md) resolves the 86-bit comparison by delaying the padding. The current comparator and tables include that result. Section 6 below records the earlier frontier.

**Both 83-bit programs beat the 84-bit challenger.** We can order a whole family this way. For either fixed copy count $c=2$ or $c=3$, for positive heights and bases from 2 through $2^{128}$, **sort by height first and base second**. This compares the actual Church indices and therefore the unshared normal-form lengths.

It was easy to pay for a single ternary step with a little extra space. The difficulty was paying for **all future steps**, since a positive move inserts new links that did not exist when we set up the simulation. The solution is to attach a short block of zeros to every argument. Whenever an ancestor is copied, that block produces a fresh block for the next link and supplies all the zeros that the current link needs. It can do this any number of times.

[Lean proof of the trade](../Church/Trade.lean) · [Lean proof of the gap](../Church/TradeGap.lean) · [Automatic comparator](../hydra_trade.py) · [Census](../results/short-hydras-source.csv)

## The contest

Let $C_n=\lambda f x.f^{[n]}x$. Use full β-normalization without η and count $5a+6$ bits for the unshared answer $C_a$. Application associates left. The following definitions refer to a single copy count c and base n at a time.

$$
\begin{aligned}
 H_c\,g\,a\,b\,y &= y\,\underbrace{g\,\ldots\,g}_{c}\,a\,b\,y,\\
 M &= C_n,\qquad X_0=M,\qquad X_{j+1}=H_c X_j,\\
 A_c(h,n)&=\operatorname{index}(X_h\,M\,M\,M).
\end{aligned}
$$

This abbreviates $A_{3,c}(h,n)$ in [376](376-short.md). Set $H=H_2$ in these three programs.

~~~text
83   (λm.m m H m m m m) C₂
83   (λm.m (m H) m m m m) C₂
84   (λm.m H m m m m) C₃
~~~

The first two use $2^2$ and $2\cdot2$ iterations respectively, so they both give $A_2(4,2)$. The last gives $A_2(3,3)$. [The source literals](../Church/Flat.lean#L273-L352) were checked in [375](375-flat.md). The new [twins theorem](../Church/Trade.lean#L222-L228) ties these very terms to terminating β-reductions and a strict inequality.

There is a quantitative result too. If the **84-bit program’s answer** occupies N bits, then the answer of each **83-bit program** has at least

$$
 \boxed{5\cdot 2^{\,2^{\,G^{[2^{4092}-4]}(N)}}+6\ \text{bits}.}
$$

Here $G(x)=U^{[x]}(x)$ and U is the third diagonal from 375. Using $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and the limit branches of [174](174-third.md), $U=F_{\omega^{\omega^\omega}}$, hence $G=F_{\omega^{\omega^\omega}+1}$. Lean uses the explicit iteration definitions. The identification with the ordinal notation is mathematical commentary. These are inequalities. The 83-bit program need never construct a literal representation of the 84-bit answer as an intermediate term.

## 1. The raw machine and its comparison rule

Write $P_r(V)=M^{[r]}V$ for r nested applications, with $P_0(V)=V$. The raw machine of [342](342-projection.md) and [355](355-lean.md) acts on applications of labels $X_j$. It saves a lone outer M application, stops at M and uses

$$
 M A B\to A^{[n]}B,\qquad
 X_{j+1} A B Y\to Y\,\underbrace{X_j\cdots X_j}_{c}\,A\,B\,Y.
$$

A run with k saves yields $P_k(M)$ and therefore $C_{n^{n^k}}$. The count k records pending numeral applications. For example $P_1(M)=C_2 C_2=C_4$ at base two.

Write $V\succeq V'$ for the fixed-base projection relation [Basic](../Church/Fan.lean#L10-L22). We may make either displayed move, lower a label, delete an operator by $A B\succeq B$, and compose or use these rules in any application context. Consequently every raw term projects to M. Given a completed run on V, [Run.basicProjection](../Church/Transport.lean#L98-L99) gives a completed run on $V'$ with at most as many saves. In particular we may use the Church clock

$$
 (P_r(A)) B\succeq A^{[n^r]}B.
$$

Given k identical copies of A acting on B, keep one intact, trim i inner copies and o outer copies to zeros, and discard the rest. In [split](../Church/Trade.lean#L21-L26) this is

$$
 A^{[k]}B\succeq P_o(A\,P_i(B))\qquad (i+1+o\le k).
$$

All projections below run at base n. We use a terminating run at a different base m to choose which projections to make.

## 2. A translation that restores its own padding

Choose nonnegative integers p and q. Encode a base-m tree as a base-n tree using

$$
 E(M)=P_q(M),\qquad E(X_{j+1})=X_{j+1},\qquad
 E(F A)=E(F)\,B(A),\qquad B(A)=P_p(E(A)).
$$

On the left of E the zero atom denotes the numeral m. On the right every zero denotes n. To read the application as a tree, form $F A$ by putting F last among the children of A’s root. B puts p zero children immediately before that new child. Put $D=p+n^q$. We require two small inequalities,

$$
 \underbrace{2p+q+1\le n^p}_{\text{restore links}}, \qquad
 \underbrace{(p+1)m\le n^D}_{\text{simulate a repetition}} .
$$

**Simulation lemma.** For any number of copies c, if a term V at base m finishes with k saves, then at base n

$$
 E(V)\succeq P_{q+Dk}(M).
$$

[Lean checks the induction](../Church/Trade.lean#L39-L98) on the base-m run. There is no assumption here that every term at either base normalizes.

**Positive move.** For any Y and j the clock gives

$$
 B(Y) X_j \succeq E(Y)^{[n^p]} X_j
 \succeq P_p(E(Y)\,B(X_j))=B(Y X_j).
$$

To see the second projection, keep p copies on the outside as zeros. On the inside use p copies if $j>0$, or $p+q$ if $j=0$. One full copy of $E(Y)$ sits between them. The cost is at most $2p+q+1$.

The crucial point is that the right side is again **B applied to a term**. Repeat the argument on all c fresh links. In the actual expansion of $X_{j+1} B(A) B(B_0) B(Y)$, the copied occurrence of $B(Y)$ supplies these links. The original occurrence stays intact as the third argument. At the end discard just the extra outer p zeros of the copy. This leaves precisely the translation of the smaller step, with its three old arguments and any later arguments still in place.

**Worked example.** For the 84-bit comparison take $n=2,m=3,p=3,q=0$. Then a copy of $B(Y)$ acts on the next link with eight copies of $E(Y)$ available. In order from innermost to outermost, keep

~~~text
M M M   E(Y)   M M M       discard one
│       │      └─ the next link can do this again
│       └──────── carry the actual copied ancestor
└──────────────── encode the argument of this application
~~~

**Zero move.** First $E(M A)=P_q(M) B(A)\succeq P_D(E(A))$. On a further argument $B(B_0)$ the clock yields $n^D$ copies of $E(A)$. Discard the p zeros on $B_0$. Divide the retained copies into m consecutive groups of $p+1$. In each group turn the p inner copies into zeros and keep the last intact. This is $E(A^{[m]}B_0)$. In the worked example we can make 16 copies, need 12 and discard four.

**Save and stop.** A save gives the same $P_D$ calculation without the further argument. At termination $E(M)=P_q(M)$. Thus each original save contributes D and the terminal atom contributes q. The projection rules respect application contexts, so the two head-move cases also work with arbitrary trailing arguments. This completes the induction.

## 3. Paying for the translation with one height

Assume $h\ge1$, $c\ge2$ and $n\ge2$. Let $b=n^{n^n}$. The first positive move on $X_{h+1} M M M$ inserts M followed by c copies of $X_h$. Keep the last two copies and prune their entire prefix to M. The zero move gives $X_h^{[n]}X_h$ at the head. Trim it to $X_h X_h$.

Now use $X_h A B M\succeq (A^{[b]}B)M$. Indeed the positive move has prefix M followed by c lowered labels. Prune that prefix to $M M M=C_b$ using the final two links. Consequently

$$
 X_{h+1} M M M\succeq (X_h^{[b]}M) M M.
$$

Put $w=p+q+1$ and assume $w+p\le b$. By the split rule, keep one $X_h$, $p+q$ inner zeros and p outer zeros. This yields $P_p(X_h B(M))$. On the next M the clock gives $n^p$ copies of the partial application. We can make the same split again because $w+p\le n^p$. Repeat on the last M, dropping the outer zeros at the end. The result is exactly $E(X_h M M M)$. This is [launch](../Church/Trade.lean#L114-L143).

Suppose the larger-height run at base n saves l and the lower-height run at base m saves k. Combining the launch and the simulation gives

$$
 l\ge q+(p+n^q)k.
$$

If $p>0$ and $m\le n^{n^q}$, then the **indices** compare strictly. A completed start has $k\ge3$ by the [mass bound](../Church/Embedding.lean#L310-L316) on its four atoms. Thus

$$
 m^{m^k}
 \le (n^{n^q})^{(n^{n^q})^k}
 = n^{n^{q+n^q k}}
 < n^{n^l}.
$$

Comparing save counts alone would miss the change of base in the answer.

## 4. A whole interval of bases

Use $p=n^n$, $q=n^p-2p-1$ and $C(n)=n^{n^q}$. Since $p\ge4$ and $2p+1\le 2^p$, q is nonnegative. Now $2p+q+1=n^p=b$, exactly the common budget. The other condition holds for $m\le C(n)$ since $p+1\le n^p$.

**Height–base theorem.** For $h\ge1$, $n\ge2$, $2\le m\le C(n)$ and fixed $c\ge2$, whenever the two runs terminate,

$$
 \boxed{A_c(h+1,n)> A_c(h,m).}
$$

For $c=2,3$ the [Lean theorems](../Church/Trade.lean#L197-L236) include termination. For higher c the comparison in Lean takes the two runs as hypotheses. [315](315-hydras.md) supplies a mathematical termination proof there.

At base two the budget is 16. The choice $(p,q)=(4,7)$ gives $C(2)=2^{128}$. This is a sufficient range. The endpoint has no known optimality property.

[Trade.lex](../Church/Trade.lean#L258-L290) gives the promised order. Lower any excess height to $h+1$ and lower the winning base to two, using [Flat.smaller](../Church/Flat.lean#L189-L202). That already wins whenever the opponent's base is at most $2^{128}$. For a height tie, increasing the base weakly increases the number of saves. It strictly increases the index because the base of the final power increases and its exponent is positive. Equal parameters compute the same answer.

For larger m, more height can help. For example $A_2(4,2)>A_2(3,2^{128})>A_2(2,2^{128}+1)$. The [comparator](../hydra_trade.py) chains these steps. It caps arithmetic at the target, returning open if it runs out of height. To bound the subtraction in q, note that $n^p\ge3p+1$ for $p\ge4$, so $q\ge p$. As soon as p reaches $\lceil\log_2 m\rceil$, the comparison already succeeds. Otherwise p is small and we can truncate $n^p$ at $2p+1+\lceil\log_2 m\rceil$ before subtracting.

## 5. The 83-bit margin

Return to $(n,m,p,q)=(2,3,3,0)$. We can spend all the surplus on further calls. At each argument the retained operator and the three zeros for the argument use four copies. The other copies can all go on the outside as zeros.

| Argument | Available | Kept for this call | Left over |
|---|---:|---:|---:|
| First | 16 | 4 | 12 |
| Second | $2^{12}=4096$ | 4 | 4092 |
| Third | $2^{4092}$ | 4 | $R=2^{4092}-4$ |

In the last row keep each spare copy as an operator, pruning just its two arguments to M. Write $W=X_3 M M$. If the ternary start saved k times, [enter](../Church/TradeGap.lean#L111-L124) gives the binary projection

$$
 X_4 M M M\succeq W^{[R]}(P_{4k}(M)).
$$

The inside term has index $2^{2^{4k}}$. This covers $N=5\cdot3^{3^k}+6$, the full bit length of the challenger. Indeed $3^k\le2^{2k}$, $4+2\cdot3^k\le 2^{4k}$ for $k\ge3$, and $5\cdot3^{3^k}+6\le2^{4+2\cdot3^k}$.

### What can a single W do?

Let $X=X_2$, $Z=X M M$, and suppose $V\succeq P_j(M)$ with $4\le x\le2^{2^j}$. We claim

$$
 \boxed{W V\succeq P_{G(x)}(M),\qquad G(x)=U^{[x]}(x).}
$$

Expand $W V\to V X X M M V$. Use the clock twice on $V X X$ and keep x repetitions to get $X^{[x]}X$. Lower the innermost operand and all but one of the operators to M, yielding $P_{x-1}(X M)$. On the next M this supplies $2^{x-1}\ge x+1$ copies of $X M$. Trim to $P_x(Z)$. On the next M this gives $2^x\ge3x+1$ copies of Z.

Use the observation $\nu(T)$ counting saves on $T M M M$ from [375](375-flat.md). The first x applications of Z ensure $\nu(Z^{[x]}M)\ge x$, since each additional application increases the count. The next $2x$ applications are x pairs. Each pair funds one call to U by the two-call lemma of 375. For the resulting operand T we have $\nu(T)+2\ge G(x)$. One last Z projects to $T M M M M M$, with $2^{2^{\nu(T)}}\ge G(x)$ saves. This gives $P_{G(x)}(M)$. There is still a final V from the expansion. Prune it to M and use the clock, which gives $2^{G(x)}$ saves, enough to retain $G(x)$. See [amplify and spend](../Church/TradeGap.lean#L28-L78).

Each new block $P_{G(x)}(M)$ covers the next request $G(x)$ since $2^{2^{G(x)}}>G(x)$. Thus R copies of W allow R successive applications of G, starting at N. Converting the final save count to an index and then to length gives the bound at the top. [TradeGap.beyond](../Church/TradeGap.lean#L140-L152) checks the bound on the index using the actual bit length of the other answer. The final length formula follows from `Beta.HasAnswer`.

## 6. What remains and how to replay

The [census of 376](376-short.md) contains 169,489 numerical sources. After this comparison 169,486 are strictly smaller than the twins, two are equal and one is open. The twins therefore maximize the index through **85 bits in the specified grammar**, using the earlier handwritten comparisons as well as this Lean proof. There is no global optimality claim over BLC.

The remaining 86-bit source gives $A_3(2,2)$. Our theorem also applies to three-copy runs compared **with each other**. This proof requires the same c on both sides. The restoration proof places padding on every link already being inserted. For a third copy the ancestor travels six levels instead of five. [363](363-dilation.md) explains why simply stretching the edges cannot fix this difference.

~~~sh
python3 hydra_trade.py 2 4 2 2 3 3
python3 hydra_trade.py 2 4 2 3 2 2
python3 short_hydras.py --output results
python3 -m unittest -v test_short_hydras
lake build
lake env lean Audit.lean
lake env leanchecker Church
~~~

Each input triple is (copies, height, base). The two comparisons return `left > right` and `open`. The Python tests include the boundary $2^{128}$, a first uncovered base, a two-step comparison at that base and the regenerated [source](../results/short-hydras-source.csv) and [count](../results/short-hydras-count.csv) tables. The comparator and ledger are executable applications of the mathematics. The kernel checks the Lean theorems independently of the Python output. The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.
