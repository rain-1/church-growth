# 646b. The last application cannot spend the bottom two levels

~~~text
37.17237989  0001011000011000000101100110111011010
             λm.m (λx.x (λb c.c (c x) b)) m
~~~

Take $M=C_n=\lambda f u.f^{[n]}u$ at no cost and use full normal-order β including under binders without η. Only a literal Church numeral up to renaming contributes its index to the running maximum. Fix **odd $n\ge11$**. With $D_x b c=c(c x)b$, $A=D_M$, $U=M A$, $B=D_U$ and $W_j=B^{[j]}M$, we have

$$
\boxed{\quad W_j^{[m]} M\text{ normalizes for every finite }m,\quad 1\le j\le(n+7)/2 .\quad}
$$

This adds two levels to [637](637-descent.md). The argument uses the [two exceptional diagonals](646-offsets.md) to show that **sufficiently tall** bare answers over $W_0$ and $W_1$ always pass the probe test. The next step is to show that the calculation itself makes the heights sufficiently large just when we need that fact.

## Carrying the exceptional offsets across a change of base

Keep the notation of [646](646-offsets.md), in particular

$$
H_i=A^{[2i+1]}M,\quad E_i=A^{[2i]}M,\quad
F_i=A^{[2i+3]}W_1,\quad S_i=A^{[2i+2]}W_1 .
$$

Write $Q(y)=y(y M)$. We have $Q(S_0)=H_G$ and $Q(S_0^+)=H_J$ where $G,J>4b+10$ and either $J=G$ or $|J-G|>2b+2$. Here $b$ is the exact countdown of 646. The other S levels satisfy $Q(S_l^{(+)})=F_{l-1}^+$ for $l>0$, allowing bare or powered inputs. Each H or F alternates on N and its own parent powers. Whenever a first application gives N the remaining even count preserves it.

**Mixed product lemma.** For $i\ge1$ and $l\ge b+i+2$,

$$ H_i S_l^{(+)}=N. $$

We only need two diagonals of F on S. First note the following three boundary rules.

1. For $0\le t<b$, $F_t S_0^{(+)}=H_J S_t=N$, where J may be G. Successive first applications reduce this to $H_{J-t} S_0=H_G E_{J-t}$, numerical by spacing. Indeed $H_i S_l=F_{l-1}^{[p]}E_i$ and $F_{l-1} E_i=H_{i-1}^{[q]}S_{l-1}$ when both indices are positive. The inner arguments are bare. The same proof gives $F_{b+1} S_0^{(+)}=N$ by the nonexceptional offset $b+1$ when $J=G$ and by spacing otherwise. Consequently $F_k S_l^{(+)}=N$ for differences $0,1,-1,-2$ by the first-step change $(k,l)\mapsto(l-1,k)$ for $l>0$.
2. $F_b S_0=H_G S_b=S_{b-1}^+$ for **bare** $S_0$. To see this compute $H_{G-b+t} S_t$ for $0\le t\le b$. At zero the answer is $H_G E_{G-b}=E_{G-b-1}^+$ by the exceptional offset. For $t>0$ put $i=G-b+t$. We apply a power of $F_{t-1}$ to $E_i$. Its first step applies a power of $H_{i-1}$ to $S_{t-1}$. The first inner answer is the previous t case. The second inner answer is N. At $t=1$ this uses the near diagonal of H on E. At $t>1$ it uses $H_{i-1} S_{t-2}^+$, reducing by first calls to $H_{G-b+1} S_0^{(+)}=H_J E_{G-b+1}=N$ by spacing. The bottom is powered at $t=2$ and bare otherwise. So the inner power gives $E_{i-1}^+$. The second outer step gives N, since $F_{t-1} E_{i-1}^+$ uses $H_{i-2}$ on $S_{t-1}$, reducing by first calls to $H_G E_{G-b-1}=N$. The odd outer count therefore leaves $S_{t-1}^+$, proving the induction.
3. For $l\ge1$, $F_{b+l}S_l^{(+)}=S_{l-1}^+$ and $F_{b+1+l}S_l^{(+)}=N$. The latter propagates from rule 1 by the first-step change twice per level. For the former, the first $F_{l-1}$ on $S_{b+l}$ uses a power of $F_{b+l-1}$ on $S_{l-1}$. Its first answer is $S_{l-2}^+$ by induction when $l\ge2$, and $S_{b-1}^+$ by rule 2 at one. Its second is N by the latter diagonal or the near diagonal respectively. Thus $F_{l-1}S_{b+l}=S_{b+l-1}^+$. The second $F_{l-1}$ gives N since the difference $-b$ changes to $b-1$ and rule 1 applies at the bottom. This proves both formulas.

Now consider $H_1 S_l^{(+)}$ at $l\ge b+3$. The first three $F_{l-1}$ calls from $E_1$ give

$$
S_{l-1-b}^+,\qquad S_{l-2-b}^+,\qquad N.
$$

Indeed the first uses exactly b calls of $H_0$ on $S_{l-1}$, dropping one S index per call while positive. The second and third use rule 3 (or rule 1 at zero). This proves the mixed product lemma for one. The two first applications in rule 1 propagate the numerical result to all larger i and l in the stated region.

## Large bare answers absorb the probes

Let $O_d$ be $V_d=A^{[d]}U$ or its power at odd $1\le d\le 2n-1$. Then for $Z=H$ or F,

$$ k\ge b+2n+2\quad\Longrightarrow\quad Z_k O_d=N. $$

Indeed at $d=1$ use $Q(O_1)=H_{n-1}^+$ on the parent of $Z_k$, and apply 646 or the mixed lemma. At $d>1$ use $Q(O_d)=V_{d-1}^+$ on that parent. Its first call uses a power of $Z_{k-1}$ on $O_{d-2}$ via the pair law. This reduces both indices until $d=1$, decreasing k at most $n-1$ times. The even V operators alternate as required by [637](637-descent.md#a-bounded-multiplication-table-with-an-unbounded-proof). The remaining even counts thus preserve N throughout.

## What pays for the height?

Recall the [loss calculation of 641](641-survivor.md#what-a-bad-return-would-have-to-contain) with all stored counts restricted to positive powers of n as in 646. Use the ordinary product hypotheses through level k from [637](637-descent.md#keep-the-exceptions-out-of-the-product-results). For even $2\le e\le 2n-2$, consider a power $V_e^{[p]}$ on ordinary data. A positive loss means that the final result is $O_{e-1-2u}$ with $u>0$.

In the powers charging losses here, **$p\ge b$**. They arise from Q or R on $O_d$, $d\ge3$, with $R(y)=y(y U)$. For Q the count in the second call from M is the index after $2r$ calls of $V_{d-1}$ on M, where $r=n^{n^2}$. The [strong numerical pair bound](646-offsets.md#the-first-new-seed) gives at least b. Further calls increase the count. For R the first $V_d U$ is a power of $H_{n-1}$ with count the numerical index of $Q(V_{d-1})$, at least r by weight since the first $V_{d-1} M$ has count r. Thus the second call uses at least $2r$ copies of $H_{n-1}$ on M. The same bound applies.

A positive loss requires all $p-1$ preliminary outputs to be positive ordinary data. An earlier numeral or exception would reset the orbit. On the last argument z,

$$ V_e z=Q(z)V_{e-1}. $$

For positive loss $Q(z)$ must be a bare tower, since a numeral loses no pairs and a positive power absorbs the probe by [637](637-descent.md#count-the-levels-spent-on-the-last-application). Only the W rule on a numeral can directly produce such an answer, so it has odd height $h=nt^2$. The [weight inequality](646-offsets.md#the-first-new-seed) gives

$$
{\rm wt}(Q(z))\ \ge\ 2(p-1)(n+2)+n-1 .
$$

This uses the weight $n+e$ of every preceding $V_e$ call. If the bare tower has base zero or one its weight is at most $h+n$. Thus $h\ge 2(b+2n+2)+3$, and the previous section gives N. **No positive loss can use a bare answer on either bottom base.**

Each positive loss consumes a base level. More precisely, starting at an ordinary base at most s, a bare answer of Q at the last step has base strictly below s. This uses the level drop from 637 and nonincrease on positive ordinary steps from [641](641-survivor.md#how-tall-must-the-bare-answer-be). On a bare tower of base a, the application to $V_{e-1}$ at $e>2$ becomes a new power of $V_{e-2}$ on that tower's parent. This accounts for one loss and leaves base at most a. At $e=2$ no positive loss is possible. Thus $u\le\max(0,s-2)$.

## Two extra levels

To add $W_{k+1}$, the only unresolved case has $Q(W_k)=A x$ bare on base $s\le k-2$. If the second call on U gives $O_1$, [641](641-survivor.md#what-a-bad-return-would-have-to-contain) requires losses u and v in the first and second powers, with $u+v=n-3$. The first starts at x. The second starts at $W_k$, but after its first call any ordinary result has base at most s, since this first call uses the **same** $Q(W_k)$ on another probe. An exceptional first result forces zero loss. The weight estimate uses every preceding step regardless of the initial base. Thus

$$ n-3=u+v\le 2\max(0,s-2)\le 2\max(0,k-4). $$

The first possible k is $(n+5)/2$. The induction conditions therefore hold through that k, and [637](637-descent.md#closing-a-level) gives the finite iterates from M for one level more. At 101 the unconditional range grows from 52 to 54. This is still far below the $2n^{n^2}-2$ levels exposed by the third update.

~~~sh
python3 -B offsets646.py
python3 -B -m unittest test_offsets646
~~~

The [checker](../offsets646.py) exercises the critical mixed diagonals and the first levels admitted by the new estimate. [Tests](../test_offsets646.py) use abstract budgets, including a different return height on a powered bottom. These are checks on the handwritten inductions. Neither full normalization of the whole source nor its comparison with Cascade follows.
