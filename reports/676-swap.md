# 676. The program that scores zero takes second place on both parities

[The 79 challengers](../results/size677/rivals.csv) · [J's growth proof](655-witnesses.md) · [Lambweh's domain proof][swap] · [The podium](677-podium.md)

Set $R a b=b a$. Row 32.54 of the rivals table is S, the same swap studied in Lambweh. Here S is local to this comparison, distinct from the 30-bit runner in [666](666-champions.md).

~~~text
J   00010110000101100000011011011010    λm.m (λa.a R m) m
S   00010110000101101100000011011010    λm.m (λa.a m R) m
~~~

Both normalize on every input. **S returns a Church numeral only at zero.** [The Lean proof][lean] certifies these domain claims. We now ask how large its other outputs are. Give $M=C_n=\lambda f z.f^{[n]}z$ for free. Write $s$ for the unshared BLC size of the full normal-order β-normal form without η. Write $A(n)=F_n(n)$ using $F_0(x)=x+1$ and $F_{k+1}(x)=F_k^{[x]}(x)$. Put $b=n^n$.

**Theorem.** For all sufficiently large n, take $r=\lfloor n/3\rfloor$ at even n and $r=1$ at odd n. Then
$$
 A^{[r]}(b)<s_S(n)<A^{[r]}(b+1).
$$
Hence on large even inputs $s_J<s_S<s_P$. On large odd inputs $s_P<s_S<s_J$. The proof uses the earlier reversal lemmas and is handwritten.

## The shifted orbit

Unroll the arguments of S. They are $M,M,R,M,R,\ldots,M,R$ with n pairs after the seed. Pair them instead from the second M onward. With $U x=x R M$ we have
$$S M=(U^{[n-1]}C_b) R,\qquad J M=U^{[n]} C_n.$$
Thus S runs J's machine from a much higher seed. The last M of the nth U update is missing. This distinction matters since applying that M can turn a list into a numeral or dramatically change its size.

Keep the machine's original parameter n fixed. Set $X_0=M$, $X_{i+1}=R X_i$. State $(0,w)$ is $C_w$ and $(i,w)$ for positive i is the w-fold composition of $X_i$. Each positive block appends w copies of the closed payload $X_{i-1}$ to a fresh head. Its size is $4+w(2+|M|+6(i-1))$. In particular $|X_p|=|M|+6p$. A different object, $C_p R$, prints $\lambda t.R^{[p]}t$ and has size $4+7p$. Each new binder pushes the open t one index further away, adding an extra bit per copy. The [checks](../test_race677.py) distinguish these sizes.

## One excursion, including the instant before M

An excursion starts at a numerical state $C_p$, here $p\ge n$. The first two U updates yield $X_p$ and $(p-1,n)$. The third, **just before M**, gives $X_{p-1}^{[n-2]}C_b$. More generally a positive block of weight $w\ge2$ gives $X_i^{[w-2]}C_b$ before M, by $X_i R=X_i$ and $X_i X_i=M M$.

We record explicitly which estimates in [655](655-witnesses.md#j-how-much-does-an-unfinished-excursion-retain) apply before the last argument. From the third update through the first numerical return, with at most n updates in this excursion, the weight immediately before the final M is at least $8A(p)$ and the printed size is strictly below $A(p+1)$. At a completed numerical return the index $p'$ satisfies
$$8A(p)\le p',\qquad p'+1\le A(p+1).$$

* For the lower estimate, the $n-2$ calls starting at b already contain two complete returns of row $p-1$ on standard numerals by the at-most-four-call lemma of 655. The first takes the weight to at least $8F_p(n)\ge8p$, the second to at least $8F_p(p)$. Remaining single actions preserve weight. Supplying M to a positive block executes w calls from M and gives weight at least $n+2\lfloor w/2\rfloor$. On a numeral it exponentiates. Even dropping the last M later leaves $w-2$ calls from b, of weight at least $b+2\lfloor(w-2)/2\rfloor\ge w$. This proves the needed lower estimate on both sides of the last operand.
* For the upper estimate use the increasing budget of [655](655-witnesses.md#why-there-is-room-for-the-unshared-answer). With $t=F_p^{[n-1]}(p)$ the first $n-2$ calls cost at most t on the padded weight. The first append and later steps use at most $1+t/b+2n<t$ calls of $F_{p-1}$ on that budget. Omitting an append just stops that accounting one operation early. Thus $z=F_p^{[n]}(p)$ covers the weight and height also at the stopping instant. Both block readout and numeral readout cost at most $32z^2<F_p(z)\le A(p+1)$. No monotonicity of the **printed size** under application is needed.

## Where the last argument lands

For even n the [three-step returns][swap] apply to the seed b and every subsequent return, including the residue eight modulo twelve. For multiples of six the seed is a multiple of six. In the other even classes it is four modulo twelve. Let $p_0=b$ and $p_{j+1}$ be the next numerical index. Thus $p_j\ge8 A^{[j]}(b)$ for $j\ge1$ and $p_j+1\le A^{[j]}(b+1)$.

* If $n=3r$, stop before the last M of excursion r. Apply the two estimates at $p_{r-1}$.
* If $n=3r+1$, print $C_{p_r}R$.
* If $n=3r+2$, print $X_{p_r}R=X_{p_r}$.

In the last two cases the upper bound needs slack beyond $p_r+1$. Use $p_r\le z$ from the last completed excursion. Its remaining printing budget $32z^2$ covers both $4+7p_r$ and $|M|+6p_r$. The lower bound follows directly from their lengths.

For odd n [the odd-pair calculation][odd] lowers the positive height by two at every subsequent complete step after the second. The first excursion from b takes $(b+3)/2$ steps, far longer than n. We stop in the first excursion after enough calls to use both estimates. This proves the theorem.

## Which inequalities are strict?

On even inputs, [655](655-witnesses.md) puts J below $5A^{[r]}(n+1)+6$. A single unit of input slack in A absorbs that factor on a tail, and $b>n+2$. Thus S beats J. Since $b+1<A(n)$ eventually, S is below $A^{[r+1]}(n)$, less than [P's lower bound](664-knots.md) of $A^{[n/2-1]}(n)$ on large evens. On odds S beats even $A(b)$, whereas P is below $A(n+c)$ for a fixed c. S stays below $A(b+1)<A(A(n))$, which J exceeds. The swap has a huge head start, but only J completes its first odd excursion in time to start a second one.

Run **python3 -B -m unittest test_race677** for the operand-stream, encoding and size checks. The Lean files concern domains. The new inequalities use the cited mathematical proofs.

[swap]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/278-champion.md
[odd]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/277-champion.md
[lean]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/formal/period/Domains.lean
