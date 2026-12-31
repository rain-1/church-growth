# 621. The second square fails on every odd multiple of three

~~~text
37.13772261  0001011000011010000001100101101110110
             λm.m (λx.x x) (λa b.b (b m a))
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration and $[f]_r=\lambda x.f^{[r]}x$. Use full normal-order β reduction including under binders without η. Only a literal numeral up to renaming earns an index. Keep the highest index through cutoff N starting at $-1$.

**Theorem.** For every $n\equiv3\pmod6$ the displayed program has no full normal form. The obstruction is already present in the second square. In particular this source drops out of the race among programs that always normalize. Its unrestricted record remains open. We do not infer weak-head divergence.

**One return to a power of the constructor suffices for divergence.** A finite check of symbolic equations proves the return for the whole progression, even though the number of copies and the positions of two special levels have no fixed bound.

## How to get trapped

Write $G a b=b(b M a)$, $W_i=G^{[i]}G$, $U=W_1$, $Y_i=G^{[i]}M$ and $w=n^{n+1}$. On an arbitrary positive numeral $C_t$ we have

$$G a C_t=C_t(C_t M a)=[a]_{t n^t}.$$

In particular $U M=[G]_w$. Write $x\leadsto y$ if a forward β reduct of x contains y. For positive i and j,

$$ W_i W_j=W_j(W_{j-1}^{[w]}W_{i-1}). $$

Consequently $U U=U W_w$. For any $j\ge5$,

$$ U W_j\leadsto W_{j-1}G=G(Y_1 W_{j-2})\leadsto W_{j-3}^{[w]}M .$$

For $i\ge1$ we can descend via

$$ W_{i+1}^{[2]}M=W_i^{[w]}((W_i^{[w]}M)W_i). $$

So we reach $W_2^{[2]}M=U^{[w]}((U^{[w]}M)U)$. If $U^{[w]}M=[G]_p$ with $p\ge4$, this exposes $U W_{p+1}$ and the descent starts afresh. Every return spends a contraction. All binders in these terms occur. An infinite subreduction therefore excludes a full normal form by [nonerasure](224-relay.md#why-an-eager-execution-can-refute-full-normalization). Each further squaring contains its predecessor.

## A four-step return

On the progression in the theorem the input has residue 3 or 9 modulo 12. Let N denote any numeral whose index t is at least n and has the same residue as n. Numerical application stays in N since $C_a C_b=C_{b^a}$ and odd powers preserve these residues. A superscript $+$ below means **some positive composition count congruent to 9 modulo 12**. These counts include $w$ and $p=t n^t$, both at least 81.

We will show

$$ N\ \xrightarrow{U}\ [G]_p\ \xrightarrow{U}\ Z_{p+2}\ \xrightarrow{U}\ Y_1^+\ \xrightarrow{U}\ N.$$

Here $Z_h=G^{[h-1]}(Y_1^+)$ for $h\ge2$. Each occurrence of a power specifies its class. We can keep the same underlying base throughout a given tower. As $w\equiv1\pmod4$, the return supplies precisely the power required above.

**First and second steps.** The first is the numeral formula. The second gives

$$ U [G]_p=G^{[p]}(Y_p G)=G^{[p+1]}(Y_1 Y_{p-1}). $$

The first product table below gives $Y_1 Y_{p-1}\in Y_1^+$. This is $Z_{p+2}$ after the remaining constructors.

**Third step.** Put $z=Z_{p+1}$. We need $Z_{p+2}(z^{[w]}G)$. The first two calls of z give

$$
\begin{aligned}
z G &= G u,\qquad u=Y_1 Z_p\in Z_{p-3}^+,\\
z(G u)&=(G u)v=v(v M u)\in N,\qquad v=u^{[w]}Z_p\in Y_1^+.
\end{aligned}
$$

The same table shows z sends N to $Z_p^+$ and $Z_p^+$ back to N. An odd number of further calls remains. Finally $Z_{p+2} Z_p^+$ gives $Y_1^+$.

**Fourth step.** Take $x=Y_1^+$. Then $x M=C_r$ is in N with $r\ge n^w$, since the first call gives $[M]_w$ and further calls increase the index. Thus $U x=x [G]_r$. The first copy of $Y_1$ gives

$$ Y_1 [G]_r=G^{[r]}(Y_r M)=G^{[r]}([Y_{r-1}]_w).$$

This time the powered level lies deep inside the tower. The second table gives $Y_1^+$ after **one more** copy. Another copy gives N, and the rest preserve N. There are at least nine copies.

## How to prove the table without guessing a cutoff

[The checker](../strip621.py) uses two alphabets, each containing N and the ordinary positive $Y_i$. The first adds $Z_h$ as above. The second instead adds $A_h=G^{[h]}(Y_k^+)$ for $h\ge1$, where $k=32+3c$ for arbitrary $c\ge0$. This includes $h=r$ and $k=r-1$ in the fourth step. It even allows these two indices to vary independently in their residue classes.

Each positive block is bare, or a power whose count is 3 or 9 modulo 12. Store a bare block with code 1. Powers of powers multiply their codes modulo 12. A numeral on a positive block multiplies the count by the numeral's residue. A waiting power of a numeral stays numerical by exponentiation.

Every block is an ordinary marked term in the sense of [170](170-blocks.md). Its height for the termination argument is the actual number of G constructors above the bottom numeral, ignoring powers. In particular $A_h$ has height $h+k$. The body $b(b M a)$ passes the mark test, with a below the new level. Thus evaluating applications by these rules always terminates. The table computes the **class** of that finite evaluation, including which tower and which height it returns.

1. For a bare $G a$ and an argument y, propose a result for the product. Use the numeral formula at N. Otherwise the equation to check is $y((y M)a)$. A powered operator repeats a single call.
2. To propose the table, compute finite products. At heights at least ten, take representatives 10, 11, 12 according to residue modulo three. Test each height increased separately by three. Guess a constant result height or one following the left or right height with a fixed offset. The result can also refer to the common parameter k. The proposal alone carries no weight.
3. **Check every equation symbolically.** For each index use 1 through 25 literally, then $26+3i,27+3i,28+3i$ on the left and the same three forms with independent j on the right. Omit $Z_1$ as an independent letter. The code stores a constant and a tag for the variable. In particular a height of 32 tagged k stands for $32+3c$. A lookup can only inspect a small literal height or a large residue. It fails if a variable height ever needs a lookup below ten. Taking a parent during verification occurs only on the initial left block, and loses no variable. The finite sampler's handling of small heights is immaterial to the verification.
4. For a power with residue d, apply the proposed single-call table d times, then twelve more times. Require **exact equality of abstract states**, including the tag and offset. This licenses every count $d+12e$ by repetition. The verifier then requires the proposed answer and the unfolded right side to agree exactly.

For soundness, induct on the actual finite evaluation tree. A numeral case is arithmetic. A single positive call has the three smaller evaluations of $y M$, its application to a, and y on that result. A power runs its actual finite list of calls. Each actual call follows the proposed transition by induction, so the checked period computes the abstract final state even if the exact exponents have changed. The check of a proposed period uses only the candidate function, never an assumption that the concrete terms repeat. This proves all single-call equations and their iterates.

There are 55 bare positive row types in the first table and 56 in the second. With three modes on every positive column and N, the counts are $55(3\cdot55+1)=9130$ and $56(3\cdot56+1)=9464$ per input residue. Both residues together require **37,188 symbolic checks**. The function `cycle` then checks the specific table entries used in the four steps.

## Why the same modulus cannot handle all odd inputs

Take n equal to 5 or 17. Both are 5 modulo 12 and both give $w\equiv1\bmod12$. Starting from M, the successive output heights under $Y_5$ are

$$4,\ 3,\ 2,\ 1,\ 0.$$

The zero is another numeral of the starting residue. At five, w is divisible by five, so $Y_5^{[w]}M$ gives a numeral. At seventeen, $w\equiv4\bmod5$, so the result is a power of $Y_1$, with a single leading binder. **Even the shape of this internal result differs.** This does not decide the original program on either input.

The check `fifth_row` uses only ordinary levels through five and counts modulo 60. At each input all indices stay congruent to n modulo 60. In fact they are one modulo four and $n^t\equiv n\bmod60$ for such positive t, by reduction modulo 4, 3 and 5. Thus $t n^t\equiv n^2\bmod60$ for each such index t. Keep a bare block separate. For any power use the least representative of its residue at least two, then check explicitly that sixty more applications return to the same abstract state. This proves the five-step orbit by the same finite-evaluation induction. It exhibits a concrete missing factor in the modulus, without assuming that adding five would suffice at all heights.

## Scope and replay

The source rule also accepts a nonempty application tree of the input in place of the captured M, any positive product of such trees for the square count, and trailing pure input trees. At odd multiples of three these substitutions preserve the necessary residue and provide at least two squares. Every binder remains used. This family rule proves failure of totality only.

~~~sh
python3 -B strip621.py
python3 -B -m unittest test_strip621
~~~

These are executable symbolic checks with a handwritten soundness argument. The obstruction for other inputs would follow from the same first section if another argument gave the requisite return. The period proof uses divisibility by three and oddness throughout.
