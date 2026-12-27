# An Ackermann record with every even input missing

This 35-bit program returns a literal Church numeral **exactly on the odd inputs**. It has a full β-normal form everywhere. Even though the running record receives no new numerical answer at any even cutoff, it exceeds $F_\omega(N)$ at **every cutoff $N\ge5$** in [our hierarchy](167-landmarks.md).

```text
00010101100000010111001101101101010
G a b = a (b a) a
P m   = m G m m
```

Write $C_x=\lambda f z.f^{[x]}z$, using brackets for composition powers. Use full β-normalization up to α-renaming, without η. The record here is the maximum **index** of the numerical answers up to N. Multiply by five and add six for the unshared BLC size of the winning numeral. This is a partial numerical competition. The program is excluded from a strict census.

## The entire application table has two kinds of row

At zero the result is $C_0 C_0=I$. At one it is $C_1$ by direct reduction. Fix $n\ge2$ and let $M=C_n$, $X_0=M$, $X_{i+1}=G X_i$. The answer is $X_n M$. A block of height zero is a numeral of index at least n. A block of height $j>0$ is any positive composition power of $X_j$, including a single copy.

**Claim.** An operator of positive height i on any block has the following effect.

| i | Result |
|---|---|
| Odd | A numeral of index at least $n^n$ |
| Even | A positive power of $X_{i-1}$ |

At height zero the operator $C_p$ sends $C_q$ to $C_{q^p}$ and multiplies a positive block's composition count by p.

Induct on the sorted pair of heights, larger height first. For a single action on B of height j set $L=X_{i-1}$. We need
$$X_i B=L(B L)L.$$
The call $B L$ is a smaller pair, and its result is below $\max(i,j)$. This uses the numerical rule if $j=0$, and otherwise the induction hypothesis which gives height zero or $j-1$.

* At $i=1$, $B M$ is either numerical or a power of an odd level below j. In $M(B M)M$ a numerical intermediate gives a numeral. In the other case M multiplies the count and the odd operator on M returns a numeral by the smaller pair.
* At even i, L is odd. Its application to $B L$ gives a numeral. Applying that to L returns a power of L.
* At odd $i\ge3$, L is even. Its application to $B L$ gives a power of $X_{i-2}$. This odd operator on L gives a numeral.

The last two cases use only smaller maxima after the first call. For powers, first establish every single action of the new maximum height on smaller arguments. Their answers stay below that maximum, allowing further copies. If the right height is maximal, one single action drops it below the maximum. All further actions now use the earlier batch or smaller maxima. This proves the claim for arbitrary positive counts.

Every positive level sends a neutral normal form to a neutral normal form after normalization. Indeed $X_1 b=(b M)^{[n]}M$ has neutral head for neutral b. For the successor with positive child L, normalize $b L$ first, apply the child property, then append L. Simultaneously this proves normalizability of each level by using a fresh b under its binder. Every positive power therefore has exactly **one** leading lambda. This proves the exact domain, including the negative conclusions at even inputs.

## Two levels in one update

For odd i put $A=X_i$, $Y=G A$, $Z=G Y$. Define indices by
$$
A C_x=C_{f(x)},\quad A(A^{[p]})=C_{u(p)},\quad
A A=C_d,\quad A Y=C_c .
$$
Here $p\ge1$. We allow $x\ge2$ independently of n, using the same table with minimum index two. In particular $c,d\ge n^n$ because their calculations use only the original seed. All equalities are β-conversions. A single-copy composition of a known abstraction is β-convertible to that abstraction by reduction under its binder.

The new numerical map and power observation for Z are $f',u'$. Put
$$
t(v)=f^{[u(v)-1]}(c),\qquad z_0=1,\qquad z_{j+1}=f^{[z_j]}(d).
$$
Then, writing $Z Y=C_e$,
$$
\boxed{ f'(x)=t(z_x),\qquad u'(p)=t\big((f')^{[p-1]}(e)\big). }
$$

Indeed $Y(A^{[v]})=A^{[f^{[v]}(d)]}$ by unfolding Y. Hence $Y^{[x]} A=A^{[z_x]}$. This gives
$$Z C_x=Y(Y^{[x]})Y=A^{[u(z_x)]}Y=C_{t(z_x)}.$$
Also $Y C_v=A^{[u(v)]}$, so $Y C_v Y=C_{t(v)}$. Apply this to $Z(Z^{[p]})=Y(Z^{[p]}Y)Y$ for the second formula.

For a purely numerical version one can recover even the moving constants. Initially at $A=X_1$,
$$
f(x)=n^{(n^x)^n},\qquad u(p)=n^{(f^{[p]}(n))^n},\qquad
d=u(1),\qquad c=f^{[n u(n)]}(n).
$$
For the update use
$$
e=f^{[f^{[u(f(d))]}(d)-1]}(c),\qquad
d'=u'(1),\qquad c'=u'\left(t\left(f^{[f(t(c))-1]}(c)\right)\right).
$$
For e, $Y Y=A^{[u(f(d))]}$ and $Z Y=Y(Y Y)Y$. For the last formula $Z A=C_{t(c)}$, so $Y Z=A^{[f(t(c))]}$. Hence $Z(Y Z)=C_s$ with $s=t(f^{[f(t(c))-1]}(c))$. Now $(G Z)Y=Z(Y Z)Z=Z^{[s]}$, giving $Z(G Z)=C_{u'(s)}$. The lower bound below needs only the block theorem for these constants.

## How to afford a missing input

Use $F_0(x)=x+1$, $F_{r+1}(x)=F_r^{[x]}(x)$ and $F_\omega(x)=F_x(x)$. For every odd i we prove simultaneously
$$
f(y)\ge2y\quad(y\ge2),\qquad u(p)\ge p\quad(p\ge1),\qquad
f(2x)\ge2 F_{i+1}(x)\quad(x\ge2).
$$
The displayed seed formulas give these directly since $F_2(x)=x2^x$. In an update $t(v)\ge v+1$ and $z_j\ge2^j$. Thus $f'$ at least doubles, and the formula for $u'$ gives $u'(p)\ge p$.

Put $r=i+1$. If $z_j\ge2y$ with $y\ge2$, spend the first y calls of f to reach at least $2y$ from d by doubling. Spend the next y using the scaled induction hypothesis to reach at least $2 F_{r+1}(y)$. Thus $z_x\ge2^x\ge2x$ followed by x further updates gives $f'(2x)\ge2F_{r+2}(x)$.

There is an extra level hidden in the power observation. For every odd $i\ge3$,
$$u(p)\ge2 F_{i+2}(x)\qquad(p\ge2x).$$
Indeed the update that produced u pays for at least $2x-1$ iterations of the **current** f from an index at least two. The first $x-1$ doublings reach $2x$, leaving x calls of the scaled bound.

Finally let n be odd and at least five. Use $i=n-2$, so the answer is indexed by $f'(n)$. Since $d\ge n^n\ge2(n+1)$, we have $z_1>2(n+1)$. The remaining $n-1$ updates give
$$z_n\ge2 F_n^{[n-1]}(n+1).$$
The power observation pays for one more $F_n$ call. The last $u(z_n)-1$ iterations of f in t pay for another, by the same $x-1$ then x argument. Any surplus calls only increase the result. Therefore
$$
f'(n)\ge2 F_n^{[n+1]}(n+1)=2 F_{n+1}(n+1).
$$
One odd answer covers both its own cutoff and the following even cutoff. This proves the running-record claim without any monotonicity assumption on the program itself.

## Check and limits

Run `python3 odd_powers.py` from the repository root. [The checker](../odd_powers.py) checks the source, small boundary cases and 4,472 application examples through input 14 with the [residue evaluator](256-residue.md). Those observations test the shape table. The unbounded result and the index inequalities are handwritten. This is a sufficient lower bound, with no minimality or optimality assertion.
