# Four offsets control an unbounded square

At 41 bits, rank **163409175** fails strict numericality at input two. The proof uses a finite band in an infinite multiplication table of operators. A different band of the same form also proves a step in [the divergence at four](211-gap.md).

```text
00010001011010100101101000000101101110110
λm.(λb.b b b) (m m (λa c.c m a))
```

Write $M=C_m=\lambda f x.f^m x$ and use full β-normalization without η. Set $T a b=b M a$, $Y_0=M,\ Y_{h+1}=T Y_h$, and $q=m^m$. Brackets count composition powers. In this note take $m=2$ or $4$. Let $\mathcal Q$ consist of all positive powers of q. Write N for numerical blocks with indices in $\mathcal Q$, and $V_j$ for $Y_j^{[p]}$ with $p\in\mathcal Q$, $j\ge1$. A separate occurrence of either symbol may carry a different index or power. We sometimes also allow the bare M as a numerical argument.

## Basic products

We use [the parity lemma](176-parity.md), recalling the details needed for the stronger exponent condition. The generating actions are

$$
Y_i C_u=Y_{i-1}^{[m^u]},\qquad Y_i b=(b M)Y_{i-1}\qquad (i>0).
$$

A positive power of M is a numeral. Composition counts multiply. All numerical indices and nontrivial positive-height exponents produced from M and the single $Y_i$ in the following calculations belong to $\mathcal Q$. Indeed $m^u$ is a power of q for every index u equal to m or in $\mathcal Q$. Multiplying such powers and raising one to an integer power preserve the class. In particular every nontrivial exponent is even and at least q.

For an odd height i an even positive number of copies of $Y_i$ on M or N gives N. For even positive i any positive number gives $V_{i-1}$. These are the two conclusions of note 176 with the same argument. In the first case the odd-height pair returns to a numeral, and in the second case the even-height action preserves the $V_{i-1}$ class. The numerical steps and the repetitions in that proof use only the arithmetic just listed.

## The strip induction

Choose $(m,g)=(2,15)$ or $(4,255)$. For i odd and j even with $\min(i,j)\ge7$ and

$$d=j-i\ \in\{g,-g,g+2,-g-2\},$$

the following table is valid. The right operand B can be either $Y_j$ or $V_j$.

| Offset | $Y_i B$ |
|---|---|
| $d\equiv1\bmod4$ | $V_{j-2}$ |
| $d\equiv3\bmod4$ | N |

The base consists of $\min(i,j)=7,8,9$. The [finite check](../finish41b.py) below covers all the power classes for those cells.

Above the base, $B M=Y_{j-1}^{[s]}$ with $s\in\mathcal Q$ by even height. Thus $Y_i B=Y_{j-1}^{[s]}Y_{i-1}$. The first copy has offset $-d$ and strictly smaller maximum height.

* If $d\equiv1$, the first copy gives N. Among the remaining $s-1$ copies pair all but the last by odd height. The last gives $V_{j-2}$.
* If $d\equiv3$, the first copy gives $V_{i-3}$. Its next application has offset $-d-2\equiv3$, giving N. An even number of copies remain.

Both required offsets belong to the same set of four. The minimum index falls by at most three. This proves the strip simultaneously at every height. In particular $Y_h Y_{h+g}$ is numerical for **every odd $h\ge7$**.

### Why there are only 18 or 12 base checks

Represent a block by (height, count), where the count at zero is the numeral index. Use the actual count below a cap c, then $c+(k\bmod c)$ above it. At two use $c=16$ and at four use $c=256$. Counts in $\mathcal Q$ have representations 4 or 16 in the first case, and 256 in the second. Include 1 for the bare right operator. There are six choices of (i,j) per band, hence 18 and 12 checks respectively.

The numerical action uses exponentiation on indices or multiplication of power counts. These respect the quotient. In particular all numerical bases are even, so an exponent beyond the cap makes the residue zero. For smaller exponents compute the power of the represented base. At positive height use $(b M)Y_{i-1}$ and repeat. A large count may be skipped only with a repeated state, entry by c and period dividing c. This is the [finite transfer argument](190-clocks.md). Every computed entry has a finite derivation. A refused cycle is an error in the replay, never evidence for a theorem.

## Two alternating orbits

Use $a=4$ when $m=2$ and $a=1$ when $m=4$. Define $L=T^{[a]}$, $B=T L$ and $C=T B$. In both cases $g=a q-1$. We will show that

$$ C^{[2]}N\ \text{is numerical},\qquad C^{[2]}M\ \text{is numerical}. $$

For a numeral $C_u$ in either input class, $B C_u=T^{[a m^u]}$. Let $r=a v$ with $v\in\mathcal Q$, so $r\ge16$ is even. Then

$$ B(T^{[r]})=Y_r L=Y_a Y_{r-1}=V_{r-3}. $$

For $a=1$ the last application is $Y_{r-2}^{[q]}M$ and the even-height law applies. For $a=4$ it is $Y_{r-2}^{[4]}Y_3$. The first copy gives $Y_2^{[4]}Y_{r-3}$. To see this is $V_1$, its first $Y_2$ gives $Y_{r-4}^{[4]}Y_1$, a $V_{r-5}$. Indeed $Y_{r-4}Y_1=(Y_1 M)Y_{r-5}$ and further copies preserve this class by odd height of $r-5$. The next $Y_2$ gives $V_1$ and both remaining copies preserve $V_1$. Returning to the three remaining copies of $Y_{r-2}$, the first on $V_1$ gives $V_{r-3}$ and the last two preserve that class.

Conversely $B V_{r-3}=(V_{r-3} M)L=N L=T^{[a v']}$ for some $v'\in\mathcal Q$. Thus $B^{[s]}M$ is $V_h$ at odd $h\ge 7$ for every $s\in\mathcal Q$. More precisely $h\ge13$, since $h=r-3$ with $r\ge16$.

Now $V_h B$ is numerical. The first $Y_h$ sends B to $(B M)Y_{h-1}=Y_{h+g}$. The second gives N by the strip, and even many remain. Since $C C_u=B^{[m^u]}$, we get

$$ C^{[2]} C_u=(B^{[m^u]}M)B=V_h B=N. $$

## The failed 41-bit call

At $m=2$ write $D=T C$ and $E=T D$. The displayed source gives

$$ L L L=E L=Y_4 D=C^{[4]} Y_3. $$

The first C gives $Y_2^{[4]}B$. This is $V_1$. Its first $Y_2$ gives $(B M)Y_1=Y_{17}$, its second gives $Y_{16}^{[4]}Y_1=V_{15}$, and the next two give and preserve $V_1$ by odd height. The remaining three calls of C are now explicit.

$$ C V_1=N B=B^{[s]},\qquad C(B^{[s]})=V_h B=N,\qquad C N=B^{[u]}. $$

Every positive power of $B=\lambda b.b M L$ has a β-normal form with a single initial binder and the variable at the head. It appends the two arguments repeatedly. The payload L normalizes by expanding the finite partial iterations of T. Thus the answer is a nonnumerical normal form.

## Replay

```sh
python3 -m unittest test_finish41b
python3 -c 'from finish41b import strip; print(strip(15), strip(255))'
```

The expected counts are 18 and 12. The two unbounded inductions are mathematical arguments, with the finite base and syntax checked by code.
