# 385. Two extra bits buy a tower as tall as Melo's answer

**Lean result.** Let $N$ be the full normal-form length in BLC bits of [Gustavo Melo's 49-bit program](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions). Set $E(x)=2^x$ and denote iteration by square brackets. We found two 51-bit programs with full normal-form lengths B and C such that

$$
 \boxed{ E^{[N]}(N)<B<C. }
$$

All three normal forms are literal Church numerals. This comparison uses the actual program in [Tromp's analysis](https://tromp.github.io/blog/2026/01/28/largest-number-revised), independently of any fast-growing hierarchy estimate. [389](389-census.md) explains why two extra bits are necessary within a specified class. We have no unrestricted minimality or priority result.

## The programs

Use full β-normalization without η and count the unshared BLC syntax tree. Application associates left. Expand the definitions in place, writing $C_n=\lambda f x.f^{[n]}x$.

~~~text
M = C₂
T = λg y. y g M
P = λg y. y (y g) M
Q = λg y. y (y (y g)) M

47    (λp.p p p) P
49    (λu.u u) (λx.x (x T))
51 B  (λp.p (p p) p) P
51 C  (λp.p p p) Q
~~~

The last two are

~~~text
010001011001101010000001011001101100000011100111010
010001011010100000010110011001101100000011100111010
~~~

We can spend four bits on the **outside** of the 47-bit program or on the **inside**. Both ways give an enormous improvement. The inside copy wins. A copy of y changes the number of times an operation runs at every level of the computation.

## Why pairing works

Let $R_r=\lambda g y.(y^{[r]}g) M$, so $T,P,Q$ have $r=1,2,3$. Set $Y_i=R_r^{[i]} M$, $U=R_r R_r$. On $x\ge2$,

$$
 Y_i C_x\to^* C_{F_{r,i}(x)},\qquad
 F_{r,0}(x)=x^2,\quad F_{r,i+1}(x)=F_{r,i}^{[x^r]}(2).
$$

Indeed $C_2 C_x$ squares x and $R_r f C_x$ applies f exactly $x^r$ times to M. The latter follows since $C_x^{[r]}f$, on a supplied argument, iterates f $x^r$ times. Induction gives termination and the literal answers.

Now $U C_x$ reduces to $Y_{x^r}$. To get back a numeral, call U again. Since $Y_i R_r\to^*Y_{i+r-1} M$ for $i\ge1$, the inner application of $Y_i$ in $U Y_i\to^*(Y_i^{[r]} R_r) M$ supplies a numeral. There are $r-1$ further applications of $Y_i$, followed by an argument M that exponentiates the result with base two. Thus

$$
 U(U C_x)\to^* C_{A_r(x)},\qquad
 A_r(x)=2^{F_{r,i}^{[r-1]}(F_{r,i+r-1}(2))},\quad i=x^r.
$$

Put $D=A_1$, $V=R_r U$. The paired calculation gives, for even $x\ge2$,

$$
 V C_x\to^* C_{L_r(x)},\qquad L_r(x)=A_r^{[x^r/2]}(2).
$$

The result is even again. In the proof this follows from a positive exponent. We can safely feed each result into the next call.

## Two rounds to catch up, two more for the gap

The 49-bit source opens to $M U M U M$ at $r=1$. The first three terms give $C_{D(2)}$. The remaining arguments therefore give $C_p$ for

$$
 p=D^{[D(2)/2]}(2),\qquad N=5p+6.
$$

B opens at $r=2$ to $V P\to^*P V M\to^* V^{[4]} M$. Its index is $L_2^{[4]}(2)$. C opens at $r=3$ to $R_3 V M\to^*V^{[8]} M$, with V now built from Q. Its index is $L_3^{[8]}(2)$.

All rows increase strictly with the argument and with the row number. They grow weakly with r. For the row step, each iteration from two advances by at least one, so even the first $x-1$ iterations pass x. Comparing paired iterates proves the other monotonicities. In particular $F_{r,j}(2)\ge j+4$, giving $A_r(x)\ge 2^{x+4}$. It follows that $D(2)\ge64$, $p\ge 24$, and $L_2(2)\ge D(2)$. The second call therefore has at least $D(2)/2$ iterations of an operation at least as large as D. It reaches an index $y\ge p$.

The third call has $y^2/2\ge 2N$ iterations since $p\ge24$. Spend N of them on reaching N from two. Each of the next N gives at least a base-two exponentiation. The fourth call increases the index strictly. Finally $L_3\ge L_2$ on the even inputs, and the extra four iterations at r equal to three give the strict comparison between B and C.

## An infinite extension

[Church/Melo.lean](../Church/Melo.lean) uses $b=r-1$. Its theorem `certified` proves that $(\lambda p.p\,p\,p) R_{i+2}$ is closed, has exactly $47+4i$ bits and normalizes to a literal Church numeral, with strictly increasing indices for all $i\ge0$. The key is to iterate V itself at the next level. Each level repeats the previous function $x^r$ times from two. See [388](388-spines.md) for the full derivation and a wider handwritten ordering, including all ways of splitting the extra copies between the two positions.

[The joint theorem](../Church/Melo.lean#L466) gives both wiki terms, the two 51-bit programs, and the 55- and 59-bit extensions with their literals. The [saved transcript](audit385/core.txt) records the Lean statements, axiom checks and independent Nanoda replay. The existence of directed paths to closed β-normal forms suffices by the standard normalization and uniqueness theorems. Neither the number of β-steps nor an unrestricted Busy Beaver maximum is being certified.

~~~sh
bash replay-lean.sh
python3 -BO small_spines.py
~~~

The second command checks the finite openings separately. The formal proof does not run the enormous numerical iterations. An early proof used conversion on a closed power, causing overflow in the independent checker. The final version proves the iteration comparison and the last of four calls for arbitrary functions first, then specializes them. No increase to the checker's numerical limits or axiom list is required.
