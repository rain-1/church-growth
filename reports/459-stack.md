# 459. A 75-bit program beats a clock as tall as the previous answer

Let $N$ be the full normal-form length of the [wiki's 74-bit program](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions). Set the number of copies of its clock variable to N, one for **every bit of its own answer**. The resulting source costs $62+4N$ bits and makes $2\uparrow\uparrow N$ feedback calls. The following **75-bit** source still has a larger answer.

~~~text
K = λg a b y.y g a b y
M = λf x.f (f x)

R = (λm.m (m (λx.x (x m))) K) M
    (λ1(1(λ1(12)))(λλλλ14321))(λλ2(21))
010001011001100001100110110000000000101010110111101110110100000011100111010
~~~

This is the fourfold construction of [384](384-shared.md) with one occurrence of g removed. Its answer also exceeds all thirteen numerical three-argument sources of at most 75 bits in the restricted grammar of [382](382-interleave.md). **The wiki's 76- and 77-bit programs both beat R.** The proof is handwritten. Neither optimality nor priority is established.

## Four applications, four different roles

Use full β-normalization without η and count unshared BLC. All outputs below are literal Church numerals $C_p$ costing $5p+6$ bits. Application associates left. Square brackets count iterations.

At $m=M=C_2$, put $F(x)=x(x M)$. Then $R$ reduces to $F^{[4]}K$. Write $X=F(K)$, $Y=F(X)$, $Z=F(Y)$ so that $R$ reduces to $Z(Z M)$. Each application doubles the preceding construction and supplies one argument. That argument plays a different role every time.

On integers from two put $g(x)=x^2$, $Af=f^{[2]}$ and use the operators of [380](380-below.md),

$$
 (V_0(B)f)(x)=(B^{[2^x]}f)(x),\qquad
 (V_1(B)f)(x)=((V_0^{[x]} B)f)(x).
$$

The functions considered are strictly increasing and at least successor. Operators preserve pointwise order and satisfy $Bf\ge f$. Both transformations preserve this class, increase the supplied operator weakly, and preserve operator order. For $V_0$ increase the iteration count and final argument together, then use the same argument for $V_1$ on operators. Define

$$
 B=V_0(A),\qquad W=V_1(A),\qquad U=V_1(W).
$$

In particular $(Bf)(x)=f^{[2^{2^x}]}(x)$. The term $K M$ acts as $V_0$ since $K M\,b\,f\,C_x$ opens to $C_x M\,b\,f\,C_x$, with $C_x M$ reducing to $C_{2^x}$. Then $X=K(K M)$ acts as $V_1$. Its last argument iterates $K M$ exactly x times. This gives the entire interpretation by finite iteration.

| Expression | Role of M | Result |
|---|---|---|
| $X=K(K M)$ | seed of the transformation | $V_1$ |
| $Y=X(X M)$ | operator $A$ | $U$ |
| $Z=Y(Y M)$ | function $g$ | $r=U^{[2]}g$ |
| $Z(Z M)$ | integer 2 | $p=r(r(2))$ |

Each higher-order assertion concerns application to represented arguments. Thus the last row gives a reduction to $C_p$.

## Bounding a whole feedback family

For $j\ge1$ let $D_j$ have the following form, with j occurrences of m **before** the inner abstraction.

~~~text
Dⱼ = (λm.m … m (λx.x (λg f y.y g f m) m) m) M
~~~

Write $a_1=2$, $a_{i+1}=2^{a_i}$, $E(x)=2^x$. The leading left-associated clock gives $C_{a_j}$ since $C_u C_v$ reduces to $C_{v^u}$ at positive indices. Hence $D_j$ applies $S=\lambda x.x\,(\lambda g f y.y\,g\,f\,M)\,M$ exactly $a_j$ times to M. The sources $D_2,D_3$ are the 70- and 74-bit entries. [454](454-feedback.md) computes the action of two successive S calls. In its notation

$$
\begin{aligned}
 (\Phi_0 f)(x)&=f^{[2^x]}(2), &
 (\Phi_{i+1}f)(x)&=(\Phi_i^{[x]}f)(2),\\
 H(n)&=(\Phi_{n-1}g)(2), &
 J&=E\circ H\circ E,\\
 \psi(x)&=J^{[2^{x-1}]}(2), &
 h_1(x)&=(\Phi_0^{[x-2]}\psi)(2),\\
 h_{i+1}(x)&=(\Phi_i^{[x-1]}h_i)(2), &
 G(n)&=h_{n-1}(2).
\end{aligned}
$$

Thus $D_j$ returns index $G^{[a_j/2]}(2)$. We use the bounds from 454 that $G(2)\ge16$, $G(n+1)\ge G(n)^2$ and $\psi,h_i\ge g$. In particular $G$ is increasing and $G(n)\ge n^2$. The functions $\psi,h_i$ increase since the iterates defining them increase at two. In comparing $\Phi_i$ with an upper operator it suffices to compare one iterate at a time using monotonicity on the upper side.

**Three applications of W cover G.** First $\Phi_i f\le V_0^{[i+1]}(A)f$ on increasing $f\ge g$. At zero use the larger count and starting point in B. At a successor replace the x repetitions by $2^x$ and raise the final point from 2 to x. All the intermediate functions on the lower side are increasing and at least g by [383](383-triple.md). It follows that $H(n)\le (Wg)(n)$.

Put $w=Wg\ge Bg\ge E$. Then $J\le w^{[3]}$, and $3\cdot 2^{x-1}\le2^{2^x}$ gives

$$
 \psi\le Bw\le W^{[2]}g .
$$

Next $h_i\le\Phi_i\psi$ for $i\ge1$. At one allow two more iterations. At a successor replace $h_i$ by $\Phi_i\psi$ in the $x-1$ iterations, obtaining x. Here $\Phi_i$ preserves order on increasing functions by induction from its definition. Consequently

$$
 G(n)\le(\Phi_{n-1}\psi)(2)\le(W\psi)(n)\le(W^{[3]}g)(n).
$$

## Spending the surplus

Write $L_i=W^{[i]}g$. Since $V_0(C)\ge C^{[4]}$ and $U\ge V_0^{[2]}W$, we have $U\ge W^{[16]}$. In particular $p>L_5(2)$. The useful feature of $W\ge B$ is

$$
 L_{i+1}(x)\ge L_i^{[E(E(x))]}(x).
$$

Put $t=G^{[8]}(2)$, so $N=5t+6$. We have $L_3\ge G,E$. Spend three of the sixteen available applications of $L_4$ inside $L_5(2)$.

1. $v=L_4(2)\ge G^{[16]}(2)\ge t^2>N$ since $t\ge16$.
2. $z=L_4(v)\ge E^{[v]}(2)=a_{v+1}>a_N$.
3. $L_4(z)\ge G^{[E(E(z))]}(z)>G^{[a_N/2]}(2)$.

This proves the claim for every $1\le j\le N$. In particular the 78- and 82-bit continuations of this *specific recipe* lose. The wiki uses a different 82-bit construction.

## Where the improvement stops

In the notation of [382](382-interleave.md) the earlier 75-bit grammar has maximum three-argument index $Y_1(2)=L_1(2)$. We have

$$
 Y_2(2)=(Ug)(2)<p<Y_3(2)<Y_3(3).
$$

Indeed $U\ge A$ strictly increases each function. For the upper bound $p\le (Ur)(2)=(U^{[3]}g)(2)$, while $Y_3(2)=(V_1(U)g)(2)\ge(U^{[16]}g)(2)$. The last strict comparison follows by raising the seed. Report 382 identifies $Y_3(3)$ with the 77-bit answer and proves it smaller than the 76-bit answer.

Run `python3 -BO stack75.py` to check [the literals and finite β launches](../stack75.py). The five launches take 9, 45, 28, 9 and 3 contractions in source-size order using the specified stops. The check leaves the numerical inequalities to the argument above.
