# 454. A 69-bit candidate between the 61- and 70-bit programs

This candidate **beats both 61-bit programs of [383](383-triple.md)** but falls short of the [wiki's 70-bit program](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions). A single additional argument in a generated operator matters. Stripping it would give a very different calculation.

Use full β-normalization without η and unshared BLC syntax. Application associates left. Write $M=C_2=\lambda f x.f(f x)$ and $T=\lambda g f y.y g f M$. The candidate uses one occurrence of T.

~~~text
U = λx.x T x
B = (λx.x x (x (x x))) U

010001011010011001101000010110000000010101101110110000001110011101010
~~~

The two comparison terms by Gustavo Melo, 50_ft_lock and Sam Bolsover use one-based de Bruijn notation. The 5 refers to the outermost binder.

~~~text
70   (λ11(λ1(λλλ1325)2)1)(λλ2(21))
74   (λ111(λ1(λλλ1325)2)1)(λλ2(21))
~~~

## A common numerical operator

Write $E(x)=2^x$ and $a_1=2,a_{j+1}=E(a_j)$. Use the exact block interpretation from 383, with square brackets indicating iteration,

$$
 g(x)=x^2,\quad (\Phi_0 h)(x)=h^{[2^x]}(2),\quad
 (\Phi_{i+1}h)(x)=(\Phi_i^{[x]}h)(2),\quad H(n)=(\Phi_{n-1}g)(2).
$$

On represented numerical functions the term $P_i=T^{[i+1]} M$ acts as $\Phi_i$. Indeed $P_0 h C_x=C_x M h M$ uses $2^x$ iterations of h from two. Each subsequent $P_{i+1} h C_x=C_x P_i h M$ performs x iterations of the previous transformation followed by evaluation at two. In particular $C_n T M M M$ gives $C_{H(n)}$ for positive n. Every equality here uses β alone.

Use functions h on integers from two with $h(x)\ge x^2$. The transformations $\Phi_i$ preserve this bound, with $(\Phi_i h)(2)\ge h(2)^2$ by 383. We will also use $\Phi_i h(x)\ge E(x)$. At zero this follows from repeated squaring. At a successor, the x applications square the old value at two each time. In fact
$$
 (\Phi_i h)(2)\ge E^{[3]}(h(2))
$$
whenever $h\ge E$ as well. At zero this follows by applying h four times from two. At a successor it follows by two uses of the preceding transformation. Thus $H(n+1)\ge E^{[3]}(H(n))$ since $\Phi_{n-1}g\ge E$. Also $H(2)=(\Phi_0 g)^{[4]}(2)=a_{13}$ because $\Phi_0 g=E^{[3]}$.

## What the smaller source constructs

Let $S=\lambda x.x T M$, $R=T T M$, $A=T R$, $Y=U U$. The distinguishing equations are
$$
 S x=x T M,\qquad R x=x T M M .
$$
The [checker](../feedback69.py) replays 119 literal head contractions from B to the left spine
$$
 [M^{\times18},T,M,M,M,Y,A,M,M].
$$
The initial numeral is $C_{a_{18}}$. Thus B reduces to $Y^{[t]} A\,M\,M$ with $t=H(a_{18})$. Also $Y\to^* T A M$ in 24 head contractions, so $Y x=x A M M$.

Put $J=E^{[2]}\circ H$. If $B_i=P_i M$, then $R C_n=B_{n-1}$ and $R^{[2]} C_n=C_{J(n)}$ for $n\ge2$. Indeed $B_i T M M=P_i M M M M$ for $i\ge1$ by the rule $T p M T=T p M M$. Next
$$
 A f M=R^{[2]}f\,M,\qquad R(A f)=R^{[2]}f\,M\,M\,M,
 \qquad R A=R^{[2]}M\,M\,M.
$$
The last identity uses $R T=R M$. Consequently $R A=C_{a_{17}}$ and $Y A=R^{[2]} A\,M\,M=C_b$ for $b=E(H(a_{17}))$.

To compute $Y C_n=A^{[n]}M\,M$, first peel the outer A using the first identity above. Each remaining A disappears via
$$
 R^{[2]}(A f)=R^{[2]}f\, M\,M\,M\,T\,M\,M .
$$
This gives $R^{[2]} M$ followed by $n-1$ copies of the six-argument block and one last M. The first six arguments give $B_{a_{18}-1}$ because $E^{[3]}(J(2))=a_{18}$. The block sends $B_{i-1}$ to $B_{J(i)-1}$. The last M reads off the index H at the current i. Thus
$$
 Q(n)=H(J^{[n-2]}(a_{18})),\qquad
 Y C_n=C_{Q(n)},\qquad
 B=C_{E^{[2]}(Q^{[t-1]}(b))}.
$$
These finite iteration formulas prove full normalization.

By 383 the stronger 61-bit program has length $(47\cdot3^q-39)/2$ for $q=J^{[3]}(a_{18})$. We have $Q(n)>n$ for $n\ge2$ and $Q(b)>q$ since $b>5$. So the 69-bit numeral index alone exceeds the length of that tree, using $2^{2^q}>24\cdot3^q$ for $q\ge6$.

## Why the 70-bit program still wins

The 70- and 74-bit terms reduce to $S^{[4]} M$ and $S^{[16]} M$. To evaluate $S^{[2]} C_n=P_{n-1} T M$, put $L=P_0 T$. We have $L x=x M T M$, so $L C_x=P_{2^x-1}$ and $L P_i=P_i M M M=C_{E(H(i+1))}$ for $i\ge1$. Thus two L applications on a numeral give the numerical function $Z=E\circ H\circ E$. The term $P_0(P_0 T)$ represents
$$
 \psi(x)=Z^{[2^{x-1}]}(2),
$$
because $P_0 L C_x$ iterates L an even $2^x$ times from M. The usual typed iteration can now start. For $i\ge1$, $P_i T$ represents $h_i$ given by
$$
 h_1(x)=(\Phi_0^{[x-2]}\psi)(2),\qquad
 h_{i+1}(x)=(\Phi_i^{[x-1]} h_i)(2).
$$
Indeed $P_{i+1} T C_x=P_i^{[x]}T\,M$. For $i=0$ we spend two iterations to reach $\psi$ and thereafter one to reach $h_i$. The function $\psi$ dominates squaring by the growth of H. Each $h_i$ does too, since the iterates at least square the previous value at two and $\psi(2)\ge16$. Therefore $S^{[2]} C_n$ gives $C_{G(n)}$ with $G(n)=h_{n-1}(2)$. In particular $G(n+1)\ge G(n)^2$ and $G(2)=\psi(2)$.

We can bound the 69-bit index by $G(3)$. First $Z(x)\ge J(x)$ since $E(x)\ge x+1$ and $H(x+1)\ge E(H(x))$. Also $Z(2)=E(H(4))>a_{18}$ from the three-exponential bound twice. Hence $G(2)=Z^{[2]}(2)>t>b$. For $x\ge2$,
$$
 \psi(x)\ge J^{[x-1]}(a_{18})=E^{[2]}(Q(x)).
$$
The iteration count suffices since $2^{x-1}\ge x$. Moreover $h_1(x)\ge\psi(x)$. At two there is equality. For $x\ge3$ let $v=\Phi_0^{[x-3]}\psi$. The first three iterations of v from two reach at least x, since $v(2)\ge16^{2^{x-3}}$. The bound $v(y)\ge\psi(y)$ for every y follows by induction from $\Phi_0 u(y)\ge u(y)$ for increasing $u\ge g$ (spend the first $2^y-1$ iterations reaching y). Hence $h_1(x)=v^{[4]}(2)\ge\psi(x)$.

Finally $G(3)=h_2(2)=(\Phi_1 h_1)(2)=(\Phi_0 h_1)^{[4]}(2)$. The first application already passes t. The second therefore iterates $h_1$ from two more than t times. The first such iteration passes b and the next $t-1$ cover the Q iterations with the two outer exponentiations included. The remaining applications increase the answer. Thus $G(3)$ exceeds the 69-bit index. The same bounds give $G(2)>3$ and $G(n+1)>G(n)$, so both $G^{[2]}(2)$ and $G^{[8]}(2)$ are larger still. All three are literal Church numerals, with BLC size $5n+6$ at index n.

## Replay

~~~sh
python3 -BO feedback69.py
python3 -BO -m unittest test_feedback69
~~~

The finite checks cover the literal launch, the two wiki encodings and open β identities, including the extra M distinguishing R and S. The argument for the large numbers is handwritten. No global maximum is claimed.
