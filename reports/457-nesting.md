# 457. Four bits shorter by iterating the entire operator

A closed 65-bit term beats the 69-bit witness in [454](454-feedback.md) and hence both 61-bit terms in [383](383-triple.md). Another four bits buy a second jump. Neither reaches the wiki's 70-bit term compared in 454.

Use full β-normalization without η and count bits of the unshared BLC syntax tree. Application associates left. Write $C_n=\lambda f x.f^{[n]}x$, with square brackets denoting iteration. Define

$$
 M=C_2,\quad T=\lambda g f y.y\,g\,f\,M,\quad U=\lambda x.x\,T\,x,\quad Y=U\,U.
$$

The trick is to keep the long iterate of Y intact and apply U to it. One copy of the iterate consumes T to generate an even larger numeral. The other supplies the function for that numeral to iterate. This happens again with each additional right nesting.

~~~text
65   (λx.x (x (x x))) U
01000110011001101000010110000000010101101110110000001110011101010

69   (λx.x (x (x (x x)))) U
010001100110011001101000010110000000010101101110110000001110011101010
~~~

## An exact size for every depth

Let $F_j=(\lambda x.x^{[j]}(x\,x))U$ for $j\ge1$. Its cost is $57+4j$ bits. We use the notation and numerical lemma of [454](454-feedback.md). Namely $E(x)=2^x$, $a_1=2$, $a_{i+1}=E(a_i)$, and $H(n)$ is the numeral index of $C_n T M M M$. Set
$$
 J=E^{[2]}\circ H,\quad Q(n)=H(J^{[n-2]}(a_{18})),\quad t=Q(2).
$$
For $n\ge2$ that lemma gives $Y C_n=_\beta C_{Q(n)}$, $H(2)=a_{13}$ and $H(n+1)\ge E^{[3]}(H(n))$. In particular $Q(n)>n$. We need the extra observation
$$
 Y T=_\beta Y M=C_t.
$$
Indeed $Y\to^* T A M$ with $R=T T M$, $A=T R$. Thus $Y T\to^* T A M M$ by the rule of T. This is also a reduct of $Y M$.

**Theorem.** For $c_1=t$ and $c_{j+1}=c_j Q^{[c_j]}(2)$, the full normal form of $F_j$ has length $4+148 c_j$.

First $F_1\to^* U Y\to Y T Y=_\beta C_t Y$. The [checker](../feedback65.py) also replays 92 head steps from the literal to the spine of 18 copies of M followed by $T,M,M,M,Y$. Assuming $F_j=_\beta C_m Y$ with $m=c_j$ gives

$$
 F_{j+1}=_\beta U F_j
 =_\beta (Y^{[m]}T)(C_m Y)
 =_\beta C_{Q^{[m]}(2)}(C_m Y)
 =_\beta C_{m Q^{[m]}(2)} Y.
$$

The last step composes an m-fold iterate with itself the specified number of times. No η is needed. Now $C_m Y\to^*\lambda q.Y^{[m]}q$. Since $Y z\to^* z A M M$, this gives a single lambda whose body is q followed by m copies of the argument list $A,M,M$. The normal forms

$$
 R'=\lambda y.y T M M,\qquad A'=\lambda f y.y R' f M
$$

have lengths 79 and 110. Each list contributes $110+16+16+6=148$ bits, while the binder and q together cost four. All payloads are closed. This constructs a finite β-normal form for each j, so confluence and standardization justify the calculation also for full normal order.

## Both comparisons

The index of the 69-bit numeral from 454 is $E^{[2]}(Q^{[t-1]}(b))$, with $b=E(H(a_{17}))<t$. The growth bound on H and strict increase of J give $Q(n+1)\ge E^{[3]}(Q(n))$. Hence
$$
 c_2=t\,Q^{[t-1]}(t)>E^{[2]}(Q^{[t-1]}(b)).
$$
The last Q application alone supplies the three exponentials, as its two input indices differ by at least one. Our 65-bit output therefore beats the length of the old numeral, which costs five bits per unit plus six. The new 69-bit term improves on this since $c_3>c_2$.

For an upper comparison use the wiki 70-bit term of 454. There its normal form is $C_{G^{[2]}(2)}$, with increasing G, $G(2)>3$ and $G(3)=w^{[4]}(2)$, where $w(n)=h_1^{[2^n]}(2)$ and $h_1(n)\ge E^{[2]}(Q(n))$. In particular
$$
 w(n)>4+148 n Q^{[n]}(2)\quad(n\ge2).
$$
Indeed n applications already reach at least $r=Q^{[n]}(2)>n$. One more gives at least $2^r>4+148r^2$ since $r\ge32$, and $2^n\ge n+1$. Thus $w(2)>t$, $w^{[2]}(2)>c_2$, and $w^{[3]}(2)>4+148 c_3$. This uses the increasing right side of the displayed bound. Even the intermediate value $G(3)$ exceeds both normal-form lengths. These are comparisons of explicit witnesses only.

## Replay

~~~sh
python3 -BO feedback65.py
python3 -BO -m unittest test_feedback65 test_feedback69
~~~

The checks cover the literal sources, seed, open β identities, and direct normalization under the binder for one, two, three and five blocks. The proof for all counts and the inequalities are mathematical arguments.
