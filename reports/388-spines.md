# 388. The 47-bit term beats all 28 normalizers in a 48-bit family

[385](385-melo.md) verifies the main 51-bit comparisons in Lean. The wider results below are handwritten.

**The 48-bit search.** Permute the three leaves in the body of the [48-bit wiki term](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions) and vary both the inner and outer parentheses. There are 84 sources. Exactly 28 normalize. The unique largest output comes from the original wiki arrangement, yet it is smaller than an **intermediate numeral index** in the [47-bit wiki term](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions).

The 47-bit term also suggests a productive exchange. Moving an application from the outside of the program to the inside of its repeated operation costs zero bits. In the family below this **strictly increases the output each time**. The resulting 51-bit source beats the 51-bit arrangement with the 47-bit kernel, which itself beats [Melo's 49-bit term](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions). The comparison orders an infinite family exactly, including fourteen sources from 47 through 59 bits.

Use full β-normalization under binders without η, with unshared BLC syntax trees. Application associates left. Write $C_n=\lambda f x.f^{[n]}x$, $M=C_2$ and $N(t)$ for the full normal-form bit length of t when defined. A numeral $C_p$ costs $5p+6$. For positive a and b, $C_a C_b$ reduces to $C_{b^a}$.

## One operation in two places

For $r\ge1$ put

$$
 R_r=\lambda g y.(y^{[r]}g)M,\qquad
 W(r,s)=(\lambda p.(p^{[s+1-r]}(p p))p)R_r
 \qquad(1\le r\le s+1).
$$

Brackets mean nested application, so $y^{[2]}g=y(y g)$. The kernel costs $25+4r$ bits. The entire program costs $43+4s$ bits independently of r. At each fixed s the largest member has $r=s+1$, putting every optional application inside the kernel. Its outer body is simply $p p p$.

~~~text
47   W(2,1)   (λp.p p p)     (λg y.y(y g) M)
51   W(2,2)   (λp.p (p p) p) (λg y.y(y g) M)
51   W(3,2)   (λp.p p p)     (λg y.y(y(y g)) M)
55   W(4,3)   (λp.p p p)     (λg y.y(y(y(y g))) M)
59   W(5,4)   (λp.p p p)     (λg y.y(y(y(y(y g)))) M)
~~~

The BLC literals in this order are

~~~text
01000101101010000001011001101100000011100111010
010001011001101010000001011001101100000011100111010
010001011010100000010110011001101100000011100111010
0100010110101000000101100110011001101100000011100111010
01000101101010000001011001100110011001101100000011100111010
~~~

For the references, take $H=\lambda x.x M x$, $T=R_1$ and

~~~text
48   (λh.h h h h h) H                    010001010101101010101000010110000001110011101010
49   (λp.p p) (λx.x (x T))              0100011010000110011000000101101100000011100111010
~~~

Write $N_{48}$ and $N_{49}$ for these two lengths and $N_{r,s}=N(W(r,s))$. The full order is

$$
\begin{aligned}
N_{1,1}&< N_{48}< N_{2,1}<N_{49}=N_{1,2}<N_{2,2}<N_{3,2}\\
       &<N_{1,3}<N_{2,3}<N_{3,3}<N_{4,3}\\
       &<N_{1,4}<N_{2,4}<N_{3,4}<N_{4,4}<N_{5,4}.
\end{aligned}
$$

The sources are a family of lower bounds. This result leaves unrestricted BBλ values and historical priority open.

## A pair of applications returns to numbers

Fix r and leave it off R. Write

$$
 Y_i=R^{[i]} M,\qquad U=R R,\qquad V_j=R^{[j]}U.
$$

On arguments $x\ge2$ the operation $Y_i$ represents $F_{r,i}$, in the sense that $Y_i C_x$ reduces to $C_{F_{r,i}(x)}$, where

$$
 F_{r,0}(x)=x^2,\qquad F_{r,i+1}(x)=F_{r,i}^{[x^r]}(2).
$$

Indeed $R f C_x$ reduces to $(C_x^{[r]}f) M$ and then to $f^{[x^r]} M$. Each new copy of $C_x$ multiplies the number of copies of f by x. This proves the claim by induction from $M C_x$.

The application $U C_x$ gives $Y_{x^r}$, a **function**. Another U returns to a numeral. For $i\ge1$ we have

$$
 Y_i R\to_\beta^*Y_{i+r-1} M,\qquad
 U Y_i\to_\beta^* (Y_i^{[r]}R) M .
$$

In the second expression use the first identity on the innermost application. There are $r-1$ further applications of $Y_i$ and one final argument M. Consequently $U(U C_x)\to_\beta^* C_{A_r(x)}$ with

$$
 A_r(x)=2^{F_{r,i}^{[r-1]}(F_{r,i+r-1}(2))},\qquad i=x^r.
$$

In particular $A_1(x)=2^{F_{1,x}(2)}$ and $A_2(x)=2^{F_{2,x^2}^{[5]}(2)}$. The five in the latter formula consists of four applications in $F_{2,i+1}(2)$ plus one.

Now restrict to even $x\ge2$. The numerical functions of $V_j$ for $j\ge1$ are

$$
 D_{r,1}(x)=A_r^{[x^r/2]}(2),\qquad
 D_{r,j+1}(x)=D_{r,j}^{[x^r]}(2).
$$

The first follows by grouping the $x^r$ applications of U in pairs. All A values are even, so all subsequent iterations are valid. Finally $V_j R\to_\beta^* V_{j+r-1} M$ for every $j\ge0$, including $U R\to_\beta^* V_{r-1} M$. This proves the exact answer

$$
 \boxed{W(r,s)\to_\beta^* C_{D_{r,s}(2)}.}
$$

In particular the 47-bit index is $A_2(A_2(2))$. For the 49-bit source let $p=\lambda x.x(x T)$ and use $r=1$. Then $p p\to_\beta^*(p T)(p T T)$, $p T\to_\beta^*V_1$, and $V_1 T\to_\beta^*V_1 M$. This gives $V_1(V_1 M)$, also the computation of $W(1,2)$. The feedback count in its expression $A_1^{[A_1(2)/2]}(2)$ is half a tower of six twos.

## Why the exchange wins and the next size still matters

The functions $F_{r,i}$ strictly increase with x and with i and dominate squaring. For the step in i, the first $x-1$ iterations from two already pass x by repeated squaring, leaving at least one further application. They are nondecreasing with r by comparing paired iterations. Hence $A_r(x)$ strictly increases with x and r, using the strict increase of $i=x^r$. All $D_{r,s}$ strictly increase with even x and with r. For s equal to one, both the iteration count and the increasing function grow. Induction does the same for higher s. This proves the exchange at every fixed size, with **no upper restriction on r**.

In fact the whole family is ordered **first by s, then by r**, with no cutoff on either parameter. Write $G_i=F_{1,i}$, $A=A_1$ and $d_s=D_{1,s}$. We first prove the estimate

$$
 \boxed{D_{r,s}(x)<d_s^{[2]}(x)\quad\text{for all even } x\ge2,\ x\ge r.}
$$

The restriction $x\ge r$ matters because the target input is two and r can be arbitrarily large. We will use the outermost iteration to handle that restriction.

**Bounding the finite levels.** For all $x\ge2$ we have $F_{r,i}(x)\le G_{3i+r}(x)$. The base case follows from $G_r\ge G_0$. For the induction step put $p=3i+r+1$. Then

$$
 G_{p+2}(x)=G_p^{[z]}(2),\qquad z=G_{p+1}^{[x-1]}(2)\ge x^r.
$$

At two $z\ge2^r$ since $G_{k+1}(2)=G_k(G_k(2))\ge G_k(2)^2$. Each increment of x at least squares z. This covers $(x+1)^r$ since $x^2\ge x+1$. As $G_p\ge G_{3i+r}$, the induction step follows.

For $i=x^r$ put $q=3i+4r-3$. The exponent in $A_r(x)$ is at most $G_q^{[r]}(2)\le G_{q+2}(2)$ by the same calculation at two. Thus $A_r(x)\le A(3x^r+4r)$. Also $G_x(2)\ge(x+2)^2$ by induction from $G_0(2)=4$. On $x\ge r$ we therefore have

$$
 A(x)\ge 2^{(x+2)^2}>8x^r+4r,\qquad A_r(x)< A(A(x)).
$$

Indeed $x^r\le2^{x^2}$ and $r\le x^r$.

**Bounding the loops.** On even inputs all $d_s(x)\ge A(x)$. For $d_1$, the first $x/2-1$ iterations advance by at least two each and reach x. The successor case has x iterations available. The comparison of A functions applies only from r onwards, so first raise the starting argument of the smaller loop from two to x. Then spend at most x extra calls of A to start from two on the larger side. This gives

$$
 D_{r,1}(x)\le A_r^{[x^r/2]}(x)
 \le A^{[x^r+x]}(2)
 <A^{[d_1(x)/2]}(2)=d_1^{[2]}(x).
$$

If the boxed claim holds at s, then the same argument gives

$$
 D_{r,s+1}(x)\le D_{r,s}^{[x^r]}(x)
 \le d_s^{[2x^r+x]}(2)
 <d_s^{[d_{s+1}(x)]}(2)=d_{s+1}^{[2]}(x).
$$

All intermediate inputs in the paired comparison are at least x.

**Returning to two.** For $s=1$ the allowed $r\le2$ already gives $D_{r,1}(2)<d_1^{[2]}(2)=d_2(2)$. For $s\ge2$ open one outer loop. Raise its starting argument to the even integer $2r$, then use the boxed comparison. We get

$$
 \begin{aligned}
 D_{r,s}(2)
 &\le D_{r,s-1}^{[2^r]}(2r)\\
 &\le d_{s-1}^{[2^{r+1}+2r]}(2)\\
 &< d_{s-1}^{[d_s(2)]}(2)=d_{s+1}(2).
 \end{aligned}
$$

The spare calls exist since $d_1(2)>32$ and $d_{s+1}(2)=d_s(d_s(2))>2d_s(2)$, giving $d_s(2)>2^{s+4}>2^{r+1}+2r$ for $r\le s+1$. Thus even the largest member of one size is smaller than the smallest member four bits later.

## The 48-bit family and a correction

Form every binary application tree of five h leaves under $\lambda h$ and apply it to $\lambda x.B$, where B is any bracketing of any permutation of $x,x,M$. This gives fourteen shapes times six bodies. Four bodies fail for every shape.

| B | Reason |
|---|---|
| $x x M$ | Applying the builder to any nonempty tree t of builders leaves $t t$ at the head. |
| $M x x$ | The same operation leaves $t(t t)$ at the head. |
| $x(M x)$ | Allow the additional tree constructor $M t$. The head always has at least one operand from this class. The builder gives $t(M t)$, and $M t u$ gives $t(t u)$. |
| $M(x x)$ | With two arguments the builder gives $t t(t t u)$. With one it gives $\lambda z.t t(t t z)$, exposing the same infinite computation under a binder. |

In each case the indicated head reduction can be repeated after decomposing the next tree into its head and operands. In the last case a nontrivial pure tree with one more argument always has at least two arguments at the builder and reconstitutes this condition. These computations exclude full normal forms by normal-order normalization.

For $B=x M x$ use H. Here a correction to the original argument of [Lambweh note 136](https://github.com/rain-1/lambweh/blob/master/reports/136-five-copies.md) matters. The number of copies in the composition is **a product**. Put

$$
 f(t)=t^{2^t},\qquad a_k=f^{[k]}(2),\qquad g(k)=k\,a_k.
$$

Let $P_k=\lambda x.H^{[k]}x$. For $k\ge1$ we have

$$
 H H\to_\beta^* P_{16},\qquad
 H P_k\to_\beta^* P_k M P_k\to_\beta^* C_{a_k}P_k
 \to_\beta^* P_{k a_k}.
$$

Indeed $H C_t\to_\beta^*C_{f(t)}$. Applying $C_a$ to $P_k$ composes $x\mapsto H^{[k]}x$ with itself a times. For example $C_3(C_2 H)$ gives six copies of H as a unary operation. The earlier exponentiation rule would count eight in that test. Exponentiation applies when both operands are numerals, whereas $P_k$ already takes H as its fixed operation.

Give a single leaf exponent 1 and rank $-1$. Every other tree X reduces to $P_{e(X)}$ with $e(X)=g^{[r(X)]}(16)$. The application rule is $r(XY)=e(X)+r(Y)$. This follows from the two reductions and $P_a Y\to_\beta^* H^{[a]}Y$. It is strictly increasing in both subtree exponents. Also $e(XY)>e(X)+e(Y)$ since $g(k)\ge k+2$ on $k\ge16$ and a right leaf starts at 16 after one application. Thus $r((XY)Z)>r(X(YZ))$ and rotating left strictly increases the final exponent in any context. The unique maximum has all applications associated left. With j leaves its exponents satisfy

$$
 k_2=16,\qquad k_{j+1}=g^{[k_j-1]}(16).
$$

The full normal form of $P_k$ is $\lambda x.T_k$, where $T_0=x$, $T_{i+1}=T_i M T_i$. The head remains a variable. Each body length doubles and gains 20, giving $22\cdot2^k-18$ bits including the outer binder.

### The other normalizing builder

For $B=x(x M)$ write $J=\lambda x.x(x M)$ and $b(t)=2^{t^2}$. Every tree reduces to a numeral $C_a$ or to a unary power $Q_i=\lambda x.J^{[i]}x$ (use J itself for the leaf). The rules follow by composing at the displayed argument types.

$$
\begin{array}{ll}
 C_a C_c\to^* C_{c^a}, & C_a Q_i\to^* Q_{ai},\\
 Q_i C_a\to^* C_{b^{[i]}(a)}, & Q_i Q_j\to^* C_{b^{[i+2j-1]}(2)} .
\end{array}
$$

In particular $J Q_j\to^*Q_j(Q_j M)$ accounts for $2j$ applications. A unary power has the same length $22\cdot2^i-18$ as before, since its body again duplicates the preceding tree and inserts one M.

Write $L_i=F_{2,i}$, so $L_1(x)=2^{2^{x^2}}$. If x bounds both child indices and $x\ge4$, all four output indices are at most $L_2(x)$. Indeed $ai,c^a\le x^x\le L_1(x)$ and $b(t)\le L_1(t)$. The two iterations of b in the table use at most $3x\le x^2$ steps from two, or at most x steps from $a\le x$. In the latter case the first x steps from two reach x. Thus four applications give an upper bound $L_2^{[4]}(4)$.

We have $f(t)\ge 2^{2^t}\ge t^2$, hence $f(f(t))\ge L_1(t)$ and $g(x)\ge 2x^2$. Therefore $g(g(x))\ge L_1^{[x^2]}(2)=L_2(x)$. The J indices are at most $g^{[8]}(4)<k_3$, so their lengths fall strictly below the H maximum. This completes the 84-source classification.

### Where the winner sits

On $t\ge2$, $f(t)\le 2^{t 2^t}\le L_1(t)$ and $g(t)\le a_t^2\le L_1(a_t)\le L_2(t)$. Therefore $k_{j+1}\le L_3(k_j)$ since $L_2(2)\ge16$. It follows that

$$
 k_5\le L_3^{[3]}(16)<L_3^{[4]}(2)=L_4(2).
$$

Since $22\cdot2^k-18<L_1(k)$ for $k\ge16$, we obtain

$$
 N_{48}<L_4^{[2]}(2)<2^{L_4^{[5]}(2)}=A_2(2)<D_{2,1}(2).
$$

In the other direction $D_{1,1}(2)=A_1(2)$ is a tower of six twos. Already $g(16)$ exceeds that index because $f(t)\ge2^t$. Thus $N_{1,1}<N_{48}$, completing the stated order.

## Replay and limits

Run `python3 -BO small_spines.py` from the repository root. The [checker](../small_spines.py) uses the [closed-head reducer](../verify_61.py). It generates all 84 sources, verifies their budgets and rotation paths, tests the product law against closed β-reductions, and checks the fourteen launches, the 49-bit identity and finite samples of both clock identities. It prints each BLC literal. The unbounded inductions, divergences and comparisons above are mathematical arguments. The search covers only the specified templates.
