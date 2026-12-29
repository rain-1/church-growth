# 431. Two blocks of 24 and a fixed point of types

**Wrapper 136 remains open.** Here is an exact reduction of its full-normalization problem and an infinite family of smaller pieces that normalize. Another permutation, [140](425-wall.md), has the same cost and a different answer to the guard test.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

Use call by name for weak head and full β-reduction without η for the competition. [427](427-composition.md) proves weak-head termination. Use the same word conventions and rigid-operand obligations as [429](429-separator.md). For baa, $D(U)$ on an argument V now gives $V U U$. A rigid on the left of the word saves its suffix as an operand. It cannot stop that suffix from computing.

## The exact entrance

Put $m=24$, $K=2^m$, $d=D(B)$ and $U=d^{12}$. Use juxtaposition inside words for concatenation. Define

$$
\begin{aligned}
 P&=(B^{25} U B U)^2,\\
 Z(v)&=D^{25}\big(D(v B^{24}) B^{24}\big),\\
 Y(v)&=D\big(Z(v) B^{24}\big) B^{24},\\
 p(v)&=Z(Z(v))=D^{25}(Y(v)).
\end{aligned}
$$

The block P acts on a current word v by $p(v)$. In each half, U appends 24 B's, B wraps the result, the other U appends another 24, and the leading run supplies 25 more boxes.

The finite launch from 427 and its first three scans give the following successive obligations. At a leading N continue with the demand for the suffix on a fresh rigid.

$$
\begin{aligned}
 W_0&=D(D(D(BU)U)U),\\
 W_1&=N [D(D(BU)U) U]^2,\\
 W_2&=N [B^{24}(D(BU) U)^2]^2,\\
 W_3&=D^{24}(D^{24}(N P)P).
\end{aligned}
$$

Opening a string of identical boxes with stored word C appends two C's per box. Thus stripping the outer 24 layers gives $N[D^{24}(N P)P]^K$. Its next suffix scan gives $A_K$ where

$$
 A_0=N,\qquad A_{\ell+1}=p(A_\ell)\,[D^{23}(N P)]^2.
$$

## The odd split

The two runs at the top of $A_{\ell+1}$ have depths 25 and 23. In a scan consisting only of boxes, the order of the payloads reverses and each payload is written twice, with a new leading neutral. For the next 23 rounds neither run exposes its contents early. The number of reversals is odd. The result is

$$
 N (N P)^K [D^2(Y(A_\ell))]^{K/2}.
$$

Now the rightmost segment starts with P. Its boxes first produce $N[D(Y(A_\ell))]^K$. The P then gives

$$
 p\left(N[D(Y(A_\ell))]^K\right).
$$

The other $K-1$ copies of P each act on a rigid with the previous answer saved as an operand. They require $p(N)$ with arbitrary such decorations. The leading neutral also has its own trivial application. Unboxing the displayed demand for 25 rounds gives

$$
 N\left[Y\left(N[D(Y(A_\ell))]^K\right)\right]^{2K}.
$$

This is a genuine reduction in the subscript of A, accompanied by an increase in the surrounding operations. Plain induction on the subscript would have to prove a stronger statement that includes these operations. Even the base demand $p(N)$ goes beyond the fixed-height theorem below.

## A fixed-height theorem

Use sets of open terms modulo β-conversion over an infinite supply of variables. Let $\mathcal N$ consist of terms having a full β-normal form, and let R consist of those whose normal form has a free variable at the head with zero or more arguments and no initial lambda. These notions are invariant under β-conversion. Write $S\to T$ for terms sending each member of S into T by application, and $E(S)=S\to S$.

Whenever R is contained in both S and T and both lie in $\mathcal N$, their arrow is also between R and $\mathcal N$. For the lower inclusion, appending a normalizable argument to a rigid head preserves rigidity. For the upper inclusion test on a fresh variable. If an application to a fresh variable normalizes then so does the function. Indeed its head must become rigid or a lambda. In the first case its operands have to normalize. In the second the fresh variable just renames the opened binder.

For any $f\in E(S)$, the box $D(f)$ belongs to $E(E(S))$, since it sends y to $y\circ f\circ f$. More generally it preserves $S\to T$ for any T. These statements follow by β-reduction.

**Claim.** Take any positive m, a rigid N, $C=B^m$ as a composition, and

$$
 X=D(N C)\circ C
$$

as a composition where the second part abbreviates the m copies. Equivalently $X x=(C x)\circ (N\circ C)\circ (N\circ C)$, writing applications inside parentheses in ordinary lambda notation. Then X preserves $E^2(R)$. Hence $D^h(X)$ preserves $E^{h+2}(R)$ for every h. Any finite composition of these operators at a common h, even with different positive m and different rigid heads, normalizes.

Take $x\in E^2(R)$, $y\in E(R)$ and $z\in R$. Let $f=N\circ C$. Repeated lifting shows that $C y$ normalizes, hence $f y$ and $f(f y)$ are rigid. By the box law,

$$
 X\,x\,y\,z\ \to^*\ f(f y)\big((D^{m-1}(x))^{[2]} z\big).
$$

The operand normalizes because $D^{m-1}(x)$ preserves $E^m(R)$ and every rigid belongs to every such level. So the right side is rigid. This gives exactly the claimed type after testing on z and y. With $m=24,h=25$ the theorem covers $Z(N)$ at level 27.

## A second type by a fixed point

There is another proof with a different carrier. On the interval $[R,\mathcal N]$ of sets, $F(S)=S\to R$ reverses inclusion. Its square is monotone. Let L be the intersection of all S with $F^2(S)\subseteq S$. Monotonicity gives $F^2(L)\subseteq L$, so $F^2(L)$ itself belongs to the defining family. This gives equality. Put $J=F(L)$. Then

$$
 L=J\to R,\quad J=L\to R,\quad L\subseteq J,
$$

the last inclusion because J is another fixed point of the square. Set $Q=J\to L$.

B preserves Q. For $x\in Q$ and $y,z\in J$, $x(x z)\in L$ and $y(x(x z))\in R$. So $B x y\in L$ and $B x\in Q$. Also $N\circ C$ sends J into R. Indeed J is contained in $E(L)$, so repeated lifting makes $C y$ normalizable for $y\in J$. Consequently X preserves Q by its composition formula. For $x\in Q$, $C x\in Q$, and both precomposed copies of $N\circ C$ preserve J. This gives a second carrier $E^h(Q)$ at height h.

Neither proof allows dropping a type level for free. In $Y(N)=D(Z(N) B^{24}) B^{24}$ the operator next to the twenty-four B's has changed. A proof for $Z(N)$ acting repeatedly on its own level supplies no such mixed application rule.

## Replay

~~~sh
python3 -BO remaining49.py
~~~

[The check](../remaining49.py) starts from the BLC string in [the ledger](../results/wrapper-open49.tsv), checks the entrance through the nested 24 boxes, and checks the comb equation and the odd split on smaller even parameters. The 24-layer split is proved by the run recurrence above, without materializing its millions of copies. The semantic theorems are handwritten.
