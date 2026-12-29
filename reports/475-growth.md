# 475. Two 57-bit divergers without an exact loop

[Rows 27 and 29](../results/orders60.tsv) have no full β-normal form. In both, a family of subterms reproduces indefinitely. The first proof needs two lower bounds and the second needs a word that gets longer at each turn.

Use full β-reduction without η. Write applications left to right, $M=\lambda f z.f(f z)$, $L=\lambda x.x T x$ and brackets for iteration. Both sources open in three steps,

$$
 (\lambda x.x x)L\to L L\to L T L\to T T T L .
$$

Every binder in these terms uses its argument. Thus an infinite reduction, even deep inside the term, excludes a full normal form by the [non-erasing lemma in 460](460-descent.md). Both sources do expose a lambda.

## Row 27, rule 47. Two parameters stay large enough

~~~text
T = λg f y.f g (M y)
010001101000010110000000010111011100100000111001110101010
~~~

Define
$$
 X_j=T^{[j]}T,\qquad P(v)=\lambda z.v(M z),\qquad U_{i,j}=P^{[i]}(X_j)
$$
using fresh binders. We have $X_0=T$, $U_{0,j}=X_j$. For $j>0$ the two basic steps are

$$
 X_j v\to^*P(v X_{j-1}),\qquad
 U_{i,j} v\to^*P(v^{[2^i]}X_{j-1}).
$$

For the second, each outer P puts one M on v. Applying the resulting operation to $X_{j-1}$ gives the indicated number of calls by repeated squaring.

**Lemma.** For $k>0$ and $l\ge0$, one application of $X_k$ to $X_l$ gives a pair $U_{b,c}$ with $b,c\ge1$. Two or more applications give $b\ge1,c\ge2$.

Induct on k. For $l=0$ the first call gives $P(T X_{k-1})=U_{1,k}$. More generally whenever $c>0$,

$$
 X_k U_{b,c}\to^*P^{[2]}(X_{k-1}^{[2^b]}X_{c-1}).
$$

This formula covers the first call for $l>0$ by setting $b=0,c=l$. At $k=1$ the inner answer is $X_{c-1+2^b}$, whose index is at least one, or at least two when $b>0$. For $k>1$ use the induction hypothesis on $k-1$ with a positive count, at least two when $b>0$. In each case the outer P layers make the first coordinate positive. Repeating the argument proves the lemma.

**Reproduction.** Consider any
$$
 U_{i,j} U_{m,n},\qquad i,m\ge1,\quad j,n\ge2.
$$
It reaches $P(U_{m,n}^{[2^i]}X_{j-1})$. The innermost application gives $P(X_{j-1}^{[2^m]}X_{n-1})$, a pair in the same range by the lemma. At least one of the $2^i$ calls remains. Its application to that pair is a fresh instance of the original family. This constructs an infinite internal reduction.

To check entry, $L T\to X_1 T\to^* U_{1,1}$. The literal opening $T T T L$ therefore reaches

$$
 U_{1,1} L\to^* P(L(L T))\to^* P(U_{1,2} U_{1,1})
 \to^* P^{[2]}(U_{1,1}^{[2]}X_1).
$$

Here $U_{1,1}T\to^* U_{1,2}$ and $U_{1,1}X_1\to^* U_{3,2}$ by the same formulas. Now $U_{1,1} U_{3,2}\to^* P(U_{3,2}^{[2]}X_0)$ and $U_{3,2} X_0\to^* U_{1,9}$. This exposes **$U_{3,2}U_{1,9}$**, as required.

## Row 29, rule 97. The extra letter

~~~text
T = λg f y.M y (g f)
010001101000010110000000010100000111001110101001111010110
~~~

Here use unary constructors $A(x)=T x$ and $B(x)=\lambda z.z(z x)$ for fresh z. A word of constructors acts from right to left, so $ABx=A(B(x))$. Parenthesized words are applied as lambda terms. Direct contractions give

$$
 (Ax)y\to^*B(x y),\qquad (Bx)y\to y(y x).
$$

Write $s\leadsto t$ when s reduces to a term containing t, allowing the entire result. For the argument we track just one subterm at a time. Put
$$
 X=A^2 T,\qquad P=A^2 B X,\qquad Y(x)=A B^2 A x .
$$

First, for every x,

$$
 (B X)(B x)\leadsto x(B Y(x)).
$$

Indeed $X v\to^* B^2 A v$, so $(B x) X\to X(X x)\to^*B^2Y(x)$. The original application therefore reaches $(B x)(B^2 Y(x))$. This contains after one step $(B^2 Y(x))x$, which gives $x(x(B Y(x)))$.

Now set $x_n=A^n B^2 P$ for $n\ge1$. We get
$$
 P(B x_n)\leadsto (B X)(B x_n)\leadsto x_n(B Y(x_n)).
$$
The first step uses the two A layers in P. Peel the n layers in $x_n$ in exactly the same way. With $y=Y(x_n)$ the next subterms are

$$
 (B^2 P)(B y)\leadsto (B y)(B P)\leadsto
 (B P)y\leadsto y P\leadsto (B^2 A x_n) P
 \leadsto P(B A x_n).
$$

This last term is precisely $P(B x_{n+1})$. The index grows by one independently of its initial size.

Finally $T T T L\to^* L(L(A T))$. Put $x=A B X$. Then $L(A T)\to^* B x$, since $(A T) T$ gives $B(A T)$ and $(A T)((A T)(A T))$ gives $B(A(B X))$. Consequently
$$
 L(B x)\to^* (A^2 x)(B x)\leadsto (B X)(B x)
 \leadsto x(B Y(x))\leadsto (B X)(B Y(x)).
$$
But $A x=P$, so $Y(x)=A B^2 P=x_1$. The last expression already enters the reproduction argument at its second step. This completes the infinite reduction.

## Replay

~~~sh
python3 -BO last57.py
~~~

The [checker](../last57.py) reads both original sources, checks the common launch and the operator equations, tests the doubling formula at small parameters and verifies the main word substitutions with a free variable. The arbitrary-index inductions, entry arguments and the non-erasing reasoning are handwritten. The other five rows in this group [do normalize](474-lengths.md).
