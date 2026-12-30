# 567. The programmable tape diverges from input six

[Checker](../direct567.py) · [The sixteen-leaf compiler and the reverse fold](564-synthesis.md)

Use untyped β reduction and stop at the first exposed lambda. Let $C_n=\lambda f x.f^{[n]}x$, $I=\lambda x.x$ and $K=\lambda a b.a$.

~~~text
Y = λa b c.b c (a c)
G = Y K
U = λn.n (λg t x.g (g t Y) (x K)) I n n

0001010101100000000101111001011110110000000010111010011110100110000011000101010
~~~

**Theorem.** The 79-bit program $U\,C_n$ has a full normal form exactly for $0\le n\le5$. Its leaves with freely chosen parentheses can describe any closed term. The actual association forces divergence from six, even at weak head. With $E(t)=\lambda u.t$ for fresh u, the entire full normal-order behaviour is as follows.

| n | β-normal form | BLC bits |
|---:|---|---:|
| 0 | I | 4 |
| 1 | $\lambda m a.m\,a\,(\lambda b.a)$ | 18 |
| 2 | $E^{[3]}(K)$ | 13 |
| 3 | $E(K)$ | 9 |
| 4 | $E^{[65529]}(Y)$ | **131,081** |
| 5 | $E^{[2]}(K)$ | 11 |
| 6 and above | No weak head | — |

The spike at four is a particularly clean example of why an early jump in normal form size need not predict future growth.

## Seven leaves decide the entire tail

By [564](564-synthesis.md), the unrolled application begins $C_n\,Y\,G\,Y\,I\,Y\,G\,Y$ at every input from seven. We can ignore all later arguments. Set $Z=Y^{[n-6]}G$, $D_i=Y^{[i]} Z$, $B=G\,Y=C_2$, $A=D_2 Y$. The prefix becomes
$$
D_6\,Y\,I\,Y\,G\,Y
=_\beta D_5\,I\,Y\,Y\,G\,Y
=_\beta D_4\,Y\,G\,Y\,B
=_\beta D_3\,G\,Y\,B\,B
=_\beta G\,Y\,A\,B\,B
=_\beta A\,(A\,B)\,B.
$$
Here $G\,u\,v=u\,v\,(K\,v)$. Write $R=Z\,B$ and $P=A\,B\,B$. Then
$$
A\,(A\,B)\,B
=_\beta D_1\,(A\,B)\,B\,P
=_\beta P\,R\,P,\qquad
P=_\beta D_1\,B\,B\,(B\,B)=_\beta C_4\,R\,C_4.
$$

Put $H=K$ at seven. For $n\ge8$ put $H=Y^{[n-8]}G$, which itself has the form $Y\,M$ for some M, since $G=Y\,K$. In either case $Z=Y\,(Y\,H)$. Thus
$$
R\,u=u\,(u\,(Y\,H\,u)).
$$
In particular $P=R^{[4]}C_4$ exposes $R^{[2]}C_4$ at its head with further arguments. Set $X=Y\,H\,C_4$. We have
$$
X\,t=t^{[4]}(H\,t),\qquad
(R\,C_4)\,t=C_4\,(C_4\,X)\,t=X^{[16]}t.
$$
Taking $D=Y\,H\,(R\,C_4)$ gives
$$
D\,t=X^{[16]}t\,(H\,t),\qquad
R^{[2]}C_4=(R\,C_4)((R\,C_4)D)=X^{[32]}D .
$$
For the head argument below choose literal representatives $X=\lambda t.t^{[4]}(H\,t)$ and $D=\lambda t.X^{[16]}t\,(H\,t)$, obtained by β conversion.

## The protected arguments

First suppose $H=Y\,M$, with M completely arbitrary. Generate terms p by the grammar
$$
p ::= X\mid D\mid H\,p\mid p\,p .
$$
Every application of two such terms diverges even with arbitrary trailing arguments. Peel applications from the operator, keeping the next grammatical argument a. The three possible head transitions are

* $X\,a\to a\,(a\,(a\,(a\,(H\,a))))$.
* $D\,a\to X^{[16]}a\,(H\,a)$.
* $H\,b\,a\to^* b\,a\,(M\,a)$.

In each case there is a new application of two grammatical terms at the head. In the last case the untrusted argument $M\,a$ is strictly behind it. Each transition costs a positive number of head contractions. This proves divergence of $X^{[32]}D$.

## The erasing boundary at seven

When $H=K$ the last rule fails. Use a different grammar. A good term is one that in finitely many weak-head steps reaches X, D, or a head application $p\,q$ with p and q good and any number of further arguments. This is the least inductively generated class, with finite witnesses. Reaching an application allows stopping before a redex is fired.

Again start with two good terms applied to one another. Follow the operator witness. If it ends in an application, descend into its operator witness until X or D is exposed. Finiteness ensures this descent stops. With good first argument a, $D\,a$ immediately produces another protected application. For $X\,a$ we need $a\,(a\,(a\,(K\,a)))$ to be good. It suffices that $a\,(K\,a)$ is good.

* If the witness for a exposes an application of two good terms, the extra argument can simply trail behind it.
* If a exposes X, then $a\,(K\,a)\to^* X\,(K\,a)\to^* a$, since the outermost $K\,a$ ignores everything else.
* If a exposes D, then $a\,(K\,a)\to^* X^{[16]}(K\,a)\,(K\,(K\,a))$. The innermost $X\,(K\,a)$ has a finite witness via a. The other fifteen applications therefore give the required protected pair with a trailing argument.

Each new witness is finite, built from the given witness for a. Every round fires at least one head redex. This settles seven too. Confluence and weak-head standardization transfer the divergence through the preliminary β conversions.

## The small cases and exact threshold

Run `python3 -B direct567.py`. The checker executes the literal program with a call-by-name closure machine for inputs zero through five, reaching lambdas after 14, 33, 70, 257, 1,814 and 1,190 machine transitions. These are machine transitions including lookup and application decomposition.

At six it constructs all 64 leaves directly and contracts the initial numeral on Y and G. Using the four head rules for Y, G, I and K, with each saturated call counted once, it reaches the prefix

~~~text
Y Y G Y K Y G Y I Y G
~~~

after 1,491 calls. This is precisely the [reverse fold trap](564-synthesis.md#why-ordinary-evaluation-can-still-fail). The checker replays that reduction too. The residual head is a tree over $T=Y\,Y\,Y$ with two arguments, diverging by $T\,a\,b\to^* b\,(a\,b)\,(a\,(a\,b))$.

## Why four is so much larger than five

For zero, one, two, three and five the checker normalizes the unrolled expressions directly. At four, contract the first numeral on Y and G, then take saturated head calls to Y, G, I and K. The checker stops after 146 such calls at a K with just one pending argument. This is the outermost unused binder. Read the remaining expression down its **right** spine. It is a sequence of operators applied to a final Y. All those operators can be read using only $G\,Y=C_2$ and K.

Use two kinds of arithmetic value, a numeral $C_i$ and an eraser operator $E_j=\lambda x.E^{[j]}(x)$ for positive indices. K itself is $E_1$. The only products needed within the operators are
$$
C_i\,C_j=_\beta C_{j^i},\qquad C_i\,E_j=_\beta E_{ij}.
$$
The second identity follows by adding j unused binders on each of i iterations. The checker verifies the tags at every application and obtains the following eraser counts, including the first K.

~~~text
1  8  16  32  64  128  256  512  1024  2048  4096  8192  16384  32768
~~~

Their sum is $1+2^{16}-8=65529$. Each unused lambda adds two bits to the 23 bits of Y. This gives the literal size in the table without expanding the long prefix. Conversion to the displayed normal forms implies termination of full normal order by confluence and standardization.

The small checks and open identities are executable. Both grammar inductions are handwritten. [Combined replay](562-replay.txt)
