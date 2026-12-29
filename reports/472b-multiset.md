# 472b. A multiset with one reset settles 57-bit row 5

The fifth [57-bit row](../results/orders60.tsv) normalizes. A finite multiset of natural numbers controls an arbitrarily large stack. One symbol can reset the labels to an enormous value coming from the computation itself. Even allowing for that reset, the full answer is smaller than [49-bit Melo](386-melo.md) and hence smaller than [w218](383-triple.md) by [390](390-level.md).

~~~text
M = λf z.f (f z)
T = λg f y.f M y g
X = λx.x (x T)
(λx.x x) X
010001101000011001100000000101011100000011100111010101110
~~~

Count unshared BLC syntax after full β-normalization without η. Use left association and brackets for iteration. Write $C_n=\lambda f z.f^{[n]}z$ and

$$
 D=T T,\quad A=T D,\quad B=A T,\qquad X_i=T^{[i]} M.
$$

The literal program reaches $A B$ as in [472](472-second.md). This gives $\lambda y.B M y D$. Under the binder, 26 head contractions give

$$
 M M M T M T M T y T D.
$$

Since $M M M$ gives $C_{16}$, the initial three arguments after it give $X_{16} T M\to^*T M M X_{15}\to^*M M X_{15} M$. We are at the following expression.

$$
 C_4\,X_{15}\,M\,T\,y\,T\,D
$$

## A stack of decreasing labels

Keep a numeral $C_n$ for $n\ge2$ at the head. Before the rigid y there are letters $X_i$ and at most one distinguished T. After y there is the fixed ending T, D, with extra $X_i$ possibly inserted just after y. The occurrence of T in that ending will never become active. Think of all these as separate arguments to the head.

A leading $X_0=M$ is consumed by changing n to $2^n$. For a leading $X_i$ with $i>0$ the main identity, with arbitrary operands q and f, is

$$
 C_n X_i q f \to^* q\,M\,M\,X_{i-1}\,[M,X_{i-1}]^{\times(n-2)}\,f\,X_{i-1}.
$$

The square brackets mean a repeated pair of successive arguments. Indeed $X_i v w\to^*v M w X_{i-1}$. Open $X_i^{[n]}q$ with f waiting. At $n=2$ two such actions give the formula. Each additional outer copy uses the previous formula with M for f, then appends $f,X_{i-1}$.

* With $q=X_0$, the prefix $q M M$ gives $C_{16}$. With $q=X_j$, $j>0$, it gives $C_{16} X_{j-1}$. In either case remove labels i and j. Replace i by finitely many strictly smaller labels (zero and $i-1$) and replace j by at most one smaller label. The letter f is retained once, even if it is y or T.
* With $q=T$, consume the distinguished T using $T M M X_{i-1}\to^* M M X_{i-1} M$. The new numeral is $C_4$. The new M and all the other inserted labels are still smaller than i.
* With $q=y$, the answer has rigid head y and only individually normalizable arguments. A leading y immediately after $C_n$ also ends the calculation, by iterating the rigid head n times on the next argument.

Thus each continuing move strictly decreases the multiset of labels in the stack, including those past y, until the possible reset. Equivalently compare their multiplicities lexicographically from the highest label down to zero. No larger label can appear during these moves.

## When T comes first

Initially the distinguished T is followed by y. Apply the main identity once in the initial state. This inserts $X_{14}$ between T and y. Hence whenever T first reaches the front, it has at least one $X_j$ after it before y. Indeed every intermediate move preserving T can only keep this suffix or insert a further $X_{i-1}$ immediately after T.

Now $C_n T X_j\to^* X_{n+j}$. Put $h=n+j$. If the next argument is y, $X_h y v$ gives $y M v X_{h-1}$ and we are done. Otherwise we have

$$
 X_h X_k f\to^* X_k M f X_{h-1}
 \to^* C_4\, f\,[X_{k-1}]\,X_{h-1},
$$

where the bracketed argument occurs only at positive k. This time the label $h-1$ can exceed every previous label. But the distinguished T has disappeared forever, so a second finite multiset descent completes the proof.

## Quantifying the reset

Take a control x of at least 16 bounding n, the number of waiting arguments and every label. The initial control is 16. One continuing move, including a reset, costs at most $x\mapsto 2^x$ in this measure. Indeed at most $2n+2$ letters are inserted and the reset label is below $2x$. Before the terminal move a control x bounds the final unshared length by $1000x^2$. A rigid exit has at most $x+2n+6$ arguments or nested y occurrences, with each closed letter costing at most $68+31x$ bits. To see the letter cost, $X_{i+1}$ opens to $\lambda f z.f M z X_i$ adding 31 bits. The extra outer binder and the applications fit the stated bound.

Define
$$
 u_0(x)=2^x,\qquad u_{i+1}(x)=u_i^{[2x+1]}(x).
$$
A segment of continuing moves without a reset, starting with labels below i, ends with control at most $u_i(x)$. The empty-label case is immediate. With labels at most i, separate the moves removing label i. There are at most x such moves, since none of the others can introduce i. Between them there are at most $x+1$ segments on smaller labels, allowing inert higher labels to remain in place. Apply induction to those segments with that higher suffix ignored in the descent but retained in the size control. Each separating move itself also costs at most one $u_i$.

For a concrete comparison take the rows of [386](386-melo.md),
$$
 G_0(x)=x^2,\qquad G_{j+1}(x)=G_j^{[x]}(2),\qquad F(x)=2^{G_x(2)}.
$$

They increase with argument and row on integers from two. For $x\ge16$, $u_i(x)\le G_{2i+1}(x)$. At zero use $G_1(x)=2^{2^x}$. For the step, the last application of $G_{k+1}$ in $G_{k+2}(x)$ has argument at least $3x+1$ by repeated squaring from two. The first x calls to $G_k$ suffice to reach x, leaving at least $2x+1$ further calls.

In particular a segment starting at control x has bound
$$
 u_{x+1}(x)\le G_{2x+3}(x)\le G_{2x+5}(2)<F^{[2]}(x).
$$
For the middle inequality take $k=2x+3$. Since $G_k(2)>x$ by repeated row increases, $G_{k+2}(2)$ includes at least two calls to $G_k$ from two. For the last use $F(x)>2x+5$.

Two segments and one reset therefore finish at control at most $F^{[5]}(16)$. One further F covers $1000x^2$, and $F(2)>16$. Thus $F^{[7]}(2)$ bounds the full bit length, below even the numeral index of Melo, which uses $F(2)/2$ iterations from two.

## Replay

~~~sh
python3 -BO fifth57.py
~~~

The [checker](../fifth57.py) reads the literal row, verifies the opening under the binder, checks the local rules with free operands and tests the stack identity from $n=2$ through 19. The induction, multiset descent and size bound are handwritten.
