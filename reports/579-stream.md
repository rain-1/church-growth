# 579. Beneath the two lambdas of the 75-bit tree

[Source and weak-head proof](575-root.md) · [Period finder and beta checks](../stream579.py) · [The 79-bit calculation that suggested the method](578-branch.md)

Use the original tree, with a free Church input $N=C_n$, ordinary β conversion and **full** normal order. Keep the distinction between $f^{[k]}x$ (iteration), $x\,a^k$ (trailing arguments) and $a_k$ (k copies of a associated to the left).

~~~text
V n = n (λg x.g (x S K) (g (λa.a x))) n n
L x = x S K              D x a = a x
S x y z = x z (y z)      K x y = x
I x = x                  Z x y = y
~~~

[575](575-root.md) determined the whole weak-head domain. We can now give the **full-normalization domain for every input**.

| Inputs | Full normalization |
|---|---|
| 0 through 3 | Yes |
| $n\equiv4\pmod5$ | Yes |
| $n\equiv10\pmod{20}$, $n\ge30$ | Yes |
| $n\equiv15\pmod{20}$ | No, arbitrarily many leading lambdas |
| All other inputs | No weak head |

The new results here concern inputs three and four and the family $15\bmod20$.

**Can we select a program by changing just the input?** No. Compare two readings of this exact source. The [external readout](573-vertex.md) takes vertex n of the expanded tree on input n and can obtain any closed term. The ordinary root never returns even $\lambda x.x x$. No encoding of the input alone can change the range of the root. The [90-bit source](552-fold.md) remains our shortest direct construction. The general minimum remains [between 42 and 90 bits](574-choices.md).

## Two enormous numerals are hidden in the answer at three

Let $t_1=3$, $t_{i+1}=3^{t_i}$. Define $H=t_{28}$, $A=t_5$, $E=a_{(A+H-2)/2}$ where $a_1=27,\ a_{i+1}=t_{a_i+1}$ and $R x=x(x(x(K x)))$. The full normal form, expanding the closed abbreviations in normal form, is
$$
\boxed{\lambda x.x\ (K C_E)\ R\ R\ R\ C_E}.
$$
The two occurrences of $C_E$ are actual subterms in the expanded answer.

Put $N=C_3$, $d=D N$, $v=D d$, $u x=x N(K x)$, $s=N(D v)$. Here $s x=x\,v^3$. The leftmost seeds $L^i N$ at $i=1,2,3$ are $T=\lambda a b.b(a b)$, $K Z$, I. With $L(D T)=I$, the left half of the tree reduces to
$$
(N I (N(D(K Z))))\, (N I (N(D^2 T)))=I.
$$
The right half has $L(D N)=R$, $L R=S$, $L v=u$. Thus the result is $N S (N(D R))\, b$ with $b=u^{[3]}s$. On a free argument x the S rule gives
$$
x\ (b x)\ R\ R\ R\ ((b x)(x(b x))).
$$

It remains to compute b. Since $d d=N N=C_{27}$ and $d C_m=C_{3^m}$, the **iterate** $d^{[i]}d$ is $C_{t_{i+1}}$ for $i\ge1$. The even **left-associated strings** obey
$$
d_{2j}=C_{a_j},\qquad d_{2j+2}=C_{a_j} d d=d^{[a_j]}d=C_{t_{a_j+1}}.
$$
In particular $d_4=C_H$. Also $v x=x d$. This makes a short route through the first u step.
$$
\begin{aligned}
u s &= N v v v(K s) = d_4\,v(K s) \\
    &= C_H v(K s) = (K s)\,d^H = s\,d^{H-1}\\
    &= d\,v^3\,d^{H-2}.
\end{aligned}
$$

Here $N v v$ is $v^{[3]}v=v d d d=d_4$. For the remaining block,
$$
d v v v=N d v v=v N N N v=N d N N v=N N N N N v=C_A v.
$$
So $u s=C_A v\, d^{H-2}=d_{A+H-2}=C_E$. Indeed $C_A v$ takes the first d and appends A copies to it. The length is even since A and H are odd. Finally any positive Church m satisfies $C_m(K z)=K z$. Hence $u C_E=K C_E$, $u(K C_E)=K(K C_E)$ and $b=K(K C_E)$. Substitution gives the stated normal form. At input four direct normalization gives $\lambda a b.b\, Z^4$.

## Opening the last two binders

Let $n\equiv15\bmod20$, $p=(n-1)/2$, $j=p+4$. [The odd case in 575](575-root.md#odd-n) reaches the sibling of height $j+1$ seeded at $D I$, with Z and then the remaining outer siblings. Put
$$
B x y z=x(y z),\quad P=D B,\quad J x y=x x.
$$
Two L steps from $D I$ give B and $L B=B$. In particular the left edge here starts
$$
N B\ (N P)\ A_1\ A_2\ \cdots,
$$
where $A_i$ is the sibling of height i with initial seed P for $1\le i\le6$. This much room exists even at $n=15$ since $j+1\ge12$. There are $n-1$ arguments after $N P$, counting both internal and external operands. Supply fresh variables for the final two missing arguments. By the B rule $N B f x_1\ldots x_{n+1}=f(x_1\ldots x_{n+1})$ the body begins with
$$
(N P)(A_1 A_2 A_3\cdots)=(A_1 A_2 A_3\cdots)\,B^n .
$$
**All** the siblings and the fresh variables are inside those parentheses. The B's come last. In [578](578-branch.md) the extra seeds separate the siblings and change which arguments get erased.

### One sibling hides the next

Here $L P=J$. Thus $A_1=N J t$ with $t=N(D P)$, so $t x=x P^n$. Since $J t=K(t t)$ and $J(K z)=K z$,
$$
A_1=K(t t)=K P_{2n}.
$$
The second sibling disappears. The third is about to be forced. To see it, [search for a repeated normal form](../stream579.py) in the string of P's. The first repeat is $P_9=P_{13}$, proved by direct β normalization of both sides. Right application to P propagates that equality to all subsequent lengths. Here $2n\equiv2\bmod4$, so $P_{2n}=P_{10}$. Reducing on four fresh arguments gives
$$
P_{10}\,a\,b\,c\,d=a\,B\,(b c d).
$$
Hence the demanded operator is $A_3$, with B and the single argument $A_4 A_5 A_6$ ahead of the remaining suffix.

### What the third sibling contains

The first four leaves suffice. Since $L P=J$, $L J=S S$, $L(S S)=I$ and $L(D J)=\Delta=\lambda x.x x$, their balanced product is
$$
\big(N I\ (N(D(S S)))\big)
\big(N\Delta\ (N(D^2 J))\big).
$$
The first pair applies its next operand to n copies of $S S$. In the second pair write $w=N(D^2 J)$, so $w x=x(D J)^n$. The first self-application gives
$$
w w=(D J)_{2n},\qquad (D J)(D J)=J J,\qquad J J\to_\beta \lambda y.J J .
$$
The last equality is a literal unfolding up to renaming. It exposes arbitrarily many leading lambdas, and any finite list of arguments leaves this property intact. In particular all remaining self-applications preserve it. This proves it for the first four leaves, then $A_3$, then the entire body. It even survives the two fresh variables we supplied. The original root therefore has no full normal form on **any** input in this residue.

## What this tells us about universality

The strict Church outputs of V are particularly sparse. The only one is the tower at input **two** in [575](575-root.md#the-exceptional-tower-at-input-two). At three the operator builds an even more elaborate numerical expression internally but returns a one-binder expression. The infinite families that do normalize return $\lambda u v.v Z^n$. We can therefore have a complete external enumeration at internal vertices and a bounded strict numerical record at the root.

The [79-bit variation](578-branch.md) shows that a long jump is possible. Its choice still depends only on a few residues once the repeated left steps reach a cycle. The next design question is whether a jump can leave a second counter available to the selected subtree. A useful early test is to mark each sibling separately and record which one becomes the operator and which arguments it receives. The checks below use this test under the two leading lambdas.

Run **python3 -B root575.py** and **python3 -B stream579.py**. The second program checks the open reductions, detects the P period, verifies the entire marked sibling stack on four inputs and checks the four-leaf trap up to the self-unfolding. The index arithmetic, stream argument and tower recurrences are mathematical proofs with these executable checks. The code never constructs either enormous Church normal form. No claim is made here about other 75-bit sources.


Run the combined checks for reports 575–579 with **python3 -B -m unittest -v test_selection579**. The [replay](579-replay.txt) also includes the previous enumeration and compiler regressions.
