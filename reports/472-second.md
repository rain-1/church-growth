# 472. Seven 57-bit candidates, two ways to forget a variable

All seven [rows 9–15](../results/orders60.tsv) have a full β-normal form shorter than [w218](383-triple.md). Five yield exact syntax-tree node counts without keeping any variable names during readback. The other two generate very long compositions. We prove a general theorem on nested operators that compose on the left.

Application associates to the left. We score the unshared BLC syntax after full β-normalization without η. Write $M=\lambda f x.f(f x)$ and start with

$$
 T=\lambda g f y.\,\text{body},\qquad X=\lambda x.x(x T),\qquad P=(\lambda x.x x)X .
$$

Write $D=T T,\ A=T D,\ B=A T$. All seven sources reduce to $A B$ in five β-steps, using $X T\to A$ twice.

| Row | Rule | Body of T | Result |
|---:|---:|---|---:|
| 9 | 107 | $M f (g y)$ | 3,225 nodes |
| 10 | 111 | $M(g y f)$ | 247-bit node count |
| 11 | 113 | $M(g y)f$ | 4,495,746,316 nodes |
| 12 | 114 | $M g y f$ | 36,554,797,186,356,257 nodes |
| 13 | 115 | $M(g(f y))$ | seven levels of words |
| 14 | 116 | $M(g f y)$ | 14,095,752,504,880,279 nodes |
| 15 | 118 | $M(g f)y$ | one level of words |

## Ignoring all rigid identities

In full normal order, once a lambda has no waiting arguments, read its body with the bound variable replaced by a fresh rigid symbol. This particular occurrence can never receive a value later. Every rigid head is inert, and its waiting arguments have to normalize separately. Thus we can **use the same symbol at every depth** for the purpose of counting syntax nodes.

More precisely, map any free rigid variables to one constant. Bound variables in pending lambda bodies retain their distinct de Bruijn indices. This mapping commutes with substitution for a bound variable, preserves the head action and preserves the number of waiting arguments at a rigid head. Hence every finite readback derivation lifts to every choice of original names by induction on that derivation. At a lambda add one node. At a rigid head with k arguments add $1+k$ to the sum of their counts. Calls made on the same mapped term can share one answer even if different free occurrences represented different variables in the original terms. Every occurrence still contributes to the sum. A budget exit gives no information.

The [checker](../second57.py) uses a table of interned terms, memoizing substitutions and completed counts. Row 10 gives exactly

~~~text
162601910323100428017422801909662157222284162458182675819093342295872945629
~~~

nodes. The BLC bit count is not recoverable in general from this quotient. For a closed normal form with n nodes every de Bruijn index is at most n, so $n(n+1)$ is a safe upper bound. These five BLC lengths are below $2^{495}$.

## A calculus for nested words

Take a nonempty composition of letters, with a one-letter word denoting its letter and longer words denoting $\lambda z.a_1(a_2(\cdots(a_k z)))$. Use $\circ$ for composition. The available letters are

* rigid heads with already normal arguments, including a single free variable,
* M,
* $L(F)=\lambda v w.F(v w)$ for any word F from an earlier level.

Assign ranks zero to rigid letters, one to M, and $1+\operatorname{rank}(F)$ to $L(F)$. A word takes the maximum of its letter ranks. Count one symbol per letter, including those nested inside L. Count a rigid letter as one symbol regardless of the size of its arguments.

**Word theorem.** Every such word normalizes, at every finite rank. Application of words also normalizes.

To read a word of positive rank r, expose its body at a fresh variable z. For a single M or L letter this just opens its defining lambda. At rank zero a single rigid letter is returned directly. This convention avoids η-expanding any rigid letter. Work from right to left starting with the word z. Every partial result is a word of rank at most $r-1$.

* M squares the current word V by composition. This duplicates its letter sequence.
* $L(F)$ prepends F to V. Both words have rank at most $r-1$.
* A rigid head first requires the normal form of V, available by induction at rank $r-1$. Append this answer as an argument to the rigid head to obtain a new rigid letter.

Opening compositions and flattening them uses only substitution under binders. Apply the induction hypothesis to the final word and close the binder. At rank zero, longer rigid words simply form a nested sequence of neutral applications to z. This proves normalization. For an application of words, start with the operand instead of z and use the same three rules, allowing the maximum of the operand rank and the decreased operator rank throughout. A lone rigid operator just normalizes its operand.

### A bound independent of the rigid payloads

Let the input have at most n symbols and at most b nodes in each rigid letter, $n,b\ge1$. We bound the output node count by $b F_r(n)$, where

$$
 F_0(n)=4(n+1),\quad K=(n+1)2^n,\qquad
 F_r(n)=(F_{r-1}(K)+2)^{n+2}\quad(r\ge1).
$$

At rank zero count the letters, applications and optional binder directly. Otherwise, squaring at most n times and prepending at most n symbols altogether never exceeds K current symbols. A rigid application with current payload bound c costs at most $c+1+c F_{r-1}(K)$ nodes. Thus at most n such applications, a final readback and the binder fit the bound. The factorization by b is important. Increasing an opaque argument's size does not increase the word rank or number of letters.

For $a_1=2,\ a_{i+1}=2^{a_i}$, if $n\le a_k$ and $k\ge3$, then $F_r(n)\le a_{k+2+4r}$. At zero use $4(n+1)\le a_{k+2}$. At a successor $K\le a_{k+2}$, so the induction gives $F_{r-1}(K)\le t=a_{k+4r}$. Then $(t+2)^{n+2}\le 2^{2^t}$ since $(t+2)\log_2(t+2)<2^t$ for $t\ge16$.

## Row 13. Squaring lifts the word one level

Here $T g f y=M(g(f y))$. Put

$$
 J(v)=M\circ y\circ v,\qquad U(q)=L(M\circ q\circ M\circ q).
$$

The two key reductions are $T y v\to^* J(v)$ and $D f v\to^* U(f v)$. Indeed $D f v$ gives $M(T(f v))$, and opening the square gives

$$
 \lambda a b.M((f v)(M((f v)(a b)))).
$$

This is exactly $U(f v)$ after opening the composition inside L. All equations below may use β-conversion to a common reduct. Since $A h y\to^*M(D(h y))$,

$$
 B y v =_\beta U(J(U(J(v)))),\qquad
 P =_\beta \lambda y z. (U\circ U\circ J\circ U\circ J)^{[2]}(z).
$$

The superscript here counts two iterations of the operation on words. Starting from z, J adds two symbols and U sends n to $2n+3$. The answer has 469 symbols, including six nested L layers above M, so its rank is at most seven.

## Row 15. Four squares make a million copies

Here $T g f y=M(g f)y$, so $T g f=_\beta M(g f)$ because the latter already reduces to a lambda. Consequently $D x=_\beta M(T x)$ and

$$
 D x=_\beta M\circ x\circ M\circ x,\qquad
 B=_\beta M(M D),\qquad P=_\beta M(M(T B)).
$$

Therefore $B x$ applies D four times to x and P applies $T B$ four times to its input, with $T B x=_\beta M(B x)$. Starting with the word y, each D duplicates the word after prepending M. Each enclosing M duplicates it without the prefix. Four groups of four D calls followed by one M give 3,078,076 symbols, including $2^{20}$ copies of y. The resulting word, under the outer y binder, has rank one.

## Comparison and checks

In both cases $n\le a_5,\ b=1,\ r\le7$. Thus both normal forms have at most $a_{35}+2$ nodes with outer binders included, and fewer than $a_{37}$ bits. By [454](454-feedback.md), the first block of w218 produces the index $H(a_{18})$ with $H(2)=a_{13}$ and at least three extra tower levels per successor from there. Already $H(11)>a_{37}$.

~~~sh
python3 -BO second57.py
python3 -BO second57.py --all > /tmp/quotient57.tsv
~~~

The first command checks the seven original sources, the common five-step reduction, exact counts for five terms, the word launches with free variables and the two symbol counts. The second runs the quotient on the entire 352-row table, printing only successful readbacks. The word theorem and the comparison are handwritten.
