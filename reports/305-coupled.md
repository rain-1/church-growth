# 305. Even and odd clocks in the coupled reset

Take $M=C_n=\lambda f x.f^{[n]}x$, $T_X a b=b X a$ and $X_0=M,\ X_{i+1}=X_i T_{X_i}$. The 33-bit rival

```text
000101100001100000010110111011010
λm.m (λx.x (λa b.b x a)) m
```

returns $X_n$. Use ordinary β reduction without η. A Church success requires a full normal form literally equal to a numeral. Weak head evaluation demands an operator only until it exposes its outer lambda.

**Theorem.** For every $n\ge4$ the third update already diverges at weak head. Further updates and arbitrary extra operands cannot rescue it. At zero the result is $C_0$. At one, two and three it normalizes to other shapes. Its running numerical record is therefore **zero forever**. This extends [the isolated failure at four](141-loop.md) to a full domain calculation. The even inputs need an enlarged multiplication table. For the odd inputs a stack of words proves divergence without computing any table.

## A normalization lemma that changes with parity

Use $A=T_M$, $E_j=A^{[j]}M$, $q=n^n$, $L=n^q$. Composition powers are written in brackets. For $i,j>0$,

$$
E_i u=u M E_{i-1},\qquad E_i E_j=E_{j-1}^{[q]} E_{i-1}.
$$

N below means any numeral of index at least n and the same parity. A block of height zero is N. At positive height h take the bare $E_h$ or its composition power with exponent at least q of the same parity as n. Use the words plain and powered for these two modes.

Let $O_a=E_{2a+1}$. On an even-height block at height $2b$ record half the output height of $O_a$ as $F(a,b)$, distinguishing modes where necessary. A nonzero returned level is powered. In the even case the rules use $F(a,0)=a$. For $b>0$, start at plain level a and iterate row $b-1$ exactly r times. The first call uses plain mode. Subsequent calls on positive levels use powered mode. The count r is q on a plain input and at least L with the parity of n on a powered one.

Indeed $O_a V=(V M)E_{2a}$. The required power law is that $V M$ for a block V at height $2b>0$ becomes $O_{b-1}^{[r]}$. For even n this and the zero diagonal $F(a,a)=0$ are [the parity calculation](140-coupled.md), which uses only evenness, $q=n^n$ and $L=n^q$.

## The even table

In the rest of the table calculation take **even n**. We use the following larger version of [the even strip](298-strip.md). At $a\ge3,b\ge4$ and $4-L\le b-a\le L-3$,
$$
 F(a,b)=
 \begin{cases}
 b-1& b-a\text{ odd},\\
 0& b-a\text{ even}.
 \end{cases}
$$

Row and column one are $F(1,b)=b-1$ for $b>0$ and $F(a,1)=0$. They follow from row zero, the diagonal and alternation as in note 298. Write P for the plain entry and Q for the powered one. Consequently $P(a,2)=\max(a-q,a\bmod2)$, and $Q(a,2)=a\bmod2$ for $a\le L$.

To check the boundary, first restrict both indices to at most L. Induct on $(\max(a,b),\min(a,b))$ in lexicographic order. We include the following rows and columns, for the shown ranges and either mode.

* $F(2,b)$ for $b\ge2$ is $b-1$ for odd $b\le q+1$, and zero otherwise. The first call is $P(b-1,2)$. Up to $b=q+2$ this gives zero or one and the result follows by alternation. Above that value let $u=b-1-q\ge2$. The next call $Q(b-1,u)$ gives zero by the even difference for $u\ge4$, or directly for $u=2$. For $u=3$ it gives two by the column-three rule below. The next two calls give one and zero. Thus for $b>q+2$ zero has been reached after an even number of calls.
* $F(a,3)$ for $a\ge2$ gives zero for odd $a\le q+1$, and two otherwise. Iterate row two starting at a. An initial jump to $a-1$ is followed by zero, and an immediate zero leaves odd many further iterations. The cycle is zero, two.
* $F(3,b)$ for $b\ge4$ gives zero for odd b and $b-1$ otherwise. Start with $P(b-1,3)$. For odd b it gives two, followed by $Q(b-1,2)=0$. For even b it either gives zero directly or gives two, followed by one and zero. Use the diagonal in each case.
* For $a,b\ge4$ the first call $P(b-1,a)$ gives zero at odd difference. At even difference it gives $a-1$, followed by $Q(b-1,a-1)=0$ for $a\ge5$. At $a=4$ the second call can instead give two, then one and zero. Again the total number of steps to reach zero has the required parity.

Beyond the initial square induct on the sum inside the strip. At $a=3$ or $b=4$ the other index cannot exceed L. For $a=4$ and $b=L+1$ the first call uses level $b-1=L$ and gives zero by odd difference. At all larger pairs both required calls, at differences $1-(b-a)$ and for even difference also $-(b-a)$, remain inside the strip because L is even. This proves the claimed formula.

## A coupled pair that forces itself

Set $U=X_1=A^{[n]}$, $B=T_U$, $Z_i=A^{[i]}U$, $J_i=A^{[i]}B$, $w=nq$. For any two of the E, Z, J towers, write $P_i,Q_j$ for their elements at positive indices. Then
$$
P_i Q_j=Q_{j-1}^{[q]}P_{i-1}.
$$
Every positive level is a strict appender. For $j\ge2$ the innermost application is demanded, replacing the pair by $(j-1,i-1)$ while swapping the tower names. In particular two steps lower both indices by two. All such arguments use the [head length lemma](115-spine.md). The swaps begin with a true head contraction. Subsequent forward reductions cannot increase a putative finite head cost, and demanded subcalls cannot cost more than the surrounding call.

For even n the diverging pair of [note 141](141-loop.md) still works. For odd $j\ge3$, $Z_2 Z_j$ forces $Z_{j-1} Z_1=U^{[q]} Z_{j-2}=Z_{w+j-2}$ with a surrounding copy of $Z_{j-1}$. Strip the new pair $(j-1,w+j-2)$ down to $(2,w+1)$ by an even number of swaps. Since w is even, the same rule applies forever.

For $N=C_s$,
$$
 Z_1 N=A^{[v]},\qquad v=n\cdot n^s\ge w,\qquad
 Z_1(A^{[v]})=E_v U=E_n E_{v-1}.
$$
At even n the last result is an even power of $E_{v-3}$. Indeed $E_n E_{v-1}=E_{v-2}^{[q]}E_{n-1}$. Every positive even height acting on a plain odd height gives an even power of some odd height by descent on the pair of heights. At odd height one on the right, the next pair gives $M^{[q]}E_{i-1}$ for even operator height i. At height zero on the left a numeral simply raises the odd operator to a power. Each subsequent copy at positive even height i sees an even power of an odd height, so its first operand applied to M gives N, and the result is $N E_{i-1}$. In particular the final exponent above is even and at least q. Now $Z_1$ on that block gives $N U$, another power of A with an even exponent at least w since the returned numeral has index at least L. The displayed calculation of $E_v U$ only needs that lower bound and parity on v.

Consequently $Z_2^{[2]} N=(Z_1^{[n^s]}M)Z_1=E_h^{[p]} Z_1$ with $h=v-3$ and p positive even. The first call gives $E_h Z_1=E_{h+w-1}$. The second is exactly $F((h-1)/2,(h+w-1)/2)$, with difference $w/2$ even and less than $L-3$. Hence it gives a numeral. The remaining even count stays numerical.

It follows that $Z_3^{[q]} M$ is an even power of $Z_2$. The first step gives $Z_2^{[q]}$ and each further step on an even power gives $N Z_2$. Therefore $Z_4^{[2]} M=(Z_3^{[q]} M)Z_3$ forces $Z_2 Z_3$, which diverges. Every $Z_i^{[2]} M$ with $i\ge4$ diverges by the identity $Z_{i+1}^{[2]} M=(Z_i^{[q]} M)Z_i$.

## Even inputs reach the diverging pair

We have $X_2=J_n$ and $X_3=J_{n-1}^{[q]}J_{n-2} M$. For even n strip the innermost pair to $(3,2)$, then $(1,2)$. The latter gives $J_1^{[q]} B$. Its first step is
$$
J_1 B=B M B=B U M=M U U=Z_{n^2}.
$$
The second step therefore demands
$$
J_1 Z_{n^2}=Z_{n^2-1}^{[q]} B,\qquad
Z_{n^2-1} B=Z_{n^2-2} U M=E_n Z_{n^2-3} M=Z_{n^2-4}^{[q]} E_{n-1} M.
$$
Strip $n-2$ swaps to reach $Z_{n^2-n-2}E_1=M^{[q]} Z_{n^2-n-3}=Z_{n^2-n-3}^{[L]}$ with a surrounding copy of $Z_{n^2-n-2}$. That copy demands the displayed power applied to M, which diverges since $n^2-n-3\ge4$. This proves the even input theorem for the source itself.

## Odd inputs produce a stack that cannot empty

Take odd $n\ge5$ and $m=n^2$. Recall that $B=T_U$, $U=A^{[n]}$, so
$$
(A x)(A y)=y^{[q]} x,\qquad
(A x)(B y)=A^{[m]} y\, x.
$$
The second rule uses $M U y=A^{[m]}y$. Treat A and B as letters placed on the **left** of a word. Juxtaposition within words means nesting, so the word $A B y$ stands for $A(B y)$. There are two classes of words

$$
O ::= B\mid A I,\qquad I ::= A O\mid B I.
$$

Every word ends in a bare B. Count that terminal B as zero, each A as one and each other B as **$m+1$**. Thus O has even weight, I has odd weight, and the weight is positive except at bare B. A nontrivial O always starts with A. For example $J_{n-1}$ has type O, weight $n-1$, and $J_{n-2}$ has type I, weight $n-2$.

Consider the application of a nontrivial O to an I with a stack of further nontrivial O operators waiting to act on the result. The ordinary rules are as follows.

* $(A x)(A y)$ puts $q-1$ copies of y on the stack and proceeds with the pair $(y,x)$. If $y=B$ return $B^{[q]}x$ as an I immediately, putting no operators on the stack.
* $(A x)(B y)$ proceeds with $(A^{[m]}y,x)$ and the same stack. The first word is an O because m is odd.

These are forced transitions on the way to a weak head. All waiting operators begin with A and demand their argument. A returned I serves as operand of the next waiting operator. The special case with $y=B$ is essential because bare B would accept an argument without demanding its head.

In either ordinary step the two new weights are the previous two in reverse order, **both reduced by one**. For the second rule this is exactly why a B costs $m+1$. Thus each phase, ending with the special return, is finite. Neither word can run out of letters in any other way. In particular every returned I has weight at least $m+2$.

### Why there is always another phase

Call a waiting operator long if its weight is at least four. A phase beginning with a long operator and an I of weight at least $m+2$ puts at least one new long operator on the stack before returning.

If the operand begins with A, the first step already puts $q-1$ words of weight at least $m+1$ on the stack. If it begins with B, the first step makes the new operator start with m copies of A. The second step cannot return because its operand has weight at least three. On the third step the operand now starts with A and has weight at least m. The current operator still has weight at least two. This pushes $q-1$ words of weight at least $m-1\ge4$. Each of these pushes occurs **during** the phase before any waiting operator can be removed.

Initially $X_3=J_{n-1}^{[q]} J_{n-2}\,M$ has $q-1$ long operators waiting, ignoring the final argument M. The first phase returns a sufficiently large I. Thereafter taking a short operator leaves the long ones untouched. Taking a long operator produces more long ones before the phase returns. Consequently the stack cannot empty. This proves weak-head divergence. More explicitly, use the head length of the entire active pair with its waiting operators. Every waiting operator has form $A z$ and exposes its operand with two trailing arguments in a fixed number of head steps, independently of that operand. Therefore performing the first head contraction inside the active pair early still saves one head step in the entire call. All other forward reductions cannot increase a putative finite length by [note 115](115-spine.md). Returning a word just makes the innermost waiting operator active. Finite head length would strictly decrease forever.

This also proves a general criterion. At odd n from five, any positive power of a nontrivial O on any I diverges if a long operator is waiting, for example whenever the power is at least two and its base has weight at least four. The proof uses only the word grammar, the two identities and strictness of the nontrivial operators.

## The first four inputs

Zero returns its seed. At one the answer A has the inner variable at the head with two operands. At two we get $J_2$, a single lambda with a rigid head. At three the previous power calculation still holds but $J_2$ is short. Put $D=A^{[m-1]}\circ B^{[q-1]}$ where $m=9,\ q=27$. Then
$$
J_2 J_1=B^{[q]}J_1,\qquad
J_2(B^{[q]}Y)=B^{[q]}(D Y).
$$
Indeed the second rule first gives $(A^{[m]}(B^{[q-1]}Y))J_1$, then uses $J_1 M=B^{[q]}$. Thus
$$X_3=J_2^{[q]}J_1\,M=A^{[m]}(B^{[q-1]}(D^{[q-1]}J_1)).$$
This has a full normal form with one leading binder. Each positive appender exposes a rigid head, and the fixed payloads M and U normalize. All three positive cases therefore miss.

## Replay and scope

[The recognizer](../coupled37.py) also permits independent pure application trees of the input as update count and numerical seed, and arbitrary trailing operands. For input at least four both trees give indices at least four by exponentiation. The calculation uses the seed index in place of n, and only needs three updates. The small-input conclusions apply to the displayed source.

Run `python3 -m unittest test_coupled37 test_coupledodd37`. The tests exercise the recognizer, small tables and word dynamics. The height induction and the proof that the stack cannot empty are mathematical arguments.
