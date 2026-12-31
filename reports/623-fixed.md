# 623. The two wrappers waiting on the stack

Four [37-bit contenders](../results/round620/open37.csv) use $(\lambda x.x x)H$. One forces an infinite computation by adding and removing unused binders. Another returns the input exactly once every six positions on the tail.

Give a source $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders without η. Only a literal $C_j$ earns j. Keep the highest j achieved through cutoff N starting at $-1$. Write $K a b=a$, $Z=K M$. The table holds for $n\ge5$. In each source $K b$ is written directly as $\lambda c.b$.

| Rank | Body of $H a b$ | Tail result of $H H M$ |
|---:|---|---|
| 18678100 | $a(K b)(b a)b$ | Failure before weak head |
| 18674257 | $b(a(b a))(K b)$ | Failure before weak head |
| 18674286 | $a(b(b a))(K b)$ | Failure before weak head |
| 18670552 | $a b(b a(K b))$ | M at multiples of six, Z at three modulo six, failure before weak head otherwise |

Say a call demands another if reaching weak head forces the latter to reach weak head. Call an operator strict when it demands its argument. As in [616](616-fixed.md), each infinite chain below starts each return with a head contraction. Subsequent forward reductions and passage to a demanded call cannot increase a putative finite weak-head cost by the [spine lemma](115-spine.md). The chain would therefore descend strictly in natural numbers.

## A difference of one or minus two

For **18678100**, put $P=M H$, $X_i=H^{[i]} Z$. Thus $P z=H^{[n]}z$ and

$$H H M=H Z P M=M(P Z)P M=X_n^{[n]}P M.$$

For any seed u, expanding $(H^{[n]}u)b$ starts with u followed by $2n+1$ arguments. The first is $K^n b$. Then come pairs, in decreasing order of $j=n-1,\ldots,0$,

$$ (K^j b)(H^{[j]}u),\qquad K^j b.$$

Each first member with positive j contracts to $K^{j-1}b$. When $u=Z$ the initial argument is discarded and M acts on $K^{n-2}b$. Positive iteration fixes a constant function. Now $K^{n-2}b$ discards another $n-2$ arguments. Numbering the list from zero, the head is b and the next two operands have indices n and $n+1$. Thus $X_n$ is strict. With $b=P$ the two operands are $K^aP,K^dP$ with

* $a=n/2$, $d=a-2$ for even n,
* $a=(n-3)/2$, $d=a+1$ for odd n.

It suffices to show that $P(K^a P)(K^d P)$ fails whenever

$$1\le a\le 2n-1,\qquad d\in\{a-2,a+1\},\qquad d\ge1.$$

Expand again with $u=K^a P$ and $b=K^d P$. Now **every** argument reduces to a wrapped P. The exponents in order are

$$L_0=d+n,\qquad L_{2j-1}=d+n-j-1,\qquad L_{2j}=d+n-j\quad(1\le j\le n).$$

Discard a operands. The next pair of wrapper counts is $(a',d')=(L_a,L_{a+1})$. When a is odd, $a'=d+n-(a+3)/2$ and $d'=a'+1$. For even a we have $a'=d+n-a/2$ and $d'=a'-2$. Substituting either value of d shows the inequalities persist for $n\ge5$, except at **one corner**.

At $(2n-2,2n-1)$ we get $(2n,2n-2)$ with a final $K^{2n-1}P$ waiting. Now discarding $2n$ operands leaves only the last list entry, $K^{2n-2}P$. The waiting argument restores the pair $(2n-2,2n-1)$ exactly. This closes the induction. Counting a single pending operand is what makes this region invariant.

## Two towers whose product forgets the left one

For **18674257**, write $F=M H$, $U=H F$, $B=M F$, $r=n^2$. Thus B iterates H r times. Every $H a$ is strict and

$$H a(K c)=c(K^2 c),\qquad H a(K^2 c)=c.$$

Set $X_i=H^{[i]}B$ and $Y_i=H^{[i]}(K^2 B)$. Then

$$H H M=U^{[n]}Z,\qquad U Z=K^2 M,\quad U(K^2 M)=M,\quad U M=X_n^{[n]}Z.$$

**Projection law.** For any positive levels A and D from either tower, $A D=D$.

First check level one on any D. We have $D B=B(K^2 B)=Y_r$ because $B z$ always has the form $H a$ and $D B$ supplies it $K B$. Thus

$$Y_1 D=D(K B)(K D)=Y_r(K D)=D,$$
$$X_1 D=D(B(D B))(K D)=D Y_{2r}(K D).$$

There is just one induction step for the whole table. If $A=H a$ with positive a, knowing $D a=a$ and $a a=a$ suffices, since

$$A D=D(a(D a))(K D)=D a(K D)=a(K D)=D.$$

Here is an order in which the step always applies.

1. For Y alone, build the square of levels through height h by first taking a new row h with smaller right levels, then a new column h in increasing left height. In the new row $a a=a$ and $D a=a$ are old. In the new column $a a=a$ is old and $D a=a$ follows from the new row. The first row uses the explicit $Y_1$ formula.
2. Add X levels one at a time. At each new i first handle $X_i Y_j$ for all positive j. At one the explicit formula uses $Y_j Y_{2r}$, and above one the step uses the old $Y_j X_{i-1}$ and $X_{i-1} X_{i-1}$. Then $Y_j X_i$ uses $X_i Y_{j-1}$ and the Y diagonal, or the explicit $Y_1$ formula.
3. Before moving to the next i, extend the X square through i in the same row-then-column order as in step 1. Its first row uses $X_1 D=D Y_{2r}(K D)=D$ by step 2.

For $i\ge2$ put $P_i=M X_i$. The projection law gives $P_i X_{i-1}=X_{i-1}$. Hence

$$X_i P_i=P_i(X_{i-1}(P_i X_{i-1}))(K P_i)=X_{i-1}(K P_i)=P_i(K^2 P_i)=X_i^{[n-1]}P_i.$$

Strictness forces the original call again. Now $X_n M=M(X_{n-1}P_{n-1})Z$ demands this call. In $X_n^{[n]}Z$ the first two steps give $K^2 M$ and M. The third fails, completing the proof.

## The third diagonal

For **18674286**, use $X_i=H^{[i]}M$. Then

$$H H M=H(M(M H)) Z=X_{n^2}(K^2 M),\qquad X_i(K c)=X_{i-1}c(K^2 c).$$

All positive levels are strict, starting with $X_1 b=M(b(b M))(K b)$. The orbit of $X_1$ is $M,Z,K^2M,M$. It gives

$$X_1 X_1=Z,\quad X_2 X_1=K X_1,\quad X_2 X_2=M.$$

Indeed the first two use $X_1 Z=K^2 M$ and $X_1(K^2 M)=M$ in turn. For the third, $X_2(K X_1)=X_1 X_1(K^2 X_1)=M$.

Write $P=M(M X_1)$, a power of count $n^2$. Then $X_2 M=X_1 P Z$. When $3\mid n$, $P(P M)=M$, so $X_1 P=K P$, giving $X_2 M=P$. Also $P X_1=M$ from the first diagonal and the three-cycle. Hence $X_2 P=X_1(P(P X_1))(K P)=M$. Otherwise $P(P M)=K^2 M$, so $X_1 P=Z$ and $X_2 M=M$. In either case $X_2(X_2 M)=M$.

Now $X_3 X_2=X_2(X_2 M)(K X_2)=K X_2$ and $X_3(K X_2)=X_2 X_2(K^2 X_2)=K^2 X_2$. Thus $X_3 X_3$ demands

$$X_2(K^2 X_2)=X_1(K X_2)(K^3 X_2)=X_2^{[n]}(K^2 X_2)(K^3 X_2),$$

which demands itself. Each higher diagonal $X_i X_i$ demands $X_i X_{i-1}$, in turn demanding the preceding diagonal. For $i\ge5$, $X_i M=X_{i-1}(M(M X_{i-1}))Z$ demands $X_{i-1}^{[n^2]}X_{i-2}$ and so the diagonal at $i-2$. Finally the two initial wrappers expose $X_{n^2-2}M$ at the head.

## The source that scores once every six inputs

For **18670552** take $X_i=H^{[i]}Z$. Then

$$H H M=H M X_n=X_n^{[n]}(X_n M(K X_n)),$$
$$X_i b=M(b Z(K b))(b X_1(K b))\cdots(b X_{i-1}(K b)).$$

All levels from two are strict since M has at least two operands. For a positive numeral N of index at least five, $X_i(K N)$ is M's application to i successive copies of $K^2 N$. It cycles through $K^2 N,K N,N$. Also $X_i(K^2 N)$ is M with i successive N operands, a numeral. Write Q for $M M$. The remaining numerical column is

| i | $X_i N$ |
|---|---|
| 1 | Q |
| 2 | $Q Q$ |
| 0 modulo three | $K N$ |
| 1 modulo three above one | N |
| 2 modulo three above two | A numeral |

To verify it, $X_1 N=M(N Z(K N))=Q$. Each extra level supplies the preceding result with the preceding operator iterated from $K N$ as many times as the index of N. At level two that operand is Q. When the preceding level is two modulo three, it fixes $K N$, giving $K N$ after numerical application. When it is zero modulo three, the previous result $K N$ discards the operand. When it is one modulo three the iteration goes through $K^2 N$ to a numeral, staying numerical. This proves the table. At $3\mid n$ the initial operand of the answer is M, and $X_n$ interchanges M and Z, proving the two claims there.

### Two small collisions

For any c, $X_i(K c)$ is M with i copies of $c(K^2 c)$ and $X_i(K^2 c)$ is M with i copies of c. Thus for $i,j\ge2$, $X_i(K X_j)$ demands $X_j(K^2 X_j)$, which demands $X_j X_j$ by strictness. To calculate the small diagonals use

$$X_1 X_j=\begin{cases}
Z&j\equiv1\\
Q&j\equiv2\\
K X_j&j\equiv0
\end{cases}
\qquad
X_2 X_j=\begin{cases}
M&j\equiv1\\
K X_j&j\equiv2\\
X_j&j\equiv0.
\end{cases}$$

Residues here are modulo three. The first follows by inserting $X_j Z$ into the expansion. For the second, only $j\equiv2$ requires the value of $X_j X_1$. As j increases from one, $X_j X_1$ starts $Z,M,K X_1,X_1,Q,K X_1,X_1,Q,\ldots$. Indeed each extra operand is $X_1 X_j(K X_1)$, given by the first row. So $X_j X_1$ is numerical when needed.

Now $X_2 X_2=K X_2$, hence $X_2(K X_2)$ demands itself through $X_2^{[n]} X_2$. Also $X_3 X_2=X_2$, while $X_3 X_3=X_3(X_2(K X_3))$ since $X_2 X_3=X_3$. This demands the third diagonal again. Finally $X_4 X_2=X_2(X_3(K X_2))$ forces the level-two collision. Hence $X_j X_2$ and $X_j X_3$ both fail for $j\ge4$ by the expansion.

For $j\ge5$ one modulo three, $X_4 X_j$ begins $M(X_j X_2(K X_j))$ with one more argument. For two modulo three, $X_3 X_j=X_j$ and $X_4 X_j=X_j(X_j X_3(K X_j))$. Both fail, so $X_j X_j$ fails. For $3\nmid n$ the initial operand of the answer is $K X_n$ by the numerical column. Its very first step demands the fatal diagonal.

## Scope and reproducibility

Run **python3 -B fixed623.py**. The [checker](../fixed623.py) reconstructs all four sources by rank, checks the open wrapper identities, and enumerates finite instances of the guarded transitions. The unbounded inductions are handwritten.

The recognizer allows either a direct self-pair or a duplicator on H. It also permits supplying a nonempty application tree of copies of the input. Such a tree has a primitive recursive index s at least n on the tail by $C_a C_b=C_{b^a}$. Each hit then scores at most s, and the finitely many earlier inputs contribute at most a constant to the running maximum. This gives an eventual bound below $F_{\omega\cdot2}$ in [our convention](167-landmarks.md). The three eventual weak-head failures additionally allow arbitrary trailing operands. No decision is asserted for the original sources on inputs below five.
