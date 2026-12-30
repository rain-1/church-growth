# 611. A seven-step return and two nearly identical loops

Consider the following programs $\lambda m.m\,S\,m$, $S X=X T_X$. Supply $m=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under lambdas, without η. Only a literal $C_k$ earns k. All claims in the table are for $n\ge8$. A miss excludes a numeral. Write $K a b=a$ and use $K^j$ for j nested unused binders.

| Rank | Definition | Tail conclusion |
|---:|---|---|
| 17237239 | $T_X b c d=b(X d)$ | Miss |
| 17237261 | $T_X b c d=X(b d)$ | Miss |
| 17237316 | $T_X b c d=c c X$ | Numerical exactly on multiples of seven |
| 17237820 | $T_X b c=c\,m\,(K b)$ | Miss |
| 17237826 | $T_X b c=b\,X\,(K b)$ | Returns n on a periodic set |
| 17238552 | $T_X b=X(b\,X\,(K b))$ | Numerical exactly on multiples of twelve |
| 17238991 | $T_X b=b\,X\,(X(K b))$ | Same numerical inputs, only returns n |
| 17239053 | $T_X b=b\,m\,(\lambda c.c b)$ | Conditional bound by pure data |

The first seven have primitive recursive bounds on their successful scores. The last has a bound below $L=F_{\omega\cdot 2}$ eventually in [our convention](167-landmarks.md). Taking the running maximum through N and absorbing a finite prefix preserves these eventual comparisons. We will not need to decide all the small inputs.

Start each round on a numeral $M=C_s$, initially $s=n$. Put $A=T_M$, $U=A^{[s]}$, $B=T_U$, $E_i=A^{[i]}B$. The first two states from M are U and $E_s$. A power alone stands for an abstraction waiting for its operand. For the two rules containing m explicitly, M stays fixed and $B=A$.

## Count the binders before touching their contents

For **17237239**, $E_i c d=E_{i-1}(M d)$ at positive i. Thus $E_i c$ is independent of c. From $i\ge2$ its value is $K(E_{i-1}z)$ with any fixed z. The remaining $s-2$ moves from $E_s$ leave unused binders, which rule out positive scores. In fact at least two such binders survive. For **17237261** the corresponding equation is $E_i c d=M(E_{i-1} d)$. Write $Z_i=E_i c$, independent of c. Then $Z_{i+1}=K(M Z_i)$. A positive numeral fixes a constant function, so $Z_s=K^{s-2}Z_2$ with $Z_2$ itself a constant function. Again at least two unused binders remain. Both proofs work with any clock h between two and s, including a pure clock tree occurring inside the seed tree.

For **17237820** the second state is $E_s$ with $E_i c=c M(K E_{i-1})$. At $i\ge2$,

$$E_i A=A M(K E_{i-1})=E_{i-1}(K M)=K E_{i-2}.$$

Two updates therefore consume two levels. At even s we stop at $E_2$ and at odd s at $K E_1$. Neither is a numeral. The same calculation works for any clock between two and s.

For **17237826**, $E_1=K(A^{[s^2]}(K M))$. On $K^r M$ the operation A cycles through $r=1,3,2,1$. Indeed $A(K M)=K(M(K^2M))=K^3 M$ and any $r\ge2$ loses one wrapper. In particular $E_2=A^{[s^2]}(K M)$ after removing the extra K in $E_1$. Therefore $E_s=A^{[s^2+s-2]}(K M)$. This is $K M$ for $s\equiv1\bmod3$, and $K^3 M$ otherwise. Each S consumes one wrapper. The first state U is a miss because $A z$ has an unused binder and for $s\ge2$, expanding $A^{[s]}z$ gives an unused binder at its head. In particular at positive heights on a variable z the payload has head z after enough operands or stays beneath more wrappers. Hence the return period is three in the first case and five in the other two. Requiring n divisible by its own period gives precisely $n\equiv0,5\bmod15$.

## The seven-step reset

In **17237316** put $E=\lambda c d.c\,c\,M$. Here $E_s=E$ since $T_M$ ignores its first argument. Put $q=s^s$ and $V=M M E=E^{[q]}$. The seven states after M are

$$U,\quad E,\quad K^2 V,\quad K V,\quad V,\quad K N,\quad N$$

for a new numeral N. Indeed $E T_E=K(T_E T_E M)=K^2 V$. For $Z=T_V$,

$$E^{[q]} Z=K\big((Z Z M)[M]_{q-1}\big),\qquad Z Z M=K(M M V),$$

where $u[M]_j$ appends j operands M. The first of those $q-1$ operands leaves $E^{[q^2]}$. The second gives $K((M M M)[M]_{q^2-1})$ and the third discards K. Further operands raise s to the previous index. Thus the round function is

$$b(s)=e_s^{[q^2+q-3]}(s),\qquad e_s(x)=s^x.$$

Indeed $M M M$ itself accounts for two such exponentiations. The entire calculation uses only primitive recursion even when the new seed starts another round. U on a fresh variable yields E for $s\ge1$. E and V are misses by their unused final binder and the rigid head with multiple operands. All the intermediate expressions normalize by the displayed reductions. Only complete rounds score.

## The same scores can hide different demands

For **17238552** and **17238991** call the two choices left and right respectively. On the right $A b=b M(K b)$ because $M(K b)=K b$. On the left this result receives one more application of M. With N any positive numeral the two versions of A follow the same three phases

$$N\longrightarrow K N\longrightarrow K^2 N\longrightarrow N'.$$

On the left $N'=M N$, on the right $N'=N$. Both U's miss. Expand A on a fresh variable. On the right the result is headed by that variable with two arguments. On the left it is the power of that neutral expression, giving a binder followed by the same head with at least two operands. Further A calls preserve these respective shapes, since they supply M and an additional operand before any new power is formed.

On either side $B M=A^{[s^2+s]}(K M)$ by composing U with the power $M U$. For $s\equiv0,2\bmod3$ this gives $K N$ for some N. Thus $A B$ is numerical, the remaining $s-1$ applications of A leave respectively two or one unused binders, and the next two or one S steps give another numeral. These rounds take four and three steps respectively.

On the right the index stays s. On the left each numerical change raises the index to the power s. For $3\mid s$ the residue stays zero. For $s\equiv2\bmod3$ it stays two if s is odd, but **becomes one** if s is even. In the latter case the next round fails by the argument below. For the original clock $n=s$ a three-step round cannot give a final score at residue two in either case. In the even case $n\ge8$ leaves enough steps to reach the forced call. Thus the original programs score precisely at multiples of twelve on this tail. On that branch the right side returns n. The left side iterates $x\mapsto x^s$ a total of $(s^2+2s)/3$ times from s per round. Count $(s^2+s)/3$ in $B M$, one in $A B$, and $\lfloor(s-1)/3\rfloor$ in the remaining A calls. These are primitive recursive calculations.

### Why the left program fails on the last residue

Now $s\equiv1\bmod3$. On the left $B M$ is numerical and $A B=K B$. For $E=U B$,

$$A(K B)=M(B(K^2 B))=M(U B)=M E,\qquad E=A^{[s-2]}(M E).$$

Every $A y$ supplied with an operand forces y with an operand, since $A y=M(y M(K y))$. And $M E$ supplied with an operand forces E with an operand. Each return spends a head contraction. By [the head cost lemma](115-spine.md) a least finite weak-head cost for such a call is impossible. The next update supplies precisely the missing operand.

### Why the right program also fails, by a different path

On the right use $C=T_B$, $D=T_C$. Every operator $T_X$ satisfies $T_X(K^2 Y)=Y$. We have $B M=M$ and $A B=K B$, $A(K B)=B$. Hence $U B$ is B for even s and $K B$ for odd s. Either immediately or one step later we have to evaluate $B C$.

For any numeral $N=C_t$ of index one modulo three, $B N=A^{[st+s]}(K N)=N$ and $B(K N)=N N$. Thus $C N=N B(B(K N))=N N$. In particular $C M$ is numerical, $A C=K C$ and $A(K C)=C$. Also

$$
 U M=K M,\quad A U=M,\quad U U=M,\quad
 U(K^2 U)=K^2 M,\quad B(K U)=U(K^2 M)=M.
$$

These follow by counting the remaining A calls after $A(K^2 U)=U$. Therefore $C U=U B(B(K U))=(U B) M$.

* For odd s this gives B and $U(K C)=C$. Thus $B C=C U(U(K C))$ forces $B C$ again.
* For even s this gives M and $U(K C)=K C$. Hence $B C=K C$, bringing us to C after one more update. We show $C D$ diverges.

For the even case $D M=M C(C(K M))$ is numerical, so $A D=K D$ and $A(K D)=D$. Consequently $B(K D)=D(U(K^2 D))=D(K D)=D(C(K^2 D))=D D$. Now

$$C D=D B(B(K D))=B C(C(K B))(B(K D))=C(D D).$$

The call of C demands $D D$, which demands $D C=C C(C(K C))$. To see what happens here, $U(K U)=K^2 M$ from $A(K U)=U(K^2 U)=K^2 M$ and $3\mid s-1$. Thus $B U=U U(U(K U))=K^2 M$, $B B=K M$, and $C B=B B(B(K B))=M$. The last step discards a potentially divergent argument. Finally

$$C C=C B(B(K C))=M(B(K C)),\qquad B(K C)=C(U(K^2 C))=C(K C)=C C.$$

A supplied operand forces another call of $C C$ with an operand, exactly the loop needed in $D C$. All the displayed demand paths begin with head work, use positive powers or explicit strict operators, and return with the required arity. Hence in both programs the residue one branch has no weak head on the stated tail. Later S steps always demand their predecessor.

## An appender manufactured by its own step

In **17239053** the fixed operand is $F b=b M(R b)$ with $R b z=z b$. Update by applying the current value to F. Use the pure data of [600](600-wide.md), namely numerals, constant wrappers and frames which append lists of data to their argument. F sends data to data by closure. Also $F F=F M(R F)$ is a datum. Indeed $F M=M M(R M)$ appends $s^s$ copies of M. Supplying them to $R F$ starts with $M F$ and then $F^{[s]}M$, a datum. The remaining M operands are pure.

An update from a nonempty frame stays in data, as F receives the first child. A numerical update yields a power of F, and the following step starts with $F F$ and returns to data. For this argument restrict data to numerals and **nonempty** frames, closed since repeating a list or applying its first child never introduces an empty frame. A power of F on a fresh variable has a rigid head and a single initial binder, hence misses. There are at most a fixed number of nested counted scans over pure applications per update. By the [height budget](600-wide.md#saturating-a-recursive-call) each application costs at most $F_{\omega+1}$ on expanded unary data. Iterating over counts bounded by the current data size adds a fixed number of successors. The whole computation therefore has a bound $F_{\omega+c}$ for fixed c, eventually below L.

## Checks

Run **python3 -B copies610.py** and **python3 -B -m unittest test_copies610**. They compare syntax to the archive and exercise the finite counter calculations and open reductions. The infinite demand arguments are handwritten. The three-step and four-step hit criteria describe tail inputs only.

The recognizer uses exact syntax for the two fixed operands containing m. For the other six, the seed can be a pure application tree of m and the clock a product of such trees, with the upper limit on the clock enforced in the first two cases. At $n\ge8$ the initial indices are at least eight and primitive recursive in n. Each new complete round is primitive recursive in its starting index. Partial rounds miss, and on entry to the divergent residue eight further moves suffice. This proves the common bound for this extension. The exact numerical residue sets above refer only to the original programs.
