# A constant that consumes a level

[Rows 329 and 336](../results/strict42-round4.csv) both build a constant from the argument they are about to use. Both give literal Church numerals on every Church input under full β-normalization without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $K x y=x$ and brackets for composition powers. Verify zero and one directly. For $n\ge2$ write N for any numeral of index at least two.

## Row 329

Put $G x=x(K x)$, $X_0=M$ and $X_{i+1}b=b G X_i$. The problem is $X_n M M$. Use blocks of height zero N and $K N$, and blocks of height i given by $X_i^{[p]}$ for $i,p\ge1$.

We prove simultaneously that G preserves height zero and strictly lowers positive height, and that block application stays within the blocks. If the left block is positive then the output height is strictly below the maximum of the two heights.

At zero $G N=K N$ and $G(K N)=N$. A numeral on the left preserves the height of any right block by numeral arithmetic, constancy or multiplying its composition count. A wrapped numeral on the left returns its payload.

Suppose we know the claims through height $h-1$. First evaluate $X_h B=B G X_{h-1}$ with B lower.

* For $B=C_k$ this is $G^{[k]}X_{h-1}$, below h.
* For $B=K N$ it is $N X_{h-1}$, also below h.
* For $B=X_j^{[p]}$ with $0<j<h$, use $G G=G$ to get $B G=X_j^{[p-1]}(G X_{j-1})$. The parenthesized term is below j. Every further copy keeps it below j by induction. Its application to $X_{h-1}$ is then covered at smaller heights.

Any positive number of copies of $X_h$ therefore sends a lower block below h. Now $X_h(K B)=B X_{h-1}$, so

$$G(X_h^{[p]})=X_h^{[2p-1]}X_{h-1}.$$

This proves descent for G at h. Finally take a right block $B=X_h^{[p]}$ and a positive left block of height $i\le h$. The same expression for $B G$ is below h by the first stage. Hence $X_i B=B G X_{i-1}$ is below h. Further copies use the first stage or smaller heights. This closes the simultaneous induction.

Thus $X_n M=G^{[n]}X_{n-1}$ reaches height zero. One last M converts either zero-height possibility to a numeral. More generally the seed can be any N, and a first operand $C_q$ suffices for height h whenever $q\ge h-1$, with at least one further numerical operand. The [matcher](../constant_round42.py) certifies this when the height is n or equals the first operand's index.

## Row 336

Let $F a b=b(K b)a$. Start at M, append F exactly n times, then supply M. Define $Y_0=F$, $Y_i=F Y_{i-1}$ for positive i and $D=F(K F)$. The first two appends to $C_p$ give $Y_p$. The surprising part is that the entire diagonal $D_i=Y_i Y_{i-1}$ for $i\ge1$ is constant.

Direct substitution gives $D(K F)=D$, $D F=D$ and $Y_1 F=D$. For $i\ge2$,

$$Y_{i-1}(K Y_{i-1})=Y_{i-1}Y_{i-2}=D_{i-1}.$$

Consequently $D_i=D_{i-1}Y_{i-1}=D Y_{i-1}=D_{i-1}(K F)=D$ by induction. Also $Y_i F=D Y_{i-1}=D$ for $i\ge2$. Every extra append thus leaves D. With no extra append we still have $Y_p$. Either way $Y_p N=D N=N$ for $p\ge1$, because $N(K N)=K N$. Further numerical operands preserve numericality.

The second rule only requires at least two appends and at least one final numerical operand. Both rules recognize application trees over M as numerical letters and check the small inputs separately. They do not infer a general ordering of arbitrary self-applications. Run `python3 -m unittest test_round4_42.RoundFour.test_induction_guards` and `python3 census42_round4.py --transfer`.
