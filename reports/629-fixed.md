# 629. The two sides of the same continuation

Two [37-bit programs](../results/round626/open37.csv) have the form $(\lambda x.x x)H$. Write $R a=\lambda z.z a$. They exchange the two factors in a single product.

| Rank | Body of $H a b$ | Claim |
|---:|---|---|
| 18670511 | $a b (b(R a))$ | Record eventually below $L=F_{\omega\cdot 2}$ |
| 18673168 | $b(R a)(a b)$ | No full normal form for any $n\ge12$ |

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration, $[f]_r=\lambda x.f^{[r]}x$. Use full normal-order β reduction including under binders without η. Only a literal $C_j$ up to renaming earns j. Keep the highest index through cutoff N starting at $-1$. We work throughout with $n\ge12$. Both constructors and all positive numerals use every binder. Hence an infinite β reduction anywhere in the expression rules out a full normal form by [224](224-relay.md#why-an-eager-execution-can-refute-full-normalization). We make no weak-head claim.

## 18670511. The ordinary data need a second height increment

Set $U=R H$. Then

$$H H M=H M(M U)=M(M U)((M U)(R M))=U^{[n^2+n]}(R M).$$

Each action of U appends one H on the right. Thus the initial $H M$ receives another $n^2+n-1$ copies of H.

Start with numerical data of index at least n at height zero. Adjoin positive powers of $R a$ and $H a$ for previously built data a, allowing also the bare operator. Assign these **one and two** levels above a respectively. Thus $R a$ is strictly lower than $H a$.

Through height h a positive-height operator produces a datum strictly below h. Prove this by induction on h. Top on lower follows first. In the formulas $b a$ and $a b(b(R a))$ all ingredients are lower and so are all products by the preceding table. A numeral on a lower argument preserves its height. Now take a top operand b and work in increasing positive left height. Both $b a$ and $b(R a)$ when needed use top on lower. The product $a b$ has height at most h by earlier rows or numeral iteration. Its final operand is lower, so the resulting product is lower too. Repetitions after the first have lower arguments.

In the special product with H on the right a numeral builds a waiting power $[H]_p$. A **positive** datum returns ordinary data. Indeed $(R a)H=H a$ and

$$H a H=a H(H(R a)).$$

By descent on a the operator $a H$ is ordinary or a waiting power. Either can act on ordinary data, since a waiting power simply builds new levels. Repetitions again use only ordinary data.

There is just one possible escape. A waiting power with two further copies of H produces $(H^{[p]}H)H$. Peel $(H x)H=x H(H(R x))$ down to $J H$ with $J=H H$. This produces $J z$ with $z=H U$. But

$$z U=U U(U(R U))=U H((R U)H)=J z,$$

and $J z=H z(z U)$, giving an infinite reduction. If one H remains, $H^{[p]}H$ cannot score. Applied to a fresh f its head becomes f by peeling the outer shells, whereas a numeral would return an abstraction. With no remaining H the waiting power also misses. Applied to fresh f and x, it gives $(H^{[p]}f)x$ with head f and at least two operands, starting with x and $x(R f)$.

For an ordinary result, repeatedly supply M until the height reaches zero. Each step on positive height drops it. A hypothetical positive score j becomes $n^j\ge j$ at every step. Thus the final numerical index bounds any score, with zero trivial. For the cost, the ordinary table takes polynomially many stages in the starting height, with each stage using counted scans of earlier ones. This includes the readout by descending height. The special product descends in the left height, with one recursive call per level and ordinary scans on return. Using unary sizes, [609's table argument](609-arguments.md#the-cost-of-a-finite-table-of-product-rules) therefore bounds an ordinary product by $F_{\omega+1}$ eventually, a special product by a fixed further successor row, and the polynomially many special products by $F_{\omega+c}$ for a fixed finite c. This is below L in [our convention](167-landmarks.md).

## 18673168. The first H contains two towers

Now reset H to the second body. Put $Y_i=H^{[i]} M$, $Z_i=H^{[i]}(R(R M))$. The expression $H H M=M(R H)(H M)$ appends n copies of H to $Y_1$. Its first step is

$$Y_1 H=H(R M)(M H)=(M H)(R(R M))((R M)(M H))=Z_n Y_n.$$

### Odd n. A small cycle certificate

Expand $(H a)b=b(R a)(a b)$ repeatedly in the right factor. This exposes $Z_0 Y_n=Y_n(R M)$, then $Y_6(R M)$. The latter has no full normal form. Here is the full finite check, implemented by **odd_loop** in [fixed629.py](../fixed629.py).

* Represent a numeral by its index modulo 12. All indices encountered have the input residue, since $q^p\equiv q\bmod 12$ for odd q and positive odd p.
* Other data are a bare $R a$ or $H a$, or powers of these. Keep their complete trees and distinguish single copies from counts at least 12 with known residue modulo 12. Numerical application to a block multiplies its count. A single block uses $b a$ or $b(R a)(a b)$ on input b.
* For a long power, demand successive single calls until the input tag repeats. The checker requires a repeat within 12 calls with period dividing 12. Every one of these calls is mandatory even at the smallest concrete count. A completed cycle gives the final tag by modular indexing. This is exact for every concretization by induction on completed calls.
* Stop at a repeated **active** product tag. Every intervening edge corresponds to a strict subcall under at least one contraction, with any earlier siblings justified by completed calls. Thus every concrete instance of the first tag reduces to a context containing a new instance of the same tag. Repeating gives an infinite reduction. No numerical equality of the two instances is required.

For residues $1,3,5,7,9,11$ the checker finds active cycles of lengths $2,6,6,4,3,3$ respectively.

### Even n. A table with just one exceptional column

Let N denote a numeral obtained by one or more numerical applications from M. Its index is even and is 0 modulo three if $3\mid n$, otherwise 1 modulo three. Write A for either M or N. Use B for $[R M]_q$ and $P_i$ for $[Z_i]_q$, always with **even** $q\ge n$. Letters denote classes throughout. In particular $B A=N$, $B B=N$ by appending copies of M.

First we need only

$$Y_j(R M)=B,\qquad Y_j B=B,\qquad Y_j A=N,\qquad Y_i Y_j=N\quad(i,j>0).$$

The first three include $j=0$. Grow the table through height d. For $Y_d A$ append as many $Y_{d-1}$ as the index of A to $Y_{d-1} A$. For a positive previous level, a pair of operands preserves N because $N Y_{d-1} Y_{d-1}$ iterates the previous level starting with its numerical diagonal. At level zero all products are numerical. For $Y_d B$ use $B(R Y_{d-1})=N$, since the first two copies of M give $M Y_{d-1} M$ and all remaining copies preserve numericality. Now $Y_d(R M)=M Y_{d-1}(Y_{d-1}(R M))=B$.

For the positive square work in increasing i. At $i=1$ the result is $B(M Y_j)=N$ by $Y_j A=N$. For $i>1$,

$$Y_j(R Y_{i-1})=Y_{i-1}Y_{j-1}(Y_{j-1}(R Y_{i-1}))$$

is an even long power of $R Y_{i-1}$ by peeling j down to zero, using only smaller square entries or numerical columns. Applied to $Y_{i-1}Y_j=N$ it gives N by the pair argument.

### The second tower

The following table concerns the Z family alone.

| $n\bmod 3$ | $Z_0 A$ | $Z_1 M$ | $Z_1 N$ | $Z_i A$ for $i\ge2$ |
|---|---|---|---|---|
| 0 | B | B | B | B |
| 1 | B | N | N | N |
| 2 | B | $P_0$ | N | N |

Also $Z_i(R M)=Z_i B=Z_i Z_j=N$ for all i,j, and $P_i A=N$. Here are details of the induction, since one exceptional product affects the next two levels.

At zero $Z_0 b=b(R M)$ proves the first column and both R and B products. $Z_0 Z_0=N$ too. Iteration on A alternates B and N. At each subsequent level the A column is obtained by appending the previous operator r times to the previous result, where r is the index of A. The R and B columns use

$$Z_i(R M)=M Z_{i-1}(Z_{i-1}(R M)),\qquad
Z_i B=B(R Z_{i-1})(Z_{i-1} B).$$

These give N using the preceding power on M or N, as for the Y family. For the diagonal square use

$$Z_i Z_j=Z_j(R Z_{i-1})(Z_{i-1} Z_j)\quad(i>0).$$

The zero row follows from the R column. Peel $Z_j(R Z_{i-1})$ down to $Z_0(R Z_{i-1})=Z_{i-1} M$ as in the Y square, multiplying on the left by numerals from strictly smaller pairs. It therefore has the same class N, B or $P_0$ as $Z_{i-1} M$. All three send N to N. This proves the square by increasing sum at each maximum height.

To check the append counts explicitly, let $z=Z_{i-1}$. When z sends A to B the right-operand cycle is

$$B\ \to\ N\ \to\ P_{i-1}\ \to\ B.$$

Indeed $B z$ starts with $z M$ then receives more M, and $P_{i-1} z$ starts with $z z=N$ then takes an odd number of z actions. This gives the entire first row and all entries at level one. For the exceptional case $n\equiv2$ we also have $Z_1 P_0=B$. In fact $P_0(R Z_0)=N$ by even iteration starting with $Z_0(R Z_0)=B$, and $Z_0 P_0=B$ by even iteration starting with $Z_0(R M)=N$. Hence $Z_1$ on M goes through $P_0,B,N$ and stays numerical. In particular every long even power still sends A to N.

For any previous z sending N to N the right-operand cycle from N is $N\to P_{i-1}\to N$ by the numerical diagonal. The only other start is $P_0$ at the exceptional second level with input M. Here $P_0 Z_1=B$ by even iteration from $Z_0 Z_1=N$, then $B Z_1=N$ since $Z_1 M=P_0$ and $P_0 M=N$. The remaining even count leaves N. This proves all A columns and the long-power assertion, using only the preceding level's completed square and columns.

### Crossing the two towers

Call i regular if $Z_i M=N$. The regular indices, if any, form a final segment starting at one or two. Set $D_i=[R Z_i]_q$ with the same long even convention.

1. $Y_1(R Z_i)=(Z_i M)D_i$ is $D_i$ for regular i, otherwise N. For a B prefix, $B D_i$ appends M to $D_i$ repeatedly. The first step $D_i M$ starts at M with an even number of right $Z_i$ operands. In the B cycle this can give B, N or $P_i$, all becoming numerical with sufficiently many further M. For the exceptional $P_0 D_1$ prefix, append $R M$ repeatedly to $D_1$. The first step $D_1(R M)$ receives $Z_1$ operands starting at $R M$, going through $P_0,B,N,P_1,N,\ldots$ and ending at $P_1$. The second step $P_1(R M)=N$ leaves an even number of operands alternating B and N.
2. $Z_i Y_1$ starts at B for zero and each step applies $Y_1(R Z_{i-1})$ to the previous result. Until the first regular index inclusive it remains B. Thereafter it gives $P_{i-1}$. Indeed appending an even number of regular $Z_{i-1}$ operands starts from B or $P_{i-2}$, takes one step to N and then alternates. Here $P_{i-2} Z_{i-1}=N$ uses regularity of $i-2$ whenever this start occurs.
3. $Y_2(R Z_i)=Z_i Y_1(Y_1(R Z_i))=N$. A B on the left works by step 1 or by $B N=N$. The only other product is $P_{i-1} D_i$ with both indices regular. To see it, first $Z_k P_i=N$ for all k. At zero this is $P_i(R M)=N$, and the step needs $P_i(R Z_k)=N$. For regular k this follows from $Z_i(R Z_k)=N$ and the regularity of i. For nonregular k the initial $Z_i(R Z_k)$ has class B or $P_0$. The B case becomes N in one more step. In the $P_0$ case $Z_i P_0$ is needed. It equals N for regular $i\ge2$ because $P_0(R Z_{i-1})$ and $Z_{i-1} P_0$ are both B at $i=2$ in the exceptional row, and thereafter they are B and N respectively. Thus $P_i(R Z_k)=N$ in all cases. Finally $Z_0 D_i=P_i$ by right operands starting with $Z_i M=N$, and $D_i(R Z_k)=P_i$ by starting with $Z_i Z_k=N$. Hence $Z_k D_i=N$ for positive k by $Z_k P_i=N$, so the required power gives N.
4. For $j\ge2$ now $Y_j(R Z_i)=N$ and $Z_i Y_j=B$ for every i. The latter follows from $Z_0 Y_j=Y_j(R M)=B$ by adding levels with the former. The next j then follows from $B N=N$.

Consequently $Z_n Y_n=B$. Its next H operand gives $H M$ with an odd number of M operands, hence N. Three more copies of H suffice. The numeral creates a waiting power, then $(H^{[p]}H)H$ contains $J H$ for $J=H H$ by peeling the right factor. But $J H=H(R H)J=J(R(R H))((R H)J)$ contains $J H$ again. This completes the even case.

## Scope and reproduction

Run **python3 -B fixed629.py** and **python3 -B -m unittest test_fixed629**. The checker reconstructs both programs from their ranks, checks the constructor rules on open arguments, tests positive and negative recognizer cases and verifies the odd residue certificate. The tests also replay the even products through height 12 in each residue. Long exponents can be reduced to the range 12 through 23 because powers modulo 3 and modulo 4 are each periodic with period dividing 12 from exponent two. The height induction and unbounded even product tables are handwritten proofs. The recognizer also accepts direct self-application and substitution of a pure nonempty input tree. Such trees have primitive recursive indices at least n on the tail by $C_a C_b=C_{b^a}$. Substitution and taking the running maximum preserve the stated ceiling. A finite initial segment contributes at most a constant.
