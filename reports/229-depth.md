# A program that compares its own construction depths

[Row 2](../results/42/frontier.csv), rank 150817044, is `000001000110100101110000001011011010000010`. It returns **literal Church zero at every input**, even though both sides of its last application grow with the input. The key is to prove a stronger statement for unequal depths. One direction forgets both depths. The other preserves a power of its argument.

Use full β-normalization up to α-renaming, without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $I=\lambda z.z$, $K=\lambda a b.a$. Brackets denote iteration. Equality below is β-convertibility, which suffices by confluence when the claimed result has a normal form. All positive-input arguments use $n\ge1$. Any application tree over M represents a positive numeral because $C_u C_v=C_{v^u}$ for positive u,v. The [prover](../depth42.py) demands a separate literal at input zero from the shared graph evaluator.

## The comparison

Choose A to be I or such a numeral. Set a to 1 in the first case and to the numeral's index otherwise. Thus $A\,Y\,Z=Y^{[a]}Z$ in either case. For any fixed $r\ge1$ put

$$
B_r=\lambda x b.(b^{[r]}x)b,\qquad X_0=K A,\qquad X_{i+1}=B_r X_i .
$$

Row 2 is $\lambda n f.(n B_1 (K I))(n B_1 (K I))$. This f is unused. At zero its body gives I directly. For the other inputs it suffices to show $X_i X_i=I$ when $A=I$.

First $X_i A=A$ by induction. At the next step $A^{[r]}X_i$ applied to A iterates $X_i$ exactly $a^r$ times from A. For the comparison let a positive power of $X_j$ mean the map $\lambda z.X_j^{[q]}z$ with $q\ge1$, also permitting the bare $X_j$ when $q=1$. Then

* If $i\le j$, we have $X_i X_j=A$.
* If $i>j$, then for **every** such power Y of $X_j$ we have $X_i Y=A Y$.

Prove both by induction on $i+j$. The first assertion at $i=0$ is immediate. For $i>j$, the first application of $X_j$ to $X_{i-1}$ gives A by the smaller first assertion. Further copies fix A, so $Y^{[r]}X_{i-1}=A$. Applying that to Y proves the second assertion.

For $0<i\le j$, we have $j>i-1$. The smaller second assertion says that applying $X_j$ to **any** positive power of $X_{i-1}$ acts just like A, producing another such power. Hence $X_j^{[r]}X_{i-1}$ is a positive power of $X_{i-1}$. On $X_j$ its first copy returns A by the smaller first assertion. Every further copy fixes A. This proves the claim without identifying a function with its η-expansion.

The search factors the iteration count into a product of positive numeral indices by peeling nested numeral operators. Multiset inclusion of the left factors in the right ones proves $i\le j$ with no exponent arithmetic. It also accepts $X_i A$ and an argument recursively certified to equal A. When $A=I$ it requires a surrounding unused binder to obtain $K I=C_0$. Rows 18, 19 and 26 use $A=M$ and return M on positive inputs. They exercise $r=2$, a product clock and a nested certified argument respectively. The same test also decided a 43-bit source.

## Descending stacks

Rows 11 and 12 use another way to lose all the information in a large argument. Take a positive numeral N. Choose either $W b=K b$ or $W b=\lambda z.z b$. Set $Y_0=N$ and define

$$
Y_{i+1}b=Y_i(W b)\underbrace{b\cdots b}_{\ell\text{ separate arguments}},\qquad \ell\ge1.
$$

Then $Y_h I=I$ for every $h\ge1$. To see why, put $Z_j=W^{[j]}I$. Unwinding gives N applied to $Z_h$, then $\ell$ copies each of $Z_{h-1},\ldots,Z_0$ in descending order. For the K choice, $Z_i Z_j=Z_{i-1}$ if $i>0$ and $Z_j$ otherwise. For the second choice,

$$
Z_i Z_j=\begin{cases}Z_{j-i}&i\le j,\\Z_{i-j-1}&i>j.\end{cases}
$$

This follows by swapping $Z_i Z_j$ to $Z_j Z_{i-1}$ when $i>0$, decreasing the sum of indices. In both tables $Z_h$ maps the entire interval $0,\ldots,h-1$ into itself. So the initial N iterations on $Z_{h-1}$ finish at height at most $h-1$. For every subsequent operand $Z_j$, an incoming height at most $j+1$ leaves height at most j. The final height must be zero. Again the unused binder makes the result literal zero.

## When an apparent η step is safe

Row 16 has the form $\lambda n f.(n S n)(\lambda x.f x)$ with $S a b=(n a n)(\lambda c.b c)$. The search allows any nonempty application tree of n and a in place of $n a n$, any positive homogeneous seed and any factored positive count. For a positive numerical a, the tree is a positive $C_k$. Now $\lambda b.C_k(\lambda c.b c)$ β-normalizes to $C_k$ by expanding its k applications under the final binder. This proves preservation along the orbit, then the same calculation at the outer f proves strictness. Checking the free variables is essential. Capturing b inside the tree would invalidate the induction.

## Reproduction and limits

Run `python3 -m unittest test_depth42 test_census42` and `python3 census42.py --lookup 000001000110100101110000001011011010000010`. The [ledger](../results/strict42.csv) has seven 42-bit rows credited to these rules. The induction is handwritten. Tests check the recognizers and small reductions, and the zero check can time out. Failure of factor inclusion gives no converse inequality. These tests are sufficient conditions for strict numericality, with no ranking of the general guarded family.
