# 604. A parity table finds a loop in a reversed argument

~~~text
36.9680643   000101011000000101100001101110101010
P m = m (λa b.b (λc.c a) b) m m
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost and use full normal-order β reduction without η. Only a literal $C_j$ earns j. At every **odd** n from three, the output normalizes to a nonnumerical power. At every **even** n from six it has no full normal form. Thus the running numerical maximum is eventually constant.

This works with independent pure input trees as seed and last operand and a product of pure input trees as iteration count. Such trees consist only of copies of m and application. On input $n\ge2$ they give numerals with index at least n and of the same parity by exponentiation. The proof uses just these two facts.

## The equations

Start at the seed $X_0$ and put $Y_i z=z X_i$, $X_{i+1}b=b Y_i b$. The answer on a clock h and final numeral N is $X_h N$. Write $u[v]_p$ for u with p further operands v. For $i,j>0$,

$$
X_i C_p=C_p[X_{i-1}]_p,\qquad
X_i X_j=X_{i-1} X_{j-1} Y_{i-1} X_j,\qquad
X_i Y_j=X_j X_{i-1} Y_j.
$$

Put $D_i=X_i X_i$ and, for $i\ge1$, $A_i=X_i X_{i-1}$. In particular $D_{i+1}=D_i Y_i X_{i+1}$. When $D_i=C_t$, this is $X_{i+1}[X_i]_t$. When $A_i=C_a$, the adjacent product $A_{i+1}$ is $X_i[X_i]_a$.

## Odd indices

Write N for any odd numeral of index at least three. Positive powers below have odd counts. We prove that $D_i,A_i$ are numerical for $i\ge1$ and that $X_i$ swaps numerals and powers of $X_{i-1}$, allowing the two classes to coincide at one. At height one $X_1$ preserves numerals, $D_1=X_1[X_0]_t$ for the index t of $D_0$, and $A_1$ is numerical.

Suppose the claims through i hold. Appending two $X_i$ operands to a numeral gives a numeral. Indeed $C_p X_i X_i=X_i^{[p-1]}D_i$, with an even number of calls. Thus $X_{i+1} C_p$ gives a power of $X_i$ and $A_{i+1}=X_i[X_i]_a$ is numerical. Likewise $D_{i+1}=A_{i+1}[X_i]_{t-1}$ is numerical.

For the other half of the swap, $X_i$ sends every odd power $Y_i^{[r]}$ to another such power. Indeed

$$X_i (Y_i^{[r]})=A_i[X_i]_{r-1}(Y_i^{[r]}),$$

and the prefix before the final operand is numerical. Therefore for $U=X_i^{[p]}$, $U Y_i$ is a power of $Y_i$. Now $X_{i+1} U=U Y_i U$ appends an odd number of copies of $X_i$ to U. The first gives a numeral by the diagonal, and further pairs preserve it. This completes the induction.

Thus $X_h N$ is a positive power of $X_{h-1}$. It normalizes with only one initial binder since each positive level sends a variable-headed term with normalizing children to another such term.

## Even indices

Here is the unexpected cycle discovered by [the table evaluator](../returns602.py). All numerals and all counts called long are even and at least two. Write $P_i$ for a long power of $X_i$ and $Q_i$ for a long power of $Y_i$.

$$
\boxed{X_2 Y_3=X_3 X_1 Y_3\ \longrightarrow^*\ P_2 Y_3.}
$$

The result contains the original call. All terms are nonerasing, so a reachable infinite reduction precludes full normalization by [the nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization). The following verifies the finite inputs to this cycle. Here membership in a class means reduction to some representative.

1. $X_1$ preserves numerals and $D_1$ is numerical. Two appends of $X_1$ to a numeral yield a numeral by $C_p X_1 X_1=X_1^{[p-1]}D_1$. Therefore $X_2$ preserves numerals, $A_2=X_1[X_1]_a$ gives $P_1$ and $D_2=X_2[X_1]_t$ is numerical. For the latter the first operand gives $P_1$, the second a numeral and the rest pair off. Now pairs of $X_2$ also preserve numerals.
2. $X_1$ sends $Y_0$ or $Q_0$ to $Q_0$, since $(Y_0^{[r]})Y_0$ is numerical. Thus $X_1 X_2=X_2 Y_0 X_2=X_1^{[s]}Y_0 X_2$ with s the seed index, which gives a numeral by appending an even number of $X_0$ to $X_2$. Hence $X_3 X_1=X_2 X_0 Y_2 X_1$ reduces to $X_1[X_2]_r$ with r long. This gives $P_2$, proving the boxed return.
3. $X_2 Q_2$ gives $Q_2$. For count r the calculation is $A_2[X_2]_{r-1} Q_2$. The first $X_2$ supplied to $P_1$ yields a numeral by step 2. Subsequent pairs preserve it. Now $X_1 Q_2$ gives $Q_2$ too, since its expansion is $(X_2 X_0)[X_2]_{r-1} Q_2$ with prefix $P_2$ before the last operand. On bare $Y_2$, $X_1 Y_2=X_2 X_0 Y_2$ also gives $Q_2$.
4. Thus $A_3=A_2 Y_2 X_2$ gives $Q_2 X_2$, hence $P_2$ by the even appends to $X_2$. As before $D_3=X_3[X_2]_t$ is numerical. But $D_4=X_4[X_3]_t$ contains $X_4 X_3=A_3 Y_3 X_3$, which contains the boxed cycle after expanding $P_2$.

Every later diagonal exposes the preceding one. Moreover $X_h C_p$ contains $X_{h-1} X_{h-1}$ after the first two appends, since $p\ge2$. This gives the stated tail. The argument for divergence only needs nonnormalization of a subterm in a nonerasing expression.

## Replaying discovery

Run **python3 -B returns602.py**. The interpreter stores $X_i$ and $Y_i$ at codes $2i$ and $2i+1$. It distinguishes one copy, a positive even count and an odd count of at least three. Each product checks both child calls. In a power it takes the minimum required number of steps and verifies that two further steps restore the class. Encountering a live ancestor in a mandatory call finds a candidate return. Encountering one in an optional period check is inconclusive and rejects the calculation. The odd table is checked through height 25. The even table returns the cycle at height four. The proof above justifies its infinite use without relying on search exhaustion or on extrapolation from the odd table.
