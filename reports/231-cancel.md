# How two enormous stacks return one

At rank 295123319, [42-bit row 17](../results/42/frontier.csv) is `000100011010010110011010000001110000110110`. Its output is **Church one for every input**, including zero. The [new prover](../cancel42.py) settles ten 42-bit programs and three at 43–44 bits. Its three basic operations cancel two matching stacks, consume a whole word under a binder, or remove layers by self-application.

We use full β-normalization up to α-renaming without η. Write $M=C_n=\lambda f z.f^{[n]}z$, $K a b=a$, $I a=a$, $D a=a a$, $R a b=b a$. Brackets count composition powers. All families below assume $n\ge1$ and require a separate check of a literal numeral at zero. Positive application trees over M give positive numerals by $C_u C_v=C_{v^u}$, so a sequence of nested numeral iterators on a fixed map multiplies their positive counts.

## Two equal stacks

Write $S a b=a(R b)$ and let X be the k-fold composition of S for any $k\ge1$. Row 17 applies $M(M M)$ to S and applies the result to itself. For positive n the count is $k=(n^n)^n$. At zero $M(M M)=I$ so $X=S$.

For arbitrary a and b,

$$
X a b=a(R^{[k]}b),\qquad (R a)(R b)=(R b)a=a b .
$$

The first identity is induction on k. The second gives cancellation one pair at a time. In particular

$$
X X=\lambda b.X(R^{[k]}b)
     =\lambda b c.(R^{[k]}b)(R^{[k]}c)
     =\lambda b c.b c=C_1 .
$$

Both binders are produced by actual applications of S. This matters because the one-binder identity is not a literal Church numeral. A further numeral operand T is also safe, since $C_1 T$ β-normalizes to T, including $T=C_0$. This accounts for rows 17, 48, 100, 187 and 189. The rule checks identical operators before cancellation. It makes no prediction for unequal stacks.

## Appending a word twice

For a fixed word W of at least two operands, each I or a positive numeral, with last operand I, put

$$
B a b=a\,b\,W,\qquad X=B^{[k]},\qquad k\ge1 .
$$

The word denotes separate operands on the left-associated application spine. The programs return $X(K X)$. Rows 22 and 23 use $W=(M,I)$ and $(I,I)$ respectively with $k=n$.

With b fresh, $X(K X)=\lambda b.X\,W\cdots W$ with k copies of W. Write the concatenated word as $u,v,\ldots$. The first two operands let X act, giving $u\,v$ followed by k inserted copies of W and the rest of the original word. The resulting word still ends in I. Every left-associated product before that last operand reduces to I or a positive numeral, by $I a=a$ and $C_i C_j=C_{j^i}$. Either one applied to I gives I. The unused binder therefore makes the result $K I=C_0$.

Requiring two letters protects the short case $k=1$. If W is just I then $X I=\lambda c.c I$, which does not give the needed identity. This is a regression test.

## Removing a layer by self-application

Let $S_0$ be a positive numeral or zero, and $S_{i+1}=R(K S_i)$. Then

$$
D S_{i+1}=(K S_i)(K S_i)=S_i.
$$

A diagonal clock equal to the construction depth returns the seed. A larger clock is safe on a positive seed, since remaining applications of D are numerical self-powers. This proves rows 33 and 57. On positive inputs row 33 returns zero and row 57 has index $F^{[n^2-n]}(n)$ for $F(x)=x^x$. A further D on zero would give I. The prover checks equality of the count factors at zero seeds.

There is also a three-layer variant with positive seed and fixed positive numeral T. Define $S_{i+1}b=b(K S_i)T$. Then $S_{i+1}T=S_i$ since $T(K S_i)=K S_i$ by positive repetition. Substitution gives

$$
D S_{i+1}=S_{i+1}(K S_i)T=S_i T T .
$$

This removes three layers when available and otherwise reaches a positive numeral. At least as many diagonal steps as construction steps suffice. Multiset inclusion of the count factors proves the clock comparison because every remaining factor is at least one. This variant was used at 44 bits.

## Erasure before the self-call

In row 32 let $Y a=A\,a\,B\,(K(a a))$ with A and B positive numerals, both M in the example. For a positive numeral T, $A T B$ is positive, so $Y T=K(T T)$. On a constant wrapper $K U$ for U positive numerical, $A(K U)B=U$, and $(K U)(K U)=U$, hence $Y(K U)=K U$. Thus $A Y B=K(B B)$, because the first Y takes B to that fixed wrapper. It follows that

$$
Y Y=K(B B)(K(Y Y))=B B .
$$

The occurrence of $Y Y$ on the right is erased without having to establish its value. This gives an explicit β-reduction to a numeral, and further D steps preserve positivity. With $A=B=M$ and n diagonal steps, the index is $F^{[n]}(n)$.

## Checks and limitations

Run `python3 -m unittest test_cancel42 test_census42` and `python3 census42.py --lookup 000100011010010110011010000001110000110110`. The [strict ledger](../results/strict42.csv) lists every program under `cancel42`. These are sufficient tests for literal numerical output, with handwritten inductions and a bounded reduction check at zero. Their success does not imply strong normalization of every reduction sequence. No timeout is taken as proof of failure.
