# Six simultaneous columns and a diverging race of powers

These are the remaining structural arguments in [the minimum audit](172-minimum.md). In every case the input is $M=C_n$, $n\ge2$ unless stated otherwise. Normalize fully by β without η. Write $I x=x$, $Z=C_0$, $K a b=a$, $D x=x\,x$, $S a b=b\,a\,b$. Juxtaposition associates left. Square brackets count iterations. $K^r v$ means r unused binders around v.

The claim for each positive argument below is an upper bound on the numerical index by some fixed $F_{\omega^j}$ of [note 167](167-landmarks.md), hence the corresponding record bound in bits for a strict program. Exact tail laws are given where available. To see the bound it suffices to give a fixed algorithm with counted loops on data and first-order routines, by [the budget lemma](169-words.md). For three negative entries we give a specific failing input. All spellings can be checked in [the ledger](../results/ordinal40.csv) and [the source patterns](../blocks_bound.py).

## A self-application that computes the identity

**39.372, `six-columns`.**

```text
010001101000000101010111010110001100010
F a b = a b a (K b) I
answer = D F M
```

Put $X_0=M,\ X_{i+1}=F X_i$ and $P_j=K^j F$. The head steps give

$$
D F M= F M F(K M)I= X_n P_1 I(K M)I.
$$

The trick is to compute a row of six observations at once. For **every** $i\ge1$ it is

| t | I | $K I$ | $P_1$ | $P_2$ | $P_3$ | $P_4$ |
|---|---|---|---|---|---|---|
| $X_i t$ | I | $K I$ | I | $F I$ | F | $K F$ |

For the first row use $X_1 t=M\,t\,M\,(K t)\,I$. The power of I is I and the positive power of any constant function is itself. On $P_1$ use $F P_2 I=F(K I)I=I$. At $P_2,P_3,P_4$ the two further removals give $F I,F,K F$ respectively.

For the step write $X=X_i$. Each cell starts with the old value followed by $X,(K t),I$. For the first two cells we obtain $X(K I)I=I$ and $I(K^2 I)I=K I$. For the others,

$$
\begin{aligned}
I X P_2 I &= F I I=I,\\
F I X P_3 I &= X I (K X) I P_3 I=X P_3 I=F I,\\
F X P_4 I &= X P_4 X P_5 I I=F P_5 I I=F,\\
(K F) X P_5 I &= F P_5 I=K F.
\end{aligned}
$$

The temporary fifth wrapper is consumed directly. The third column therefore finishes the original program with $I I(K M)I=M$. The row is independent of both the external numeral and the internal level.

**39.361, `zero-orbit`.** For $F a b=a(b\,a\,a\,Z)$ put $Y_i=F^{[i]}F$. We have $F Z=Z$ and $Y_{i+1} Z=Y_i(Y_i Z)$ since $Z Y_i Y_i Z=Y_i Z$. Hence $Y_i Z=Z$ for all i and $D F M=F(Y_n Z)=Z$.

## A different identity by counting threes

**39.380, `word-original`.** The word prover bounds this one directly. We can go further and compute the exact tail.

```text
010001101000000101010111000110110001010
F a b = a (K b) a I b
answer = D F M
```

Since $M(K M)=K M$, we obtain $F(K M)F=M F$, so $D F M=M F I M$. Set $X_0=I,\ X_{i+1}=F X_i$. The answer is $X_n M$. The recurrence is

$$X_{i+1}b=X_i(K b)\ X_i\ I\ b.$$

For $b\in\{I,M\}$ and $0\le r\le i$, form $U_i(r,b)$ by starting with $K^r b$ and appending the triples

$$X_{i-k},\quad I,\quad (K^{k-1}b)\qquad(k=r,r-1,\ldots,1)$$

in that order. Unrolling gives $X_i b=U_i(i,b)$. We claim **every** $U_i(r,b)$ is b. Induct first on i and then on r. At zero wrappers the claim is immediate. Otherwise throw away the first r arguments, write $r=3t+e$ with $0\le e<3$, and set $s=r-t-1$. We have consumed t complete triples and e entries of the next one.

* At $e=0$ the head is $b\,X_{i-r+t}\,I$. The subscript is below i. The earlier identity $X_{i-r+t}I=I$ makes this head I even when b is M, since any number of repetitions fixes I.
* At $e=1$ the head is $b\,I=I$.
* At $e=2$ the next argument is $K^s b$ with $s\ge1$. Here $b(K^s b)=K^s b$ because positive iteration preserves a constant function.

In each case we are left with $U_i(s,b)$ and $s<r$. This proves both simultaneous identities. The output is M, despite an unbounded number of unused arguments appearing along the way.

## The same divergence argument rejects two programs

**40.481 and 40.823, `growing-power`.** Let $X_0=M$ and $X_{i+1}b=b(b(K X_i)b)$. Their respective answers are $X_n^{[n]}M$ and $X_n M M$. Set $n=3$ and write $A=X_1,B=X_2,C=X_3$.

Every positive-level operator is strict at the head in its operand. For any positive numeral N and every t,

$$X_{i+1}N=N X_i,\qquad X_{i+1}(K t)=t.$$

First prove **$A A^{[q]}$ diverges at weak head for every positive q**. Expansion gives

$$
A A^{[q]}=A^{[q]}\big((A^{[q-1]} M)A^{[q]}\big)
         = A^{[q]}(A^{[q r]}),
$$

where $A^{[q-1]}M=C_r$ is positive by the numerical rule.

Here the right side demands a higher power. We need some care because an infinite sequence of β conversions alone would not prove head divergence. The following invariant avoids assuming a fully evaluated exponent during lazy evaluation.

Put $U=K M$. Call a term p admissible when it sends U and every positive numeral to positive numerals up to β, and when for a fresh variable x it has a nonempty head reduction

$$p\,x\ \longrightarrow_h^+\ w\,((w\,U)\,w)\,\vec t,\qquad w\longrightarrow_h^* x.$$

The list of extra arguments can be empty. This prefix of head reduction is stable under substitution for x, stopping just before using the substituted head. A itself qualifies in one contraction. Admissibility is preserved by adding initial head reductions that lead to an admissible term.

If p is admissible and N is any term β-equivalent to a positive numeral, then $N p$ is admissible. The numerical claims follow by iteration. For the head claim, $N f x$ with fresh f and x has normal form $f^m x$ for $m>0$. Thus head reduction exposes $f\,t_1$, with $t_1$ normalizing to $f^{m-1}x$. Repeat inside the argument, ending with $t_m\longrightarrow_h^* x$. Substitute p for f. On each exposed $p\,t_i$ use the prefix property to reach $w_i((w_i U)w_i)$ followed by extra arguments. Chase $w_i$ to $t_i$. If $i<m$ that exposes the next p with its operand, with all earlier arguments trailing. At the last occurrence stop at $w_m((w_m U)w_m)$ with $w_m\longrightarrow_h^*x$. This proves the prefix property, including for numeral terms whose iteration counts are never explicitly evaluated.

For any two admissible terms p and v, the head of $p\,v$ therefore reaches a new pair $w\,((w\,U)\,w)$ with possible trailing arguments. Here w reduces by head steps to v and is admissible. Since $w\,U$ yields a positive numeral, the second operand is admissible too. Each move consumes a positive number of head contractions. Iterating gives genuine weak-head divergence. Taking v to be a positive composition power of A is legitimate by using a literal numeral as the power constructor, or β conversion of the whole divergent term.

Now $B A^{[q]}=A^{[q]}((A^{[q-1]} A) A^{[q]})$ diverges for every positive q. For $q=1$ the inner call is $A A$. Otherwise $A^{[q-1]} A$ already diverges. Every A and B step demands its operand. For $p\ge2$,
$$B B^{[p]}=B^{[p]}((B^{[p-1]} A)B^{[p]})$$
diverges by $B A$. Also $A B=B(M B)=B B^{[3]}$, so $B B=B(A B)$ diverges. The final calls are now short.

* 40.823 gives $C M M=B^{[3]}M$. The first B gives $A^{[3]}$ and the second diverges on it.
* 40.481 gives $C^{[3]} M$. First $C M=B^{[3]}$. Then $C B^{[3]}=B^{[3]}((B^{[2]} B)B^{[3]})$ diverges by $B B$, and the outer C demands it.

The [automatic rule](../blocks_bound.py) allows a different seed $X_0$ and different final numerals. Each may be any nonempty application tree of M. At input three they all have index at least three. In the proof replace the M in U by the seed. Then $A$ still sends every positive numeral to a positive numeral, $A B=B(B^{[r]})$ for seed index r, and the final argument works for any $C^{[p]}Y$ or $C Y W$ with $p\ge2$ and Y, W numerical of index at least two.

Weak-head divergence is invariant under β equivalence for these **closed** terms by head standardization. The displayed equations outside the prefix argument only transfer established divergence or use explicit head demand.

**40.331, `one-binder`.** Start at $K M$, update $X\mapsto\lambda c.X\,c\,c$ a total of $((M M) M) M$ iterations, reading this numeral as the count. At input two there are at least two iterations. The first operator is $\lambda c.M c$ and the second is $\lambda c.M c c$. Under its one binder the latter exposes the variable c with arguments. Further iterations just append c. The result cannot be a Church numeral.

## When the apparent higher-order loop is only precomposition

For each source in this section fix n. All numerical arguments below have indices at least two.

**40.824–827, `precompose`.** Put $X_0=M,\ X_{i+1}c=X_i(\theta c)$, with $\theta c d$ one of

$$d(c\,d),\qquad c(d\,d),\qquad d\,c\,d,\qquad c\,d\,d.$$

Then $X_n M M=M(\theta^{[n]}M)M$. Each $\theta$ constructs an ordinary numerical routine from an ordinary numerical routine. In the third case d iterates c on d. In the other three cases only numeral powers and a call of c are needed. Iterate this **fixed** builder n times, then use the resulting map n times. This illustrates how similar source syntax can hide a much lower level than the [41-bit example](167-landmarks.md).

**40.809, 812, 813 and 995, `ignored-*`.** The answer is $X_n M M$ where $X_0=M$ and $X_{i+1} a y$ is respectively
$$
X_i\,y\,(y\,y),\qquad y\,(X_i\,y)\,y,\qquad y\,X_i\,y\,y,\qquad y\,X_i\,y\,y\,y.
$$
For 995 the source is $(\lambda a.a\,a\,a)G$ with $G b c d=d\,b\,d\,d\,d$. Applying it to M gives $M G M M M$. In all four cases the first update ignores a. On numerical y each first row is a finite numerical calculation using M, y and their iterations. Write $X_i a y=C_{g_i(v)}$ for $y=C_v$ and $i\ge1$. The next row indices are, in order,

$$g_i(v^v),\qquad g_i^{[v]}(v),\qquad g_i(v),\qquad v^{g_i(v)}.$$

In the last two cases positive iteration of an argument-ignoring function gives that same constant function. Again a first-order routine suffices as the evolving state.

**40.857, `constant-builder`.** Let $U_b d=d(b\,d)$. The update is $b\mapsto b(K U_b)$, starting from M, with three final copies of M. The first two states are $K U_M$ and $U_M$. Since $U_b(K v)=v$, each later state is $U$ applied to the previous one. These are unary numerical maps, and the final two surplus applications are numerical powers.

**40.903, `two-projections`.** Let $F a b=b(a(K^2a)b)b$. Then $F F M=M(M F M)M$. For $X_i=F^{[i]} M$, the first map sends any numeral y to $y(K M)y=M$. Moreover $X_i(K^2 X_i)=X_i$ for $i\ge1$, because the two arguments supplied to the double constant are ignored. So $X_{i+1}y=y(X_i y)y$ for $i\ge1$. Build the maps, then iterate $X_n$ on M.

## Two forms of self-application

**40.676, `oracle-word`.** Start with $b_0=K M$ and put
$$b_{i+1}=b_i b_i(U_{b_i}),\qquad U_b c=c(b c).$$
The answer is $b_n M$. To compute the self-pair, admit any Y acting on numerals of index at least two by a numerical map y. Maintain a **finite list of instructions** $P_i$ sending y to the index of $b_i Y$. Start at n with an empty list. Instructions may call y on the current integer, or call an earlier numerical routine on it. Write $f_i$ for the action of $b_i$ on numeral indices. Initially $f_0$ is constantly n. Then

1. Run $P_i$ with y replaced by $f_i$ to obtain $r_i$, the index of $b_i b_i$.
2. On input of index x, $U_{b_i}$ acts by $a_i(x)=f_i(x)^x$. Hence $f_{i+1}=a_i^{[r_i]}$.
3. On input Y the first $U_{b_i}$ gives $Y(b_i Y)$. So $P_{i+1}$ appends one call to y and $r_i-1$ calls to $a_i$.

All indices stay at least two. This constructs the exact index without ever iterating a general operation on arbitrary function transformers. For an explicit implementation keep the list of earlier counts $r_j$. An instruction $a_j$ is computed by building the numerical maps through stage j from the counts alone by step 2. Thus the list has ordinary data, its interpreter is a fixed recipe, and the budget lemma applies even when the list length depends on n.

**40.677, `triangular`.** Replace $U_b$ in that update by $S b$. Now the answer is always M on this tail. Put $V=K M$, $A_1=S V$, $A_{j+1}=S(A_j^{[n]})$. The following three identities hold for all positive powers.

* $A_j V=V$ and $A_j M=M$.
* For $j\le i$, $A_j^{[p]} A_i^{[q]}=M$.
* For $j>i$, $A_j A_i^{[q]}$ is a positive power of $A_i$.

Induct on the greatest subscript h. First $A_h V=V$ since $V\,t\,V=M V=V$. Also $A_h M=M$ by applying the previous seed repeatedly to M, including V for the base. For $i<h$, expand $A_h A_i^{[q]}=A_i^{[q]} A_{h-1}^{[n]} A_i^{[q]}$. The lower triangle already proved gives $M A_i^{[q]}$, a power of $A_i$. This remains true under repeated $A_h$. Finally prove $A_j A_h^{[q]}=M$ in increasing j through h. At one the inner $A_h^{[q]} V$ is V, which returns M. Thereafter $A_h^{[q]} A_{j-1}^{[n]}$ is a power of $A_{j-1}$ by the preceding calculation. Its action on $A_h^{[q]}$ gives M by the previous j. Extra left copies preserve M. This fills the triangle, including the diagonal. Thus $b_j=A_j^{[n]}$ for $j\ge1$ by the self-pair equation.

## The right base survives

**40.921, `fixed-right`.** $F a b=b\,a\,b\,(a I)\,b$. The answer is $F F M=(M F M)(F I)M$. From I or M, applying F to a right-base block produces another such block. In the marking of [note 116](116-right.md) the argument b has mark 1 and the old block mark 0. No application joins two 1 children and the whole rightmost mark is 1. The right-base lemma therefore computes the index by a table on a finite square of heights, as in [note 170](170-blocks.md).

**40.909, `moving-right`.** Now $F a b=b\,a\,(S b)\,b$. Then $F F M=(M F(S M))M$. Put $X_0=S M,\ X_{i+1}=F X_i$. Make a separate class of towers B by starting with numerical blocks and closing under S and positive powers. These towers satisfy the right-base lemma. For every i prove both that $X_i B$ keeps B's base and that $B X_i$ is a power of $X_i$.

At zero both assertions follow from the lemma. For the first assertion at $i+1$, $B X_i$ is a power of $X_i$, so its action on $S B$ preserves that base. Applying the resulting power of $S B$ to B gives B's base. For the second assertion, induct inside this level on tower height. A numeral on $X_{i+1}$ simply repeats it. For $B=S V$, the answer is $X_{i+1} V X_{i+1}$. Its first part has V's lower base by the first assertion, so use the inner induction. For a power of $S V$ acting on a power of $X_{i+1}$, the first part now iterates $X_{i+1}$ on V, still preserving V's base. The same induction works for arbitrary positive exponents on the right, and then for each further left copy. Thus the inner calculation is a counted height loop on ordinary data with access to the first assertion as a routine. The outer loop updates a pair of first-order routines, as required.

## Four short exact laws

**40.174, `erase-I`.** Set $A b c=b\,c\,I$ and $X=M A$. The answer is $X(X(K X))$. Applying $X t$ to c supplies $t\,c$ with n copies of I. Thus $X(K X)c$ is X followed by n copies of I, equal to I for $n\ge2$. The answer is $X(K I)=K I=Z$.

**40.393 and 394, `successor-left` and `successor-right`.** Start at M and replace b with $\lambda c.b(L_c)c$, where $L_c d e$ is either $d(c e)$ or $c(d e)$. On a numeral b of index p the result is $C_{p+1}$ by composing with c on the right or left p times starting from c. The output is $C_{2n}$.

**40.648, `double-constant`.** Let $J x=K^2 x$, $X_0=K M$ and $X_{i+1} b=b X_i J$. Then $X_i J=K X_{i-1}$ for $i>0$ and $X_i(K X_j)=X_j J$. The answer $X_n M=X_{n-1}^{[n]}J$ counts down exactly to $X_0 J=M$.

## Replay

```sh
python3 -m unittest test_ordinal40.Equations
python3 ordinal40.py
```

The latter also requires the Lambweh lookup described in [note 172](172-minimum.md). The structural matches check that the correct equations are invoked. Small reductions test the exact laws. The inductions and asymptotic bounds here are mathematical proofs, separate from the software tests.
