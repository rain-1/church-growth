# 506. A triangular clock can be a leaf of a much larger tree

The first two ranks left by the last graph and grammar passes share an operator. Their proofs use the triangular calculation from [294](294-words.md) and [485](485-candidates.md). The new step is a **closure theorem**. We can put arbitrarily many such clocks inside [the frame grammar](502-frames.md), on either side of applications, including inside the frames. Every finite expression in the enlarged grammar still has a normal form. This gives another **65 automatic proofs** at 38–41 bits.

## The first two cases

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets denote iteration. Use full normal-order β normalization without η. Only a literal $C_k$ scores k. Keep the highest score so far, starting at $-1$. Write $I x=x$, $K x y=x$, $D x=x x$ and

$$
P_j b=K^{[j]}b,\qquad T a=a(\lambda b.a(K b)),\qquad Q_r b=T^{[r]}b.
$$

Here $P_0=Q_0=I$. These are abbreviations for actual λ terms.

~~~text
21782022  00011001000110100110000110000111000110
          λm.m ((λa.a a) (m (λa.a (λb.a (λc.b)))))

22074027  00011001011000011000011100011000011010
          λm.m (m (λa.a (λb.a (λc.b))) (λa.a a))
~~~

At zero both yield I. For **21782022**, the result is $M(Q_n Q_n)$. Why does an operator applied to itself simplify so dramatically?

* $T(K u)=u$. Consequently $T Q_r=Q_r Q_{r-1}=T^{[r]}Q_{r-1}$ for $r\ge1$. The argument in the first equality is $\lambda b.T^{[r]}(K b)$, which reduces to the indicated abstraction.
* In $T^{[d]}Q_r$, with $d,r>0$, one such move changes $(d,r)$ to $(d+r-1,r-1)$. Starting with $(n,n)$ gives $T^{[n(n+1)/2]}I$.
* $T P_j=K^{[j]}P_{j+1}$. Removing the j wrappers takes precisely j more calls, so $T^{[j+1]}P_j=P_{j+1}$. The visit to $P_n$ occurs at exactly $1+\cdots+n$.

Thus $Q_n Q_n=P_n$ and **the answer is $P_{n^2}$**. The first clock counts down through powers, and the second counts up through projections. The result ignores $n^2$ operands. It never scores, even when it has two binders, since $P_1=K$.

For **22074027**, the result is $M(T^{[n]}D)$. Since $D(K b)=b$, we have $T D=D I=I$. For $n\ge1$ write $n-1=j(j+1)/2+r$, $0\le r\le j$. The answer is

$$
\begin{cases}
P_{nj}, & r=0,\\
K^{[j+1-r]}P_{j+1}, & r>0 .
\end{cases}
$$

Indeed the inner state is $P_j$ at a triangular number and a constant function between triangular numbers. A positive power of a constant function is itself. Both programs normalize at every input and both records are identically $-1$.

## The enlarged grammar

For **each** positive integer c let
$$
T_c a=a(\lambda b.a(K^{[c]}b)),\qquad Q_{c,r} b=T_c^{[r]}b,\quad r\ge1.
$$
Thus $T=T_1$. Allow the following closed trees up to β conversion.

1. Positive numerals and any $Q_{c,r}$.
2. $K A$ for a tree A.
3. $R_s(A_1,\ldots,A_k)=\lambda x y_1\ldots y_s.x\,A_1\cdots A_k$ with tree children. Both s and k may be zero. In particular $P_s=R_s()$.

Every singleton has a normal form. For a clock, start with a fresh b. Each application of $T_c$ to a term with a normal form headed by b appends an argument with a normal form, namely an abstraction whose body is that same neutral term applied to $K^{[c]}$ of the new variable. Induction suffices. Here and below a variable-headed term is called neutral.

**Theorem.** Every nonempty left-associated word of these trees converts to a tree. Consequently every finite application tree over the grammar normalizes.

The key is how we measure depth. Count just the nonempty R constructors on each root-to-leaf path and take the maximum. A constant wrapper costs **zero**. All projections have depth zero regardless of the number of ignored operands.

Induct on a depth bound h. Assume the theorem for words of strictly smaller depth, with the additional conclusion that the resulting depth is at most the initial maximum. First show that a **single** $T_c$ preserves the bound.

* On a constant, strip a wrapper. On $C_m$, $m>0$, the auxiliary argument $\lambda b.C_m(K^{[c]}b)$ gives $P_c$, so the result is $P_{cm}$.
* On $P_s$, the result is $K^{[s]}P_{s+c}$. On a clock $Q_{d,r}$, the auxiliary argument is $Q_{d,r-c}$ if $r>c$, I if $r=c$, and $P_{c-r}$ otherwise. This follows by cancellation of $T_d$ against K. Applying $T_d$ repeatedly to a projection or a wrapped projection stays in that class. Applied to a clock of smaller exponent it also reaches this class, by induction on r simultaneously for all c and d. For the latter induction, consume the first of the r pending $T_d$ calls on the smaller clock, then use the projection rules for the rest. No induction on the growing number of pending calls is needed.
* For a nonempty frame $Y=R_s(A_1,\ldots,A_k)$, its auxiliary argument $\lambda b.Y(K^{[c]}b)$ is $P_{s+c-k}$ when $c\ge k$, or $R_s(A_{c+1},\ldots,A_k)$ otherwise. In $Y$ applied to that argument we get s outside wrappers and the auxiliary argument applied to all k children. The latter application immediately exposes $A_1$, possibly under wrappers, with only other children as operands. Pending operands consume wrappers first. Any word left to process consists of children of depth at most $h-1$. The outer induction applies even if some children are duplicated. At depth zero this case cannot arise.

This proves the single-step claim, hence the same for any positive clock power. To normalize a word with all depths at most h, use the lexicographic vector of **counts of top-level trees at each depth**, highest depth first. A clock at the head consumes one tree and returns a tree of no greater depth than the operand. A constant discards an operand. A frame consumes its first operand by making that operand the new head, inserting only strictly shallower children for a nonempty frame. Ignore up to s following operands and set aside any leftover wrappers for the result. In each case the vector decreases.

A positive numeral acting on a clock multiplies its iteration count. Acting on a numeral gives a numeral and acting on a constant preserves it. A positive power of a frame is a frame by the composition argument in [502](502-frames.md). These steps also lower the vector. This finishes the induction. Arbitrary parenthesizations now follow by first treating the two subexpressions of an application.

The condition $c>0$ matters. At zero the added operator acts like squaring on abstractions, including itself, and the clock descent no longer holds.

## The automatic rule

[The recognizer](../tri506.py) tries the source and its bounded β simplification. [The evaluator](../frames502.py) enables the new leaves with `clocks=True`, leaving the baseline replays unchanged. It recognizes the literal $T_c$ by the shifted binder under c lambdas. The application theorem allows any recognized subword to be forgotten as a grammar member. It also permits $C_m T_c Y$ for a member Y, and $C_m T_1 D$ by $T_1 D=I$. The frame evaluator's right-block test sometimes applies a member to a fresh variable and then further members. The new clock case is safe by the neutral-head argument above. Constant wrappers, numerals and frames use the same proof as before.

We retain only normalization conclusions for this pass, with the inherited cutoff 16. Thus all accepted programs have computably bounded numerical records. This does not require discovering the individual early answers. The proof does not give strong normalization or an efficient evaluator. In particular the recognizer may use β conversion to erase an arbitrary divergent argument.

| Bits | New normalizers on the tail |
|---:|---:|
| 38 | [9](../results/round501/tri38.csv) |
| 39 | [13](../results/round501/tri39.csv) |
| 40 | [11](../results/round501/tri40.csv) |
| 41 | [32](../results/round501/tri41.csv) |

For all 65 matches we also ran the same frame search with the clock rules disabled, on the same syntax and with the same 1,000-unit budget. It closed none of the 65. This measures the marginal gain on this pool only.

Run `python3 tri506.py` to regenerate the list from earlier survivors and check the disabled-rule control and `python3 -m unittest test_tri506` to check concrete projection laws, the two ranked sources and negative controls. The induction is a mathematical argument, with no Lean formalization.
