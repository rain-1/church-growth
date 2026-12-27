# 292. Six partial rivals survive the first comparison

[The minimum theorem](283-minimum.md) leaves a different question open. Can any other partial program through 33 bits keep up with the reset? A single divergence witness disqualifies a total rival. It gives no reason for a partial rival to lose.

Use full β-normalization without η on $M=C_n=\lambda f x.f^{[n]}x$, and retain the largest index of a literal numeral returned through the cutoff. The empty record scores $-1$. Of the 83 programs set aside by a divergence witness at exactly 33 bits, **77 have records eventually below the reset**. The others have known failures but no comparison here.

| BLC | Proven failure at | Related argument |
|---|---:|---|
| `000101100001101000000101101110110` | 4 | [Square of appenders](288-square.md) |
| `000101100001100000010110111011010` | 4 | [Coupled calculation](141-loop.md) |
| `010001101000000101110011011000110` | 6 | [Multiples of three from six](286-reject.md) |
| `010001101000000101011101011000110` | 7 | [One modulo six from seven](286-reject.md) |
| `010001100110100000011001011011010` | 2 | $T(T T)$ with $T t a=a(a t a)$ |
| `010001100110100000010110110011010` | 2 | $T(T T)$ with $T t a=a t(a a)$ |

The first 35 programs excluded at 30–32 by individual failures already have primitive recursive bounds by [note 284](284-small.md). So the table is also sufficient for the entire budget. No claim that these six set large records is intended. We would need to control all their successful inputs.

## Turning an input test into an infinite proof

The first 36 exclusions in this argument use [the demand tables](106-tables.md). The input is now a literal numeral of unknown index $n\ge2$. The computation may forget this information and use the N row, which holds at every such index. It must **never infer a literal numeral from the N row**. General inhabitants of the row need only satisfy the application inequalities.

[The prover](../rivals33.py) keeps ordinary closures, table tags and a separate literal-numeral tag. Two literals give another literal. A literal acting on a closure can store a pending repetition. On an operand, perform two steps, then require a table tag with a third step proved to preserve that tag on arbitrary members. This induction covers the unknown count. If it fails, forget the result. Concrete application of an abstraction is substitution. Closure admission into A uses the original table's finite-budget proof, weakening captured values to their tags. In particular neither an iteration count nor the number of copies of an input is guessed.

The recorded `table` fields are probe count, the five entries of A in column order and the source variant, zero for original and one for simplified. The two rows `00200` and `00211` alone cover 35 cases. The remaining case uses `11211`. The 25 zero-probe rows prove weak-head divergence throughout the tail. The other 11 force divergence with one arbitrary further operand. That suffices to rule out a numeral. In general we allow two, since $C_k I I$ always normalizes.

## An increasing power in place of a loop

A new rule solves **22** further cases. Let $K x y=x$ and let $[r]$ denote r-fold composition. For any positive c,d,j consider

$$
S x = \big(x^{[d]}(K(x^{[j]}))\big)^{[c]},
\qquad P_r=S^{[r]} .
$$

An exponent one in the source means use the expression itself. In this argument powers of known abstractions can be written as lambdas by forward β reduction. The clocks c,d,j are independent. In the syntax test each is either one or a product of positive numeral indices obtained from application trees of the input. Work at $n\ge4$, so each nontrivial clock is at least four.

Let L mean that applying a term to any argument fails to reach a weak head normal form. It need not diverge before that application. To expose $S x$ **on an argument** we must expose x on an argument. In fact applying the outer c-fold power starts at its base and $x^{[d]}$ starts with x. Thus S preserves L. The key identities, with u a known abstraction, are

$$
S(K u)=u^{[c]},\qquad
S P_r = \big(S^{[rd-1]}P_{cjr}\big)^{[c]} .
$$

To see the second, the inner power is $S^{[rd]}$ applied to $K(P_{jr})$. Spend its first S by the first identity. If $rd\ge2$, obtaining a weak head answer on an operand now forces $S P_{cjr}$ on some operand. The same condition holds at the new exponent. Repeating gives an infinite chain of mandatory calls. Each cycle spends a genuine head contraction. As in [note 250](250-escape.md), finite forward reductions elsewhere cannot increase the remaining head length of a terminating computation. Thus $S P_r$ has property L, even when the successive exponents are all different.

For $d=1$ the initial square $S S$ gives $P_{c^2j}$. When $c=j=1$ this is S itself. Otherwise a second outer S already forces the divergent regime. These facts give the following implementation.

* Keep S, a power P of this same S of exponent at least two, a literal numeral, L, ordinary closures and an unknown tag. Each fresh S carries a distinct token for its captured clocks. A paired rule requires the same token.
* S or P acting on P returns L. Acting on S also returns L if $d>1$. Otherwise use the preceding square calculation and propagate it through any further copies.
* Applying an L value to anything gives L. S, P and positive numerals all send L to L. A literal numeral on S or P produces P.
* A counted loop may run three steps and establish L, then verify preservation on arbitrary L. Alternatively a repeated right argument can be frozen once outside the loop. All clocks here guarantee at least three steps. Unknown or exhausted proof search cannot establish a classification.

When powers are represented by lambdas, the equations involving a one-fold composition of an abstraction follow by reducing the body under its binder. For the unbounded demand, one can also expand $S^{[rd]}$ literally as rd nested copies. The innermost step on the constant produces the longer power, and each remaining outer S forces its argument on an operand. This avoids any assumption that weak-head evaluation normalizes the powers first.

## Thirteen remaining reductions

These names match the complete terms in [the ledger](../results/partial33/rivals.csv). Keep $n\ge4$, write $I x=x$, $R x y=y x$ and use a strict map to mean that applying it forces its operand to weak head. Throughout, infinite chains of demanded calls use the same head-length argument. We only need a bound conditional on numerical success.

**nested and thread.** Put $T x=x(K(M x))$. In particular $T(K u)=u$. In the first row put $Y x=x(T x)$, and in the second put $Y x=x(K(T^{[n]}x))$. Both are strict, as is T, and $Y(K u)=u$. Write $P_r=Y^{[r]}$. Then

$$T P_r=Y^{[r-1]}P_{nr}.$$

For $r\ge2$ this demands $Y P_{nr}$. Conversely $Y P_r$ demands $T P_r$ in both versions. In the first case $Y P_r=P_r(T P_r)$. In the second $Y P_r=Y^{[r-1]}(T^{[n]}P_r)$. This proves divergence. In `nested` start at $Y Y=Y(T Y)$ with $T Y=M Y=P_n$. In `thread` iterate $X\mapsto X(\lambda b.b(K(X b)))$ from M. The first state is $T^{[n]}$, then $T^{[n]}Y$. Now $T Y=M Y=P_n$, so the second T already forces the cycle. All subsequent updates demand the previous state.

**unit.** For $A x=x I(K x)$, $P=A^{[n]}$, the program gives $P P$. A cycles $I,K I,K^2 I,I$. Thus $A P=P I(K P)$ is either I, $K I$ or $K P$, depending on n modulo three. The first two stay on the cycle, which contains no numeral of index above one. The last occurs at multiples of three. Then
$$A(K P)=P(K^2P)=A^{[n-1]}P=A^{[n-2]}(K P).$$
Since A is strict and $n\ge3$, the second step of $P P$ diverges.

**middle.** Here $A x=x M x$ and $A A=M M M A=P=A^{[q]}$ for a positive q. The result $A(K P)$ reduces directly to $P(K P)$, forcing $A(K P)$ again by strictness.

**inside and outside.** Both iterate from $K M$. The update $X' b=b(X X b)$ gives just one leading binder before a rigid b. For $X' b=X X b b$ the first state is $A b=M b b$. Then $A A=A^{[n]} A$ forces itself since A is strict. The second state fails on every operand, and this persists.

**append.** Iterate $X' b=X X(R b)$ from M. Write $p=n^n$ and $a[v]_p$ for p successive arguments v. The first state A satisfies $A b f=f[b]_p$. The second satisfies
$$B b=A A(R b)=A b[A]_{p-1}=A b[b]_{p-1}[A]_{p-2}.$$
Consequently $B B$ reduces to $B[B]_{2p-2}[A]_{p-2}$, a head recurrence with additional arguments. The third and all higher states fail on every operand.

**double.** Iterate $X' b=X(K X)(b b)$ from M. The first three states are $K M$, $A b=M(b b)$ and $B b=A^{[n]}(b b)$. Now $B B=A^{[n]}(B B)$ fails on every operand, since $A u$ on an operand forces $u u$ on an operand, hence u on an operand. The fourth state on b gives $A^{[n]}B(b b)$ and therefore demands $B B$ on an operand. The property persists.

**prefix.** Iterate $X' b=X X b(K b)$ from M. The first state is S of the power theorem with $d=n^n$ and $c=j=1$. The second state already supplies an operand to $S S$, which has property L. Higher states inherit the failure.

**padding.** Put $U a b=a a$ and iterate $X'=M X U$ from M. The first state is $U^{[n^n]}$. For every $i\ge1$ we have $U^{[i]}U=K(U U)$ by induction. Thus the second state is $K(U U)$ and all later states have the same reduct. Its leading unused binder rules out positive numerals.

**reset-loop.** For $T t a=a(t t)(K a)$ put $D=T T$. Then $D a=a D(K a)$ and D is strict. The first three steps in $D M=D^{[n]}(K M)$ give $K^2 M$, M, then $D M$ again.

**diagonal.** For $T t a=a t t(K a)$ put $Y_0=T$, $Y_{i+1}=T Y_i$. All positive levels are strict. The answer $T T M=Y_n(K M)$ becomes $Y_{n-1}^{[n]}(K^2 M)$. Every positive level takes $K^2 M$ to $K^3 M$ and then M. The third step therefore demands $Y_j M$ with $j=n-1\ge2$, hence $Y_{j-1}Y_{j-1}$ since $Y_j M=Y_{j-1}^{[n]}Y_{j-1}(K M)$. Every diagonal $Y_i Y_i$ demands $Y_i Y_{i-1}$ and hence the preceding diagonal for $i>1$. At the bottom $Y_1 T=T T T(K T)=Y_1 T(K T)$.

**under-binder.** Put $S_m a=m(m(K a))$ and $T m=m S_m$. The program is $T T$. It takes a head step to $T S_T$. But $T(K a)$ reduces to a, so under the binder $S_T a=T(T(K a))$ reduces to $T a$, then to $a S_a$. Thus $S_T$ reduces back to T. This rules out weak head normalization before the Church input is even needed.

## Six simpler bounds and replay

The three `identity-tail` programs have the form $M(K M)V$ after a finite expansion, with V possibly divergent. At zero this forces V and the recorded loops apply. For every positive input the first K discards V and the answer is M. A fourth program has an unused first output binder, a fifth uses [tail flow](286-reject.md) from five, and the [weighted swap](291-swap.md) scores only at zero.

Run `python3 rivals33.py` after [the main audit](283-minimum.md). In [rivals.csv](../results/partial33/rivals.csv) the divergence column is a proof of failure at one input. The bound column is separate. Only `?` rows lack a record comparison. The table and power rules are automatic, while the thirteen reductions above and the identity cases use syntax dispatch. The unbounded inductions are handwritten.
