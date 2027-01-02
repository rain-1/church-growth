# 684. A 40-bit program between the second and fourth diagonals

> **Update.** [The opposite ordering is now solved](686-reverse.md). It beats both programs studied here.

[35–40 bit search](683-search.md) · [Symbolic replay](../mixed684.py) · [Tests](../test_size683.py) · [The 39-bit neighbour](486-constructions.md)

The [old queue](../results/round636/remaining.csv) contains two programs just 342 ranks apart. This note solves the first, **40.110713569**. It reaches the third diagonal. The opposite ordering, 40.110713911, remains a separate question.

~~~text
0001011000011000000101011011011101111010
λm.m (λx.x (λa b.b a x m)) m
~~~

Give the closed program the free Church numeral $C_n=\lambda fz.f^{[n]}z$. Score the unshared BLC size S of its entire normal-order β-normal form, without η. Write $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and $P_i(x)=F_{\omega\cdot i}(x)$ with $P_{i+1}(x)=F_{\omega\cdot i+x}(x)$. Thus $P_1$ is Ackermann. Brackets denote iteration.

**Theorem.** The program normalizes on every input. It returns a numeral precisely on the multiples of three. For $r=\lfloor n/3\rfloor$ on a sufficiently large tail,
$$
  P_3^{[r-1]}(n) < S(n) < P_3^{[2r+1]}(n).
$$
In particular its output eventually beats **each fixed iterate** of $F_{\omega\cdot3}$ and falls below $F_{\omega\cdot3+1}$. These are pointwise inequalities even on the two nonnumerical progressions. They do not determine the sharp iteration count.

The [39-bit duplicate](486-constructions.md) wins this comparison. It uses `b a x x` at the innermost application. Changing the last x to m costs a bit, and the extra bit **loses an entire diagonal**. The first occurrence of x can select a growing instruction. The subsequent original input m evaluates that instruction immediately. We can see this in the types of the intermediate results.

## The two numerals in a round

Keep $O=C_n$ fixed for the entire computation. Start a round at $V=C_s$, where $s\ge n\ge2$ can be enormous. Put
$$
T_X\,a\,b=b\,a\,X\,O,\quad A=T_V,\quad U=\lambda z.A^{[s]}z,\quad B=T_U,
\qquad E_i=A^{[i]}B,\quad D_j=B^{[j]}V.
$$

One update is $X\mapsto X T_X$. The first two results are U and $E_s$. The third reduces to
$$
 E_s T_{E_s}=V\,E_{s-1}\,E_s\,O\,O .
$$
Indeed $E_i b=b E_{i-1}V O$ for positive i. The first two results have normal forms. With $v=5s+6$, $m=5n+6$, their exact sizes are
$$
 |U|=4+s(11+v+m),\qquad |E_s|=15+|U|+m+s(10+v+m).
$$
Each layer wraps its payload in $\lambda b.b\,(\cdot)\,V\,O$. For U, its single free seed occurrence also moves one binder deeper per layer. Its second binder has a head with three operands. The other state has just one binder before its rigid head. Neither is numerical.

## The reason the iteration closes

Let $N_x=C_x$, $H_t=A^{[t]}O$ and $e(y)=n^y$. A numerical map takes $N_x$ to a numeral of index at least n for every $x\ge n$. Equations with named scalar functions below denote exact β conversions. In particular a numerical map f under one A becomes
$$
 (\Phi f)(x)= e(f^{[x]}(s)).
$$
The argument $V$ supplies s and the **last O** supplies e. Write $w_t(x)$ for the index of $H_t N_x$, and $h_t(x)$ for the index of $(A^{[t]}V)N_x$. They start at $w_0(x)=x^n$ and $h_0(x)=x^s$ and update by $\Phi$.

We need the following three facts.

| Operator | On $N_x$ | On U | On $H_t$ |
|---|---|---|---|
| $D_1$ | $H_{s\,s^x}$ | $N_{r_1}$ | $H_{s\,w_t(s)}$ |
| $D_j$, $j\ge2$ | $N_{d_j(x)}$ | $N_{r_j}$ | unused |

For the first line, $D_1 b=b V U O$. A numeral of index k on U and O gives $H_{sk}$. In the middle column for every $j\ge0$,
$$
 D_{j+1} U = (A^{[s]}D_j)U O
          = (A^{[2s-1]}D_j)V O O .
$$
So $r_1=e^{[2]}(h_{2s-1}(s))$. To see that $r_2$ exists, first evaluate $(A D_1)N_x=D_1^{[x]}V\,O$. The first call enters the H column and the rest stay there. If $p(t)=s\,w_t(s)$, the resulting index is
$$
 f_1(x)=w_{p^{[x-1]}(s\,s^s)}(n).
$$
This is a numerical map, so $r_2=e^{[2]}((\Phi^{[2s-2]}f_1)(s))$.

The crucial transition is $D_2 N_x=D_1^{[x]} U\,O$. The first call gives $N_{r_1}$, the second $H_{s\,s^{r_1}}$, the rest update its subscript, and O reads the result. Hence
$$
 d_2(x)=w_{p^{[x-2]}(s\,s^{r_1})}(n).
$$
From now on there is **no switching of classes at all**. For $j\ge2$ use
$$
 d_{j+1}(x)= e(d_j^{[x-1]}(r_j)),\qquad
 r_{j+1}=e^{[2]}((\Phi^{[2s-1]}d_j)(s)).
$$
These are respectively $D_j^{[x]}U\,O$ and the middle-column calculation. This proves the table inductively. There is no parity assumption.

## Closing the third step

Now $E_1 N_x=D_x O$ is numerical. Write $u_i(x)$ for the action of $E_i$ on indices, so
$$
 u_1(x)=d_x(n),\qquad u_{i+1}=\Phi u_i .
$$
To start the remaining iteration we need $E_{s-1} E_s$. Write $[V,O]_k$ for k pairs of successive operands. Two head contractions give $E_i E_{i+1}=E_{i-1}E_i V O V O$, so
$$
 E_{s-1}E_s=B E_1[V,O]_{2s-2}=E_1^{[s]}U\,O\,O[V,O]_{2s-3}.
$$
And $E_1 U=E_s V O$. Thus the exact integer recipe is
$$
\begin{aligned}
 v_1&=u_1^{[s-1]}(e(u_s(s))),\\
 y&=(e\circ e_s)^{[2s-3]}(e^{[2]}(v_1)),\quad e_s(t)=s^t,\\
 z&=u_{s-1}^{[s-1]}(y),\\
 b_n(s)&=e(u_s^{[z]}(n)).
\end{aligned}
$$
Here y is the index of the first call $E_{s-1} E_s$, z that of $V E_{s-1} E_s$, and the last line supplies the two remaining O operands. All counts are finite and $b_n(s)\ge s$. This proves the return and normalization inductively for n from two. Zero returns zero and one returns $T_{C_1}$ directly. At one the body has three operands, excluding a numeral.

## Why the third diagonal is necessary

Take $n\ge16$. For an increasing lower bound f at least doubling on $[n,\infty)$ put $J f(x)=f^{[x-1]}(n)$ and $\mathcal I f(x)=f^{[x]}(x)$. Both the $\Phi$ update and the $d_{j+1}$ update dominate J on their lower bounds. We use
$$
 Jf(x)\ge f^{[4]}(x),\qquad J^{[2]}f(x)\ge\mathcal I f(x).
$$
For the first, $x-5$ doublings from n reach x. For the second, $4(x-1)-x$ spare doublings suffice. J preserves monotonicity and doubling. We may also start from $F_1$ instead of successor.

In particular $w_{2i}\ge F_{i+1}$ by starting at $F_1$. Also $w_i(n)\ge 2^i n$, by the four-call bound at each update. For $t\ge2x+1$, $w_t(n)\ge P_1(x)$ since the previous row reaches x on the first call and covers $F_x$ on the second. The initial subscript in $d_2$ exceeds $2n+5$ and p at least doubles, so the subscript at x exceeds $2x+1$. Thus $d_2\ge P_1$.

Take the common comparison sequence $a_2=P_1$, $a_{j+1}=J a_j$. We have $d_j\ge a_j$, $a_j(n)\ge 2^{j-2}n$, and $a_{2+2x}\ge F_{\omega+x}$. In particular $u_1(x)\ge2x+5$ and $u_1(t)\ge P_2(x)$ for $t\ge2x+5$. To check the latter use two calls of $a_{2+2x}$ from n, one to reach x and one to run the row there. In $u_2(x)$ the first $x-2$ calls to $u_1$ from s reach x, and two more suffice for $P_2(x)$.

Repeat the comparison sequence starting at $a_2=P_2$ for the u ladder. This time $a_{2+2x}\ge F_{\omega\cdot2+x}$. The final readout uses at least one $u_s$ call from n. Hence $b_n(n)\ge2n+5$ and
$$
 s\ge2x+5,\quad x\ge n\quad\Longrightarrow\quad b_n(s)\ge 2P_3(x)+5 .
$$
For the margin use the four-call bound, leaving two doublings after the calls reaching x and $P_3(x)$. One preliminary round buys the margin, and each further round pays for a full $P_3$ call. The intermediate sizes preserve the last index.

## Why the fourth diagonal is unnecessary

Here are details of the uniform upper estimate. Use a cap $X\ge s$ also bounding the current input and data. A fixed recipe using arithmetic, calls bounded by $F_{\alpha+c}$ on the current cap, and loops counted by previously computed integers, costs at most $F_{\alpha+c+C}$ on the initial cap. Here C is fixed by the syntax, uniformly in the finite tail index c. We use rows at least $F_4$. For composition the new row pays for at least two calls to the old one. For a loop first compute the count and starting cap. Enlarge the cap to include the count, then one successor pays for the repeated body. This proves the rule by structural induction. A loop **constructing a new function** is instead charged a constant number of successor rows per update, provided the step uses a fixed recipe on the old function. The bound is uniform on every argument up to X, for every $X\ge s$.

* The w and h ladders cost finite rows $C(t+1)$ at level t. With t included in the cap, one $P_1$ call reaches a bound above this row index, and another pays for the evaluation. Thus $p,f_1,d_2,r_1$ are covered by fixed rows $\omega+C$. The $2s-2$ updates for $r_2$ give $\omega+C(s+1)$.
* For $d_j$ and $r_j$ together, one step takes a fixed recipe plus at most $2s-1$ updates by $\Phi$. Induction gives the common bound $F_{\omega+Cj(s+1)}(X)$, increasing C once to cover the base. In $u_1(x)=d_x(n)$ the finite tail is at most $CX(X+1)$, below $P_2(X)$ eventually. Thus two $P_2$ calls suffice.
* The u ladder up to s and the fixed final recipe therefore cost at most $F_{\omega\cdot2+C'(s+1)}(s)$, by the same reasoning. Two $P_3$ calls at s suffice. Thus $b_n(s)<P_3^{[2]}(s)$ uniformly on a tail.

After r complete rounds the unprinted index is at most $P_3^{[2r]}(n)$. One more call covers either residual size formula or the numeral. Since $2r+1<n$ eventually, this proves the upper claims.

Run `python3 -B mixed684.py` for the rank round trip, boundary inputs and 256 symbolic β equalities with distinct opaque parameters. The [tests](../test_size683.py) also compare the bit counts with direct normalization. The unbounded inductions are handwritten. This analysis does not extend by symmetry to `b a m x`. There the last operand in the table is itself a changing power.
