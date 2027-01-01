# 671. Half the row on odd inputs, half as many diagonals as inputs on even ones

[Tromp's Ackerlike](https://github.com/tromp/AIT/blob/master/fast_growing_and_conjectures/ackermann.lam) · [The 30-bit machine](664-knots.md) · [Tromp's row bounds](653-exchange.md) · [Finite checks](../odd671.py)

John Tromp asked how the new 30-bit program P compares with his 29-bit D. **They trade places at every sufficiently large input.** The extra bit buys a spectacular gain on even inputs and a substantial loss on odd inputs.

~~~text
D  00010101100000010110110101010   λn.n (λf x.x f x) n n
P  010001100110100000010111010110  (λx.x (x x)) (λt a.t a t)
~~~

Supply the Church numeral $C_n=\lambda f z.f^{[n]}z$ for free. Write $s$ for the unshared BLC bit size of the full normal-order β-normal form, without η. A numeral of index x scores $5x+6$. Use $F_0(x)=x+1$, $F_{r+1}(x)=F_r^{[x]}(x)$ and $A(n)=F_n(n)$. Brackets denote iteration.

| Input | Smaller | Larger | Output of P |
|---|---|---|---|
| Large odd n | $s_P(n)$ | $s_D(n)$ | Church numeral |
| Large even n | $s_D(n)$ | $s_P(n)$ | One binder, nonnumerical |

For fixed input n, D starts with $g_0(x)=x^n$ and forms $g_{i+1}(x)=g_i^{[x]}(x)$. It returns $C_{g_n(n)}$ for $n\ge2$. By [653](653-exchange.md), $F_{n+1}(n)<s_D(n)<A(n+1)$ for $n\ge24$.

On even $n=2h$, [664](664-knots.md) gives
$$A^{[h-1]}(n)<s_P(n)<A^{[h+2]}(n)$$
eventually. Thus P beats D on this progression. It even beats every **fixed** number of iterations of A there. Consequently a running maximum of full sizes eventually favors P at every input, since even at odd n the preceding even score eventually exceeds $A(n+1)$.

The old odd upper bound $A(n+c)$ overlapped D. Here we prove that for odd $n=2d+7$ and some absolute integer k, eventually
$$
F_d(n)\ \le\ s_P(n)\ <\ F_{d+k}(n).
$$
In particular $s_P(n)<s_D(n)$ on this tail. Both answers are numerals here, so the inequality also compares their indices. More directly,
$$s_D(d-1)<s_P(n)<s_D(d+k)$$
for large d. For the left inequality use $s_D(d-1)<F_d(d)$. For the right, one call of $F_{d+k}$ at $d+k$ already passes n for large d, so $F_{d+k+1}(d+k)>F_{d+k}(n)$. This locates the odd answer to within an additive constant in **Tromp's input**.

## Why two levels can cost just one row

Freeze odd $n\ge9$ throughout. Use $T t a=t a t$, $B=T T$, $X_0=C_n$, $X_{i+1}=T X_i$. A state $(i,b)$ means b copies of $X_i$ in unary composition. Counts are powers of n, including one. Tag zero is the numeral $C_{n^b}$. Write $f_i$ for the single action of $X_i$. We use these rules from [664](664-knots.md).

* $f_0(j,b)=(j,nb)$. For $i>0$, start at $(0,1)$, run $f_j$ exactly nb times, then supply $X_1,\ldots,X_{i-1}$ in order.
* Supplying $X_t$ to $(j,a)$ means running $f_j$ exactly a times from $(t,1)$. Each single action multiplies the count by at least n. Thus supplying any such operand takes a to at least $n^a$.
* For odd $i\ge7$, $f_i$ always returns tag zero. The very next action level $f_{i+1}$ supplies one extra operand $X_i$ to that result. If the count was a, the new state is $(i,n^a)$.

For odd $i\ge7$ define two tails on $(0,x)$ with x a positive power of n. Let $R_i(x)$ be the final count after supplying $X_1,\ldots,X_{i-1}$, and $S_i(x)$ the count when starting with $X_2$ instead. Both end at tag zero. Indeed at level 7 the two tag traces after each operand are
$$1,0,3,2,1,0\qquad\text{and}\qquad 2,1,0,5,0$$
by the odd table of 664. Each additional pair first makes tag i, then returns to zero. This also proves $R_i(x),S_i(x)\ge x$.

Define $L_i(b)$ by $f_i(0,b)=(0,L_i(b))$. The initial loop gives
$$L_i(b)=R_i(n^{nb}).$$
Let $e_i$ be the count in $f_i(i+1,1)$. For either tail $U=R,S$ we get the exact rule
$$
\boxed{U_{i+2}(x)=L_i^{[n^{U_i(x)}-1]}(e_i).}
$$
Indeed the two extra operands first produce $(i,n^{U_i(x)})$, then run that many copies of $X_i$ on $X_{i+1}$. The first copy yields $(0,e_i)$. Every remaining copy acts by $L_i$.

The crucial distinction is that $e_i$ depends on n and i **alone**. It can be expensive, but it can be computed once before processing any argument x. The variable part of the next pair of levels uses only one new counted loop.

## Computing the constants without circularity

Let c be the count from n applications of $f_1$ to $(0,1)$. This just iterates $b\mapsto n^{nb}$ from one. Thus $f_i(1,1)=(0,R_i(c))$. Supplying $X_1,\ldots,X_{i-1}$ to $(i,b)$ returns tag zero with count
$$W_i(b)=S_i\big(L_i^{[b-1]}(R_i(c))\big).$$

To compute $e_i$, first run $f_{i+1}$ n times from $(0,1)$. The first action gives $(i,n^{L_i(1)})$. Subsequent actions on $(i,b)$ give $(i,H_i(b))$ where
$$H_i(b)=n^{R_i(L_i^{[nb]}(1))}.$$
This follows by running $f_i$ exactly nb times from $(0,1)$, executing the R tail and supplying one extra $X_i$. Therefore
$$w=H_i^{[n-1]}(n^{L_i(1)}),\qquad e_i=W_i(w).$$
Only level i functions occur on the right. All formulas are exact, including the first copy in each loop.

## Returning to the program

By 664 the answer is $B^{[n]}C_n$ followed by $X_1,\ldots,X_{n-1}$. The first B gives $X_n$. For $Y=(n,b)$ we have $B Y=(Y T)Y$. Since $X_n T=X_n X_1\cdots X_{n-1}$, the count in $Y T$ is
$$z=L_n^{[b-1]}(W_n(1))$$
at tag zero. Thus B changes b to $b n^z$ and retains tag n. Start at one, make $n-1$ such updates, and call the result b. The final answer is exactly
$$C_{n^{W_n(b)}}.$$

For the lower bound, $L_{7+2j}(a)\ge F_j(a)$ on all counts a. At zero this follows from multiplication by at least n. At the next pair use the boxed rule with $x=n^{na}$. The loop has $n^{L_i(a)}-1\ge2a$ iterations. From $e_i\ge1$ spend a of them reaching at least a and another a majorizing $F_j^{[a]}(a)$ by monotonicity of the reference functions. Finally $b\ge n$, $R_n(c)\ge n$, and $S_n$ never decreases its argument. Thus $W_n(b)\ge F_d(n)$.

## Paying for the precomputation

Use a running bound $p\ge n$ on the data, including all constants constructed so far. The functions $R_7,S_7,L_7$ and c are primitive recursive uniformly in n. They use only the fixed first seven levels of (1) in 664, with ordinary counted iteration at each fixed level. Choose an absolute $r_0\ge3$ large enough to pay for each by $F_{r_0}(p)$ on a common tail. Also allow one such call for multiplication, printing and $x\mapsto n^{nx}$.

At level $i=7+2j$, set $r=r_0+j$. After storing constants through $e_{i-2}$, a call of $R_i,S_i$ or $L_i$ on arguments up to p costs at most **four** calls of $F_r$ on p, meaning the result and all intermediate data fit this bound. For the induction, once $e_i$ has also been stored, the next pair needs at most six calls of $F_r$ to prepare the loop, including the optional substitution $x=n^{nb}$. Hence the iteration count and starting value are at most $q=F_{r+1}(p)$. Each iteration costs at most four calls of $F_r$. Two further calls of $F_{r+1}$ pay for $4q$ calls since $q+F_{r+1}(q)\ge4q$. This closes the induction uniformly.

For the cost of **storing** $e_i$, a single H or W uses a fixed number of $F_{r+1}$ calls by exactly the same loop estimate. The outer n repetitions therefore cost a fixed number of $F_{r+2}$ calls. The final b updates and readout obey the same bound at the last level. Over all d stages this is at most $C(n+1)$ calls of $F_{r_0+d+2}$ from n for an absolute C. Two calls of the next row absorb this linear factor for large n. Increasing the row once more gives the stated strict upper bound. Recomputing the constant inside every variable loop would obscure this saving.

## Checks and limitations

Run **python3 -B odd671.py** from the repository root. [The test](../odd671.py) checks both encodings and replays the original tag checks. It also compares the paired formulas against the one-action machine on 36 finite surrogates, twelve odd bases from 9 to 31 and three cycles of representative counts. Each replaces multiplication by n at tag zero with a finite transition, keeping large counts odd. Exponentiation of n in the formulas uses the corresponding number of transitions from one. These are tests of the control and counting identities, not evaluations of the enormous actual scores. The checks passed on kbld.uk. The inequalities and recurrences above are handwritten, without Lean verification.
